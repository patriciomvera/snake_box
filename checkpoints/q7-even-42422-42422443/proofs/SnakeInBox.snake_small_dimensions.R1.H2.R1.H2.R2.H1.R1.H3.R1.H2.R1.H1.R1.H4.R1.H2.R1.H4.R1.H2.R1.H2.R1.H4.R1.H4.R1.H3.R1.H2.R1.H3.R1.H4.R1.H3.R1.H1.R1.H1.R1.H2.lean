import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s34779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260771) (lf 57349) (lf 57349)) (node (lf 4362346513) (lf 9150404799263056248856) (lf 4362346513) (lf 4362346513)) (node (lf 7315431437) (lf 9298167939321234718810) (lf 7315431437) (lf 7315431437)) (node (lf 8121147479) (lf 6789203541226405904404) (lf 8121147479) (lf 8121147479))) (node (node (lf 13490004101) (lf 1116999920173121560) (lf 13490004101) (lf 13490004101)) (node (lf 92487031319406406267060242) (lf 981870486714056732) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 104576584825608357357961242) (lf 15570108511) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 12617187388) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182728842672787832836) (lf 13423108168) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622809) (lf 12482723892) (lf 16711622809) (lf 16711622809)) (node (lf 1925351) (lf 103363220307976) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 7305793459875714990136) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 963872580610506768) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 109964384813188) (lf 963880277192015936) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040943819) (lf 129751768203276) (lf 16040943819) (lf 16040943819)) (node (lf 3473719) (lf 8707809069770579001418) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1204363) (lf 3195253) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 9150485864056349065240) (lf 56628540203047) (lf 56628540203047)) (node (lf 15101190345) (lf 74773166751752) (lf 15101190345) (lf 15101190345)) (node (lf 2039929) (lf 945837291514511380) (lf 2039929) (lf 2039929))) (node (node (lf 13624500363) (lf 1134996726765027356) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286613) (lf 136349911810076) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057755) (lf 909828286174543928) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 129755660517446) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3691175955) (lf 16644595832) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109995) (lf 13825065012) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443580645) (lf 828737104132898824) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 7305793462074738245692) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 14630469648) (lf 103914386186389) (lf 103914386186389)) (node (lf 127008023109831) (lf 123152819290176) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211051) (lf 7748479264659274694668) (lf 7584211051) (lf 7584211051)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 127555698213000) (lf 9298167903037351002136) (lf 127555698213000) (lf 127555698213000)) (node (lf 1089988771729391762) (lf 882786897200971796) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775456441) (lf 103365502009386) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5301739535) (lf 837769597188259894) (lf 5301739535) (lf 5301739535)) (node (lf 65424633159703) (lf 100059853537326) (lf 65424633159703) (lf 65424633159703)) (node (lf 1135030266232520860) (lf 1044946171204460618) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974943) (lf 127558113624156) (lf 974943) (lf 974943))) (node (node (lf 48932092846101) (lf 83566373568528) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723839311901) (lf 8043618185729653817398) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 909801897425715208) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 1044938474623008828) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615939724) (lf 85772107743256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259970569) (lf 9150548940839411433544) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990771) (lf 8707754992490189996044) (lf 1990771) (lf 1990771)) (lf 3359055))) (node (node (node (lf 13355901063) (lf 1335312) (lf 13355901063) (lf 13355901063)) (node (lf 1941645) (lf 963856087936040988) (lf 1941645) (lf 1941645)) (node (lf 9076798001593970114710) (lf 12617244732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 129754318340146) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570256915) (lf 109962102112320) (lf 5570256915) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 1008923970718318638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821469) (lf 7305541231908302716936) (lf 17248821469) (lf 17248821469)) (node (lf 2105473) (lf 7305793456577180106802) (lf 2105473) (lf 2105473))) (node (node (lf 828750302635278472) (lf 3490037776) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11806492703664705601592) (lf 9150593966940080570422) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712016103) (lf 7748299120674179547148) (lf 16712016103) (lf 16712016103)) (node (lf 3260715) (lf 9002920942854914785348) (lf 3260715) (lf 3260715))) (node (node (lf 1269911) (lf 83567179104280) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 123159932829786) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727329415221) (lf 9003056020057410568204) (lf 68727329415221) (lf 68727329415221)) (lf 3277145)))) (node (node (node (node (lf 548869) (lf 3211625) (lf 548869) (lf 548869)) (node (lf 15100813469) (lf 9297996766251510611992) (lf 15100813469) (lf 15100813469)) (node (lf 1495254456089477132) (lf 1135043453861691504) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 7986798679) (lf 6936804515414115024916) (lf 7986798679) (lf 7986798679))) (node (node (lf 2885787659) (lf 878304192388087836) (lf 2885787659) (lf 2885787659)) (node (lf 133603213598867) (lf 1134992876326354972) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439131) (lf 15838576735) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245789) (lf 134153036005436) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10182836931263069331460) (lf 981897979403911246) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33539064422427) (lf 109955995140148) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925283) (lf 115457848393736) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 8560172056890246201400) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 524304) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 1135017065582231616) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 8117369110137863028748) (lf 15772246187) (lf 15772246187)) (node (lf 3359035) (lf 8560280153176907939914) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 12282290311) (lf 119856968712216) (lf 12282290311) (lf 12282290311)) (node (lf 15034073288) (lf 1062924286098661384) (lf 15034073288) (lf 15034073288)) (node (lf 66528306077785) (lf 93469628776486) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140957195) (lf 1597486) (lf 1140957195) (lf 1140957195)) (node (lf 11363464596172608782356) (lf 9150593952646429409308) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 68725718605853) (lf 1044942872669577284) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 127556905664586) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282175639) (lf 1008926174237950042) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150620029082) (lf 14630469684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443547845) (lf 846751502642413576) (lf 16443547845) (lf 16443547845)) (node (lf 3490065) (lf 8117450201319434911804) (lf 3490065) (lf 3490065))) (node (node (lf 88521223348365) (lf 16912449552) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486430125394151096454) (lf 138546787516480) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 7305793435686459179020) (lf 7449731119) (lf 7449731119)) (lf 3293509))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 10994736881380117200906) (lf 85765397004316) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48934106587207) (lf 81370236518420) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185273) (lf 127554758180906) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13892706439) (lf 100066497790006) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 12482723886) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 1044950569250971730) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 134155988795496) (lf 2105591) (lf 2105591))) (node (node (lf 84628054252200188107210772) (lf 963853888912556048) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091067) (lf 1008906378532094006) (lf 16980091067) (lf 16980091067)) (node (lf 15503777959) (lf 945830694444744712) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 9003002003250161090620) (lf 3440927) (lf 3440927))) (node (node (lf 270351) (lf 9297861658262689251352) (lf 270351) (lf 270351)) (node (lf 110514274869385) (lf 117661569302606) (lf 110514274869385) (lf 110514274869385)) (node (lf 7718199347) (lf 8560199054298754662412) (lf 7718199347) (lf 7718199347)) (lf 3539279))) (node (node (node (lf 13745036271623) (lf 123156241842192) (lf 13745036271623) (lf 13745036271623)) (node (lf 61026049810471) (lf 819740898383806492) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526426882121) (lf 13289119814) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315739) (lf 108863999754296) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 1335360) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 837769590141796404) (lf 66524279136309) (lf 66524279136309)) (node (lf 876645) (lf 8117197971152999383048) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 8560199075189475590194) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 4295393296) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 1008908577555349562) (lf 565315) (lf 565315)) (node (lf 15638241481) (lf 91268860657676) (lf 15638241481) (lf 15638241481)) (node (lf 3440943) (lf 1062957271447437380) (lf 3440943) (lf 3440943))) (node (node (lf 1237135) (lf 981868287690702872) (lf 1237135) (lf 1237135)) (node (lf 981897982089117834) (lf 15033303136) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13724936103172250681444) (lf 97866467393556) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 981868287690801176) (lf 319523) (lf 319523)) (node (lf 13893198023) (lf 9127583752) (lf 13893198023) (lf 13893198023)) (node (lf 16712130775) (lf 9002857866071852417044) (lf 16712130775) (lf 16712130775))) (node (node (lf 9597722763) (lf 10940022812) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376418857106) (lf 9150485866255372320796) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410684874907) (lf 882796792805621798) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067049149) (lf 120959433146436) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 702645114753925252) (lf 14362894422) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 94905178124558541550665770) (lf 123151745286196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876069) (lf 129751499767816) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 8560181064089500958776) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569869) (lf 138546787123216) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217785703672605851654) (lf 15033172032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194667) (lf 828739303156154380) (lf 7584194667) (lf 7584194667)) (node (lf 3277117) (lf 1044950569250914386) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 1368201) (lf 138548666662936) (lf 1368201) (lf 1368201)) (node (lf 12470404365078690807826) (lf 891817738975625228) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643749955258445950943320) (lf 108862791794726) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1946296333) (lf 10939269172) (lf 1946296333) (lf 1946296333)) (node (lf 11363716799950764785684) (lf 102258474123310) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8389369885) (lf 108858027212870) (lf 8389369885) (lf 8389369885)) (node (lf 1056891) (lf 120960372670546) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 1135026963804553306) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026805) (lf 16912449588) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047274535) (lf 882780299661443080) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 7453376421863937851452) (lf 3293461) (lf 3293461))) (node (node (lf 121508719763613) (lf 1135024762163740688) (lf 121508719763613) (lf 121508719763613)) (node (lf 48933166964805) (lf 117661166649416) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856946281) (lf 8117450174931155845132) (lf 62129856946281) (lf 62129856946281)) (lf 3260743))) (node (node (node (lf 4765048839) (lf 119857706909763) (lf 4765048839) (lf 4765048839)) (node (lf 1053944578863022218) (lf 10469359644) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038389123694614) (lf 12819152934) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1121531563521933496) (lf 103366038880306) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1224988445433233416) (lf 102265520652346) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 100617327796375) (lf 13422362670) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 129749620613208) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 891803991590617126) (lf 2056431) (lf 2056431))) (node (node (lf 101715094462601) (lf 1134990677302771728) (lf 101715094462601) (lf 101715094462601)) (node (lf 532543) (lf 109963377180726) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 8707854069482969071624) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162407) (lf 8117459212916736180292) (lf 3162407) (lf 3162407))) (node (node (lf 188431) (lf 900803493190025240) (lf 188431) (lf 188431)) (node (lf 13490495625) (lf 136353267253326) (lf 13490495625) (lf 13490495625)) (node (lf 16443662515) (lf 8707809035685718540300) (lf 16443662515) (lf 16443662515)) (lf 3277139))) (node (node (node (lf 40133852274697) (lf 878301993096364056) (lf 40133852274697) (lf 40133852274697)) (node (lf 1466419) (lf 7379535384781250838556) (lf 1466419) (lf 1466419)) (node (lf 53332287234073) (lf 14094426194) (lf 53332287234073) (lf 53332287234073)) (node (lf 16846119099) (lf 120958627840056) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013756563) (lf 123156241842240) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542169) (lf 963870381587218484) (lf 35737953542169) (lf 35737953542169)) (node (lf 876611) (lf 81372987424776) (lf 876611) (lf 876611)) (node (lf 8657969249) (lf 8560280139982768406578) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361547) (lf 117653515960336) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 9298059835337991585850) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 103363488743436) (lf 7315742795) (lf 7315742795)) (node (lf 3195187) (lf 8707908145663846449220) (lf 3195187) (lf 3195187))) (node (node (lf 1318945) (lf 1134990677303001112) (lf 1318945) (lf 1318945)) (node (lf 6241738821) (lf 16912449648) (lf 6241738821) (lf 6241738821)) (node (lf 139104933028069) (lf 108861583835156) (lf 139104933028069) (lf 139104933028069)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 1134990677303099416) (lf 1400995) (lf 1400995)) (node (lf 13893165199) (lf 882780300131205128) (lf 13893165199) (lf 13893165199)) (node (lf 16577781975) (lf 8707745989688981749780) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476787339) (lf 1008892084880695324) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864371) (lf 117658213859356) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029609626) (lf 105014769680426) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 111063962566726) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85772108734596) (lf 15033983072) (lf 85772108734596) (lf 85772108734596)) (node (lf 103916399648923) (lf 13422362676) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852630117) (lf 801715506368626696) (lf 7852630117) (lf 7852630117)) (node (lf 3383707) (lf 1044936275599753272) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280076) (lf 1117002666804314128) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007486189767) (lf 1117010363385823296) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980484331) (lf 9002839847275296391180) (lf 16980484331) (lf 16980484331)) (node (lf 3440961) (lf 1099005860212703320) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 15637733513) (lf 9298122867041077215256) (lf 15637733513) (lf 15637733513)) (node (lf 120410953375891) (lf 105012756414476) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445145505848) (lf 129753513033766) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1171471) (lf 1597492) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 426030) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103322218653) (lf 945866978798223434) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007735) (lf 14764703832) (lf 1007735) (lf 1007735))) (node (node (lf 1253401) (lf 138549404860528) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 123152819290164) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040927463) (lf 7748524298456525225992) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 909830484728037436) (lf 3375389) (lf 3375389))) (node (node (lf 121508719730829) (lf 1135030259721961488) (lf 121508719730829) (lf 121508719730829)) (node (lf 48933166964745) (lf 136352864600136) (lf 48933166964745) (lf 48933166964745)) (node (lf 1657386792662171752) (lf 7453376395475658784780) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3162443))) (node (node (node (lf 13355786375) (lf 100066497314832) (lf 13355786375) (lf 13355786375)) (node (lf 15906349227) (lf 85766202359836) (lf 15906349227) (lf 15906349227)) (node (lf 1108007568553951430) (lf 12819251250) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 115460666966066) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 102265521045562) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 15033172014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695256) (lf 5460866824533992112136) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023615) (lf 6936804531906789441586) (lf 2023615) (lf 2023615))) (node (node (lf 6789122479188201341064) (lf 900805692213133328) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564859) (lf 123157516910646) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004680) (lf 81373255860236) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326247) (lf 909834882774548548) (lf 3326247) (lf 3326247))) (node (node (lf 1319067) (lf 83570400280600) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 123159664394326) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 1098955282677694476) (lf 16846315699) (lf 16846315699)) (lf 3424599))) (node (node (node (lf 110511187370119) (lf 981874339165716504) (lf 110511187370119) (lf 110511187370119)) (node (lf 32439150206995) (lf 9297996768450533867548) (lf 32439150206995) (lf 32439150206995)) (node (lf 12691792317210438467608) (lf 778328) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 68727329366109) (lf 107764756545596) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1220629) (lf 136352529055808) (lf 1220629) (lf 1220629)) (node (lf 11511308769138242404376) (lf 1116992771199516724) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 846777890921480248) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111123) (lf 100059853537296) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 12483166266) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 115458116829196) (lf 16040960235) (lf 16040960235)) (node (lf 3424565) (lf 8560235114981610897478) (lf 3424565) (lf 3424565))) (node (node (lf 6509830173) (lf 100065759117336) (lf 6509830173) (lf 6509830173)) (node (lf 6241738765) (lf 9150593984532266614870) (lf 6241738765) (lf 6241738765)) (node (lf 136355885498596) (lf 120956211920916) (lf 136355885498596) (lf 136355885498596)) (lf 3539297))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 90117) (lf 90117)) (node (lf 6509830161) (lf 9297978751853001097240) (lf 6509830161) (lf 6509830161)) (node (lf 7315628045) (lf 9298276025712291807322) (lf 7315628045) (lf 7315628045)) (node (lf 8121147447) (lf 6936777493816350752788) (lf 8121147447) (lf 8121147447))) (node (node (lf 13490135177) (lf 1134996726496591896) (lf 13490135177) (lf 13490135177)) (node (lf 102816619585683) (lf 1008892084880932892) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 15571083368) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 120958896275516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182836931263069331474) (lf 13423370312) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 136351858475160) (lf 1008908577555300404) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990887) (lf 107761266884616) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 7453367412465659838520) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 1008908577555300368) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 981894675969933376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943787) (lf 134149814779916) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 990902974870650954) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335435) (lf 3277173) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 113259898847256) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15034073288) (lf 990866691188293640) (lf 15034073288) (lf 15034073288)) (node (lf 66528440393833) (lf 8707809040083765051412) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7453250302387237781643) (lf 107214597963822) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524332597) (lf 138548935098396) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555816989) (lf 909830485197799484) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104127525053) (lf 134153707094086) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5838921751) (lf 16913031292) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 113257214492724) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638241477) (lf 8560117987306438590472) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 7453367414664683094076) (lf 3375377) (lf 3375377))) (node (node (lf 121506572230805) (lf 15033171984) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393151111) (lf 1117015860944044096) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211047) (lf 846753701665669132) (lf 7584211047) (lf 7584211047)) (lf 3178821))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1116976278525575192) (lf 1400875) (lf 1400875)) (node (lf 1089990970752647314) (lf 891794096455729172) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956283625) (lf 107763548586026) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3154239495) (lf 100066497396790) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407855638) (lf 12214255662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944732) (lf 1062960575552520266) (lf 138553297944732) (lf 138553297944732)) (node (lf 909407) (lf 129757136912476) (lf 909407) (lf 909407))) (node (node (lf 48932092846089) (lf 83567178874896) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570810909) (lf 900819985864589366) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 8117477194329896861704) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 1062952873400926268) (lf 3522845) (lf 3522845))) (node (node (lf 8117414155484147122316) (lf 8264843990133075312664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57730333745161) (lf 8265123239698251857992) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852679251) (lf 7748542315054057996300) (lf 7852679251) (lf 7852679251)) (lf 3408207))) (node (node (node (lf 13356032135) (lf 1597456) (lf 13356032135) (lf 13356032135)) (node (lf 15906349197) (lf 1008892084880834588) (lf 15906349197) (lf 15906349197)) (node (lf 53332287348809) (lf 13154902084) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980599019) (lf 134152364916786) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 109955995164736) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 1117010363385823278) (lf 1515577) (lf 1515577)) (node (lf 15101304993) (lf 7453115184498247565320) (lf 15101304993) (lf 15101304993)) (node (lf 8658067577) (lf 882803389405626418) (lf 8658067577) (lf 8658067577))) (node (node (lf 828750302635262088) (lf 376848) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 96718788228421268288241696) (lf 1116992771199991862) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257865) (lf 666609716570521612) (lf 15638257865) (lf 15638257865)) (node (lf 3309867) (lf 8707809066472044118084) (lf 3309867) (lf 3309867))) (node (node (lf 1269903) (lf 900803493190074392) (lf 1269903) (lf 1269903)) (node (lf 120410416439435) (lf 14630649946) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727597867061) (lf 9003074034455920082956) (lf 68727597867061) (lf 68727597867061)) (lf 3342681)))) (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 15100813465) (lf 900803493190172696) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 860264503768612872) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 828743701202665492) (lf 7986667575) (lf 7986667575))) (node (node (lf 2885804043) (lf 89620667170844) (lf 2885804043) (lf 2885804043)) (node (lf 837769598262853778) (lf 109961632350236) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139083) (lf 15839518828) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245757) (lf 108864805060676) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86321931657363) (lf 113260637323342) (lf 86321931657363) (lf 86321931657363)) (node (lf 32439015923739) (lf 113254932676660) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990851) (lf 9127526408) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 8707746009480191049784) (lf 3285391) (lf 3285391))) (node (node (lf 33537050976269) (lf 123151745286160) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834058006599) (lf 13825065024) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444023324234301610) (lf 6936804511016068513804) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391803) (lf 8707854105766852788298) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 123155503644696) (lf 15503646887) (lf 15503646887)) (node (lf 1835208) (lf 860268902083624972) (lf 1835208) (lf 1835208)) (node (lf 66528306077753) (lf 101166210285606) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946263563) (lf 136352529055790) (lf 1946263563) (lf 1946263563)) (node (lf 11363716799950966136882) (lf 1134992876326748188) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8389402717) (lf 1062957271447494724) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513899808129212) (lf 129755928952906) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429659287) (lf 119857707090010) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150619963546) (lf 15033172020) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1099008067021611204) (lf 8560136001704948105224) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522833) (lf 8560172059089269456956) (lf 3522833) (lf 3522833))) (node (node (lf 103914654638229) (lf 981902372551442448) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466154191170060422) (lf 1135043453861691456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943823) (lf 7453367388276404027404) (lf 16040943823) (lf 16040943823)) (lf 3342661))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 12550758539) (lf 85766202310684) (lf 12550758539) (lf 12550758539)) (node (lf 103366625961301253300994070) (lf 990873288258060308) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410315284712) (lf 129753781469226) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 113259295359110) (lf 1116992774085738550) (lf 113259295359110) (lf 113259295359110)) (node (lf 135802102669491) (lf 109955995140142) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 1062964968028889170) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 134156257230956) (lf 2105583) (lf 2105583))) (node (node (lf 84628054252200188107210760) (lf 1008889885857349648) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 139100906021021) (lf 100063074844726) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076870068535266164902) (lf 8560235080896750436360) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473695) (lf 9003056046445689634876) (lf 3473695) (lf 3473695))) (node (node (lf 221207) (lf 83566373748760) (lf 221207) (lf 221207)) (node (lf 15638012103) (lf 119860592590926) (lf 15638012103) (lf 15638012103)) (node (lf 16577896691) (lf 8707773006888699510796) (lf 16577896691) (lf 16577896691)) (lf 3162451))) (node (node (node (lf 40133852209159) (lf 10939662352) (lf 40133852209159) (lf 40133852209159)) (node (lf 11142328850567594852390) (lf 100066027552796) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48934106505241) (lf 13288333382) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846315707) (lf 111063023042616) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 548928) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 100059853537332) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 8559919828922833928200) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 8117513246216660074546) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644179) (lf 109955995041808) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 102262098100282) (lf 581699) (lf 581699)) (node (lf 16712016073) (lf 93467883945996) (lf 16712016073) (lf 16712016073)) (node (lf 3457327) (lf 1098986069003272260) (lf 3457327) (lf 3457327))) (node (node (lf 1564823) (lf 1008889885857579032) (lf 1564823) (lf 1564823)) (node (lf 1053955576127045770) (lf 136354475212896) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724918087124272316468) (lf 101165002326036) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 1008889885857677336) (lf 352291) (lf 352291)) (node (lf 16040714443) (lf 747672311309844488) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 7453367392674450538516) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403029131) (lf 10469531676) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 9298059818845317169180) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 91265841168422) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 127556503011396) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85772108734610) (lf 14631329882) (lf 85772108734610) (lf 85772108734610)) (node (lf 94905178124558541550665754) (lf 7516717108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 134149546344456) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 8117477220718175928376) (lf 3350935) (lf 3350935))) (node (node (lf 85835946946058649289785356) (lf 13422362640) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821732469624815622) (lf 917568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930661) (lf 8117396131735627300876) (lf 68727060930661) (lf 68727060930661)) (node (lf 3350935) (lf 8707908153360427843666) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 1908903) (lf 8265105198911463276568) (lf 1908903) (lf 1908903)) (node (lf 12470512451469747699730) (lf 909804095509356556) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445950943288) (lf 11140792358) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537246859) (lf 426019) (lf 10537246859) (lf 10537246859)) (node (lf 11363716799950966136852) (lf 4295393326) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 139103322218715) (lf 990900776048754758) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056887) (lf 127557442535506) (lf 1056887) (lf 1056887))) (node (node (lf 14429642887) (lf 123156241973344) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 1008923970718318644) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449927751) (lf 8117450172732132589576) (lf 7449927751) (lf 7449927751)) (node (lf 3326229) (lf 891816086218522684) (lf 3326229) (lf 3326229))) (node (node (lf 103914386137229) (lf 1008926169741606928) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259987013) (lf 119860189937736) (lf 57729259987013) (lf 57729259987013)) (node (lf 70926084186217) (lf 8560172032700990390284) (lf 70926084186217) (lf 70926084186217)) (lf 3293511))) (node (node (node (lf 9597689991) (lf 89620398407696) (lf 9597689991) (lf 9597689991)) (node (lf 1548459) (lf 1134992876326207516) (lf 1548459) (lf 1548459)) (node (lf 135804116164807) (lf 12819185706) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315186360) (lf 107764085456946) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1224996691971784716) (lf 927843788759089210) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135801968418983) (lf 13825065006) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 1044956066809110620) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 1044926379995103270) (lf 2056383) (lf 2056383))) (node (node (lf 88520954912905) (lf 85765396856848) (lf 88520954912905) (lf 88520954912905)) (node (lf 516155) (lf 9150485880549023481910) (lf 516155) (lf 516155)) (node (lf 66528037642313) (lf 8707908112678497615880) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 8560181070686570725444) (lf 3211559) (lf 3211559))) (node (node (lf 778263) (lf 10200924184) (lf 778263) (lf 778263)) (node (lf 128106595131529) (lf 138552290541646) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577880275) (lf 990868890010189836) (lf 16577880275) (lf 16577880275)) (lf 3293523))) (node (node (node (lf 79791760533807327459983364) (lf 89620398735384) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 32439284441139) (lf 102265050841116) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769369) (lf 14093639762) (lf 66526963769369) (lf 66526963769369)) (node (lf 9298289549712696230074) (lf 127555697705016) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161240211) (lf 10939662400) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023605) (lf 981884780365135924) (lf 66524816023605) (lf 66524816023605)) (node (lf 942115) (lf 6936642379230459625480) (lf 942115) (lf 942115)) (node (lf 8657969217) (lf 9003001997752602951730) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550643867) (lf 119852807651344) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 117660227125306) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 107761535320076) (lf 7315742763) (lf 7315742763)) (node (lf 3227955) (lf 9003074065242245660740) (lf 3227955) (lf 3227955))) (node (node (lf 2214830105) (lf 6863008534118911098904) (lf 2214830105) (lf 2214830105)) (node (lf 7315480645) (lf 138555109113976) (lf 7315480645) (lf 7315480645)) (node (lf 1135043461982863588) (lf 111060607123476) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 109961363914776) (lf 1466531) (lf 1466531)) (node (lf 16040714383) (lf 891787499385962504) (lf 16040714383) (lf 16040714383)) (node (lf 16577781943) (lf 7748542319452104507412) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624270987) (lf 1008895937198424092) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834773) (lf 119857237147676) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956382669815962) (lf 909824987639660594) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224522429) (lf 13288276038) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1237015) (lf 1335408) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 1008916274136809524) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693637) (lf 6936804508817045258248) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 1062950674377670712) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 1135017065582231568) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 113812943986823) (lf 119854284357696) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980484325) (lf 7231970430594467725324) (lf 16980484325) (lf 16980484325)) (node (lf 3473729) (lf 8707908158857985982556) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 1515657) (lf 9298140881439586730008) (lf 1515657) (lf 1515657)) (node (lf 133605361344659) (lf 1062954524816015372) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955257345633878072) (lf 134151559610406) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1140973579) (lf 117658683621428) (lf 1140973579) (lf 1140973579)) (node (lf 65424767508519) (lf 123151745187886) (lf 65424767508519) (lf 65424767508519)) (node (lf 138553499295962) (lf 111057050468426) (lf 138553499295962) (lf 138553499295962)) (node (lf 1007727) (lf 15570108504) (lf 1007727) (lf 1007727))) (node (node (lf 13745439023113) (lf 1135043456478969976) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860061) (lf 1135030259721961524) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577798375) (lf 891787498916200456) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 8707773033276978577468) (lf 3391773) (lf 3391773))) (node (node (lf 6936696433977169445004) (lf 702645108243398680) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259986953) (lf 138551887888456) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657395039200723052) (lf 7748524300655548481548) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3293515))) (node (node (node (lf 11208351879) (lf 102265520603152) (lf 11208351879) (lf 11208351879)) (node (lf 15906201741) (lf 900805692213329948) (lf 15906201741) (lf 15906201741)) (node (lf 999917328870719638) (lf 12819300408) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 11946098738) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 1116994973108994106) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 917550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095537184) (lf 76974940848136) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958111) (lf 828760193877082162) (lf 1958111) (lf 1958111))) (node (node (lf 720660063086346376) (lf 10469212176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564855) (lf 12214730806) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044872) (lf 6789068428839538032652) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3162411) (lf 8117477227315245695044) (lf 3162411) (lf 3162411))) (node (node (lf 1319063) (lf 1116976278525034520) (lf 1319063) (lf 1319063)) (node (lf 6107553867) (lf 14362214486) (lf 6107553867) (lf 6107553867)) (node (lf 16309182643) (lf 8560280119092047478796) (lf 16309182643) (lf 16309182643)) (lf 3473751))) (node (node (node (lf 13490004103) (lf 1008913529116033048) (lf 13490004103) (lf 13490004103)) (node (lf 63225475784723) (lf 900805692213428252) (lf 63225475784723) (lf 63225475784723)) (node (lf 12691900407449987498008) (lf 14765514844) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 68727329366077) (lf 108864268189756) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 29138736029715) (lf 138549404860480) (lf 29138736029715) (lf 29138736029715)) (node (lf 12416639129) (lf 1135007169977434164) (lf 12416639129) (lf 12416639129)) (node (lf 1990885) (lf 93467615510536) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 8560136028093227171896) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550627467) (lf 12214255632) (lf 12550627467) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 136351925076026) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846266603) (lf 9395961868) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 1044943972181147718) (lf 3359031) (lf 3359031))) (node (node (lf 2214797329) (lf 7896026202248525037592) (lf 2214797329) (lf 2214797329)) (node (lf 7315480589) (lf 9298167937122211463254) (lf 7315480589) (lf 7315480589)) (node (lf 138554908754148) (lf 127553281785876) (lf 138554908754148) (lf 138554908754148)) (lf 3162467))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 155653) (lf 155653)) (node (lf 6510092321) (lf 837753097870065688) (lf 6510092321) (lf 6510092321)) (node (lf 1495254456089526340) (lf 1117015860944175200) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 7986896983) (lf 7305712375291212873748) (lf 7986896983) (lf 7986896983))) (node (node (lf 900803497552822404) (lf 89620667072540) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 133603213631667) (lf 85769423683612) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 15838576703) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 127555966140476) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182836929063844724740) (lf 109962102440008) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 102262098051124) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 108860778528776) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 882806687940509752) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 1116994970222805008) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026930679425286276) (lf 1008916274136809536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846250187) (lf 747674509863337996) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 1062960569982320714) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3309941) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 9150512885654113337368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1687752) (lf 1044940126038065160) (lf 1687752) (lf 1687752)) (node (lf 66528440295513) (lf 1044916484390453268) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1155085) (lf 109962102112302) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 8043744272225569259548) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389369947) (lf 1098981670956818492) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131228) (lf 13556711498) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268893331) (lf 981902377450422358) (lf 10268893331) (lf 10268893331)) (node (lf 7010609527555859234970) (lf 1135020364117164084) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443613413) (lf 7231970428395444469768) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 7748515319844572790844) (lf 3440913) (lf 3440913))) (node (node (lf 121506572230797) (lf 917520) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489772093634) (lf 1135030259721961536) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211023) (lf 8117414146134136815628) (lf 7584211023) (lf 7584211023)) (lf 3195205))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 1134990677303492632) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929206034056095482002) (lf 909808494965243924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283577) (lf 108863060230186) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5301985295) (lf 107214598045750) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 1116992771199516718) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553499295900) (lf 1062960569982378058) (lf 138553499295900) (lf 138553499295900)) (node (lf 115457138689183988937637950) (lf 134155183489116) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84626873552489231146975240) (lf 900803493189845008) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11658900734477227950108) (lf 12214337590) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16577781959) (lf 8560199052099731406856) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 1098981670956761148) (lf 3359007) (lf 3359007))) (node (node (lf 8117414157133615890572) (lf 702645112269930520) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12101532526851584983048) (lf 9150593976835685220424) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7852679219) (lf 909804096448970764) (lf 7852679219) (lf 7852679219)) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 117658683621392) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129754989936780) (lf 85769423585308) (lf 129754989936780) (lf 129754989936780)) (node (lf 66526963769431) (lf 13154115652) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599003) (lf 103366441533496) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 113260637044800) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 1117015860944044078) (lf 35737953558581) (lf 35737953558581)) (node (lf 1153045214564941984) (lf 7748263089678137262088) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067569) (lf 891810588660383794) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 100059182432272) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601568) (lf 900822184887844922) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136904835899593) (lf 8117234002149041668108) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326251) (lf 990899676335767620) (lf 3326251) (lf 3326251))) (node (node (lf 1564827) (lf 10200973336) (lf 1564827) (lf 1564827)) (node (lf 129206509461643) (lf 136354072559706) (lf 129206509461643) (lf 129206509461643)) (node (lf 66528306044981) (lf 91269397528596) (lf 66528306044981) (lf 66528306044981)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3342697) (lf 286739) (lf 286739)) (node (lf 123156108116120) (lf 927825091357048856) (lf 123156108116120) (lf 123156108116120)) (node (lf 12322920488879339945998) (lf 666607518017028104) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130803) (lf 9002839851673342902292) (lf 16712130803) (lf 16712130803))) (node (node (lf 2885902347) (lf 927831143905607708) (lf 2885902347) (lf 2885902347)) (node (lf 1089973376620322978) (lf 8043681221830785957916) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733373595) (lf 16376127604) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067180253) (lf 111063828348996) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 86321931657349) (lf 1117005970372755534) (lf 86321931657349) (lf 86321931657349)) (node (lf 67623924949035) (lf 524340) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990819) (lf 120955406614536) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 9002893914660080746552) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 7516717072) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768226848834) (lf 14362001472) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941613) (lf 7231952416195958210572) (lf 1941613) (lf 1941613)) (node (lf 3440955) (lf 8707908148962381332554) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 10201464856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 12818939916) (lf 1728595) (lf 1728595)) (node (lf 66528305946681) (lf 103365233573926) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15944059559941) (lf 100066497314868) (lf 15944059559941) (lf 15944059559941)) (node (lf 93091568025198314593337364) (lf 9298275991627431346204) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321693) (lf 909835982755938374) (lf 6510321693) (lf 6510321693)) (node (lf 9335178535360133824700) (lf 134153975529546) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282159251) (lf 1117012565295038554) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 917556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449944167) (lf 7305793433487435923464) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 8707746011679214305340) (lf 3178773) (lf 3178773))) (node (node (lf 121506840682645) (lf 1008923970718318608) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 113263120072776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 7748515293456293724172) (lf 16040911055) (lf 16040911055)) (lf 3162439))) (node (node (node (lf 4764803079) (lf 10939293760) (lf 4764803079) (lf 4764803079)) (node (lf 15772115115) (lf 900805692213280796) (lf 15772115115) (lf 15772115115)) (node (lf 103367511432038939215151126) (lf 1044916484390510612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360888) (lf 134151828045866) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10035172900632860393480) (lf 1116999922186387510) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669479) (lf 524334) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 120952655151192) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 6936804525309719674918) (lf 2105535) (lf 2105535))) (node (node (lf 84122774184073) (lf 83570400100368) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091037) (lf 1116992771199598646) (lf 16980091037) (lf 16980091037)) (node (lf 1908841) (lf 1044909887320686600) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 7453376426261984362564) (lf 3490079) (lf 3490079))) (node (node (lf 221199) (lf 819738698689396760) (lf 221199) (lf 221199)) (node (lf 13490512009) (lf 123159127523406) (lf 13490512009) (lf 13490512009)) (node (lf 16846332147) (lf 9002920912068589207564) (lf 16846332147) (lf 16846332147)) (lf 3195219))) (node (node (node (lf 13745036271621) (lf 136350381572112) (lf 13745036271621) (lf 13745036271621)) (node (lf 11142328850567594852366) (lf 9297978754052024352796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526426882073) (lf 13557555274) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250203) (lf 115461069619256) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 1597504) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 900819985864507444) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 8707493781512778776584) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 8560235103986494619698) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107389979) (lf 113254932578320) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 109963645616186) (lf 614467) (lf 614467)) (node (lf 1117020816129425608) (lf 97865930522636) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506479) (lf 8560280149878373056580) (lf 3506479) (lf 3506479))) (node (node (lf 1564815) (lf 83570400329752) (lf 1564815) (lf 1564815)) (node (lf 1053962173196812426) (lf 138553498501216) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13724936101522781798452) (lf 103364025614356) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 83570400428056) (lf 417827) (lf 417827)) (node (lf 13893197967) (lf 860280996443275272) (lf 13893197967) (lf 13893197967)) (node (lf 16577880279) (lf 882786896731209748) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476770955) (lf 13087506460) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286643) (lf 113260167282716) (lf 33538930286643) (lf 33538930286643)) (node (lf 8191345281055680184474) (lf 909820589593149482) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 129755526299716) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83572884127876) (lf 15033172003) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550600218) (lf 136347495432244) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 7231925392399170682888) (lf 7852597349) (lf 7852597349)) (node (lf 3416479) (lf 8707773031077955321912) (lf 3416479) (lf 3416479))) (node (node (lf 85837127537679366701088780) (lf 981894675969933328) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821735768159698950) (lf 16643981376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584194661) (lf 8560117989505461846028) (lf 7584194661) (lf 7584194661)) (node (lf 3375425) (lf 1062970465587003480) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 12416508041) (lf 963853890657894424) (lf 12416508041) (lf 12416508041)) (node (lf 12470512453668770955282) (lf 909832137485139980) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950812216) (lf 120957419880486) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537246853) (lf 1335348) (lf 10537246853) (lf 10537246853)) (node (lf 1499191) (lf 109955995041838) (lf 1499191) (lf 1499191)) (node (lf 123709890977949) (lf 1044943972181205062) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056879) (lf 129756465823826) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 1135030262339436640) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311931) (lf 1135024762163740724) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986798631) (lf 8560172030501967134728) (lf 7986798631) (lf 7986798631)) (node (lf 3424537) (lf 8560181066288524214332) (lf 3424537) (lf 3424537))) (node (node (lf 121506572181645) (lf 1135026961187029008) (lf 121506572181645) (lf 121506572181645)) (node (lf 40136939708425) (lf 123158724870216) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577380161132323242088) (lf 8707745985290935238668) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342663))) (node (node (node (lf 10134560903) (lf 89620666875920) (lf 10134560903) (lf 10134560903)) (node (lf 1400973) (lf 819740897712701468) (lf 1400973) (lf 1400973)) (node (lf 118211661586583) (lf 11409285162) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410180968632) (lf 108863597101106) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1224996691971784712) (lf 12483584058) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418967) (lf 14362001454) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827023) (lf 1062970465587028060) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 6936804527508742930474) (lf 2023663) (lf 2023663))) (node (node (lf 101715631349909) (lf 837755296490422288) (lf 101715631349909) (lf 101715631349909)) (node (lf 516151) (lf 117659958689846) (lf 516151) (lf 516151)) (node (lf 108807751488355205487820872) (lf 9003056017858387312648) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227943) (lf 8707755023276515573828) (lf 3227943) (lf 3227943))) (node (node (lf 516111) (lf 963853888912736280) (lf 516111) (lf 516111)) (node (lf 15638012041) (lf 8043744299713359953998) (lf 15638012041) (lf 15638012041)) (node (lf 16577880243) (lf 1044912086343942156) (lf 16577880243) (lf 16577880243)) (lf 3342675))) (node (node (node (lf 9740205143286557491204) (lf 107212584779800) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 30240126951443) (lf 8264979100320919928860) (lf 30240126951443) (lf 30240126951443)) (node (lf 66526426767385) (lf 720959) (lf 66526426767385) (lf 66526426767385)) (node (lf 2072701) (lf 129754720993336) (lf 2072701) (lf 2072701))) (node (node (lf 14161436819) (lf 136350381572160) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119897) (lf 1008906378532012084) (lf 66524279119897) (lf 66524279119897)) (node (lf 106994141370981130044981282) (lf 7231790284410349322248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 7231970454783723536440) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698127515) (lf 123151745187856) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 119859250413626) (lf 1663171) (lf 1663171)) (node (lf 7449960491) (lf 108861046964236) (lf 7449960491) (lf 7449960491)) (node (lf 3309875) (lf 8707773038774536716358) (lf 3309875) (lf 3309875))) (node (node (lf 2214830097) (lf 819738699360550936) (lf 2214830097) (lf 2214830097)) (node (lf 5033730061) (lf 8265123247394833252438) (lf 5033730061) (lf 5033730061)) (node (lf 1135043461982863588) (lf 115458653700116) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 7896107267041817853976) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 909801897895477256) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577650871) (lf 909808494495481876) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476885643) (lf 89620667564060) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299827) (lf 123155772080156) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810525) (lf 97862910935090) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 120959567364166) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3691192343) (lf 1597552) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393259) (lf 109958679560244) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564549) (lf 7231952413996934955016) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 1098979471933505592) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736230924) (lf 13825064976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023060679) (lf 1117012562409111616) (lf 127008023060679) (lf 127008023060679)) (node (lf 138554371817700) (lf 7305757406889440149516) (lf 138554371817700) (lf 138554371817700)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 1908921) (lf 1008889886931681304) (lf 1908921) (lf 1908921)) (node (lf 1089990970954113218) (lf 12819005460) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554793) (lf 97867943788586) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1140973575) (lf 10939662388) (lf 1140973575) (lf 1140973575)) (node (lf 30239992635415) (lf 7516618798) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160135155868) (lf 990902981514461258) (lf 123160135155868) (lf 123160135155868)) (node (lf 1007711) (lf 15838576728) (lf 1007711) (lf 1007711))) (node (node (lf 31337759285257) (lf 702645106632753168) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738221977629) (lf 138546787516468) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638257863) (lf 8560181037701221892104) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 9002920938456868274236) (lf 3440925) (lf 3440925))) (node (node (lf 8117288054694580748428) (lf 702645109048705048) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333745221) (lf 8043744296414825070664) (lf 57730333745221) (lf 57730333745221)) (node (lf 1657395039200723048) (lf 891789697939456012) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3391821))) (node (node (node (lf 13355835527) (lf 10939269136) (lf 13355835527) (lf 13355835527)) (node (lf 1548429) (lf 927827290380206108) (lf 1548429) (lf 1548429)) (node (lf 1108007568553951382) (lf 12348809272) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255266875) (lf 120958225186866) (lf 8255266875) (lf 8255266875))) (node (node (lf 5570207763) (lf 1135009371618508858) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 16643981358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695200) (lf 6789032397843495747592) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 9002839868166017318962) (lf 1958079) (lf 1958079))) (node (node (lf 828750302635278484) (lf 1008892084880637968) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 70922862567481) (lf 136351656640566) (lf 70922862567481) (lf 70922862567481)) (node (lf 13282196226605860028488) (lf 7231790286609372577804) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195179) (lf 8560199085085080240196) (lf 3195179) (lf 3195179))) (node (node (lf 1319055) (lf 819738698689445912) (lf 1319055) (lf 1319055)) (node (lf 5302214667) (lf 136353804124246) (lf 5302214667) (lf 5302214667)) (node (lf 2007157) (lf 8707854071681992327180) (lf 2007157) (lf 2007157)) (lf 3178841))) (node (node (node (lf 10268778629) (lf 89620399128600) (lf 10268778629) (lf 10268778629)) (node (lf 92487031301390908245950482) (lf 927827290380304412) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12691900407449987383320) (lf 14764728412) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 68726792364093) (lf 111063291478076) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 29139004465171) (lf 138546787147840) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622839) (lf 102258876825652) (lf 16711622839) (lf 16711622839)) (node (lf 1876163) (lf 97865662087176) (lf 1876163) (lf 1876163)) (node (lf 141304157634784) (lf 8707709980683172020280) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 14698111115) (lf 1116992771199516688) (lf 14698111115) (lf 14698111115)) (node (lf 125907571875973) (lf 138550948364346) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726091) (lf 120955675049996) (lf 15906726091) (lf 15906726091)) (node (lf 3408183) (lf 1062958370959065158) (lf 3408183) (lf 3408183))) (node (node (lf 4362346521) (lf 8264961083723387158552) (lf 4362346521) (lf 4362346521)) (node (lf 7315628101) (lf 1117010363386036310) (lf 7315628101) (lf 7315628101)) (node (lf 138555110105316) (lf 129752305074196) (lf 138555110105316) (lf 138555110105316)) (lf 3195235))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 286725) (lf 286725)) (node (lf 10805813401) (lf 102264782405656) (lf 10805813401) (lf 10805813401)) (node (lf 1495254454881517580) (lf 9298276029010826690656) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 7986896951) (lf 7453286327881157722132) (lf 7986896951) (lf 7986896951))) (node (node (lf 1138699) (lf 819744752848519196) (lf 1138699) (lf 1138699)) (node (lf 133602945163411) (lf 1116978477548437532) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139091) (lf 15839256684) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245805) (lf 129754989428796) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182836931262867980292) (lf 13826023502) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33539064487979) (lf 1135009369000722484) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 111059801817096) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 8117450199120411656248) (lf 3252619) (lf 3252619))) (node (node (lf 33537051025429) (lf 109955995140112) (lf 33537051025429) (lf 33537051025429)) (node (lf 125357547602052) (lf 1117002666804314176) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250155) (lf 801717705391882252) (lf 16846250155) (lf 16846250155)) (node (lf 3326265) (lf 1098989367538155594) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1335443) (lf 3342709) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 117657945423896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1835214) (lf 1044909887320743944) (lf 1835214) (lf 1835214)) (node (lf 70926621122649) (lf 1062930883168370708) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 15944059559947) (lf 1335342) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325524299797) (lf 8265105201110486532124) (lf 64325524299797) (lf 64325524299797)) (node (lf 6241869853) (lf 107758515585092) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345131196) (lf 120959835799626) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893319) (lf 117658683834454) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029098) (lf 14362001460) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906676933) (lf 7305757404690416893960) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 882808886963765308) (lf 3457297) (lf 3457297))) (node (node (lf 121508719730843) (lf 16643981328) (lf 121508719730843) (lf 121508719730843)) (node (lf 7896134315035445444742) (lf 136347495825472) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 8707709956493916209164) (lf 7584210991) (lf 7584210991)) (lf 3260741))) (node (node (node (lf 882786900221427845) (lf 3441023) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10994736874783047434250) (lf 9298275989428408090648) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761367) (lf 945837291984273428) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 11409227818) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13892706443) (lf 13087719478) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 102258876825646) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 115455096979538) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 129757942218856) (lf 2105595) (lf 2105595))) (node (node (lf 84628054144109948558278664) (lf 10200743952) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12685107357) (lf 963870381587300406) (lf 12685107357) (lf 12685107357)) (node (lf 16577781927) (lf 8707773004689676255240) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 8707854098070271393852) (lf 3408159) (lf 3408159))) (node (node (lf 270363) (lf 9150287705672744402968) (lf 270363) (lf 270363)) (node (lf 13490512069) (lf 9298167929425630068808) (lf 13490512069) (lf 13490512069)) (node (lf 8255332403) (lf 8117477196528920117260) (lf 8255332403) (lf 8255332403)) (lf 3490127))) (node (node (node (lf 1122313) (lf 119857706909712) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 1134992876326256668) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332287348761) (lf 14966882372) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980598971) (lf 107764488110136) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 524323) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813337) (lf 1135043453861691438) (lf 31339772813337) (lf 31339772813337)) (node (lf 843877) (lf 630578720528236552) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 8560181060790966075442) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959660571) (lf 102258474123280) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 12482773050) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016101) (lf 8707529812508821061644) (lf 16712016101) (lf 16712016101)) (node (lf 3359023) (lf 1044942872669519940) (lf 3359023) (lf 3359023))) (node (node (lf 1826971) (lf 963853888912785432) (lf 1826971) (lf 1826971)) (node (lf 1053962173398212802) (lf 138553095848026) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727329300533) (lf 93468420816916) (lf 68727329300533) (lf 68727329300533)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 10201071640) (lf 1335331) (lf 1335331)) (node (lf 12322920488879339913230) (lf 12818907144) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130791) (lf 846758099712180244) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033517067) (lf 10469269532) (lf 5033517067) (lf 5033517067)) (node (lf 1089971177395601554) (lf 8265042150715703230492) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407855819) (lf 16375513183) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180221) (lf 13154058308) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 702645114753925252) (lf 1135020366734786638) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 94902964506261946789871642) (lf 119852807749684) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8929278100447367282850) (lf 127552476479496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 891813887195267128) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569877) (lf 136347495432208) (lf 51131384569877) (lf 51131384569877)) (node (lf 98530627489893313900199942) (lf 14630469696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930667) (lf 7453313345080875483148) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506491) (lf 9003074068540780544074) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 1515687) (lf 136349643374616) (lf 1515687) (lf 1515687)) (node (lf 12470512453668972421186) (lf 9396019212) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66527500640313) (lf 107763280150566) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1140957189) (lf 102265520603188) (lf 1140957189) (lf 1140957189)) (node (lf 11363716797751741530132) (lf 100059182432302) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725987057693) (lf 945864779774967878) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872510601273245884) (lf 14093582418) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14429642899) (lf 1117012567442522202) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 16643981364) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 7453367386077380771848) (lf 7047274567) (lf 7047274567)) (node (lf 3195157) (lf 9002893916859104002108) (lf 3195157) (lf 3195157))) (node (node (lf 121506840682637) (lf 1117010363385823248) (lf 121506840682637) (lf 121506840682637)) (node (lf 1646665) (lf 7896134315027861192776) (lf 1646665) (lf 1646665)) (node (lf 131407344877774) (lf 882782498684698636) (lf 131407344877774) (lf 131407344877774)) (lf 3211591))) (node (node (node (lf 2617368583) (lf 109962102112323) (lf 2617368583) (lf 2617368583)) (node (lf 15771984011) (lf 927827290380156956) (lf 15771984011) (lf 15771984011)) (node (lf 103367511432038939215052822) (lf 1062930883168428052) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284664) (lf 101167015591986) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10035172900632860393480) (lf 1135007172595253302) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669463) (lf 136347495432238) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843423) (lf 127550328922200) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 9002857875967457067046) (lf 2056439) (lf 2056439))) (node (node (lf 101715094462613) (lf 1116976278524854288) (lf 101715094462613) (lf 101715094462613)) (node (lf 138551150198940) (lf 1135007169977516086) (lf 138551150198940) (lf 138551150198940)) (node (lf 66528037642343) (lf 1062924286098604040) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 891820484265033796) (lf 3522847) (lf 3522847))) (node (node (lf 778267) (lf 83567179055128) (lf 778267) (lf 778267)) (node (lf 15638012101) (lf 13825343566) (lf 15638012101) (lf 15638012101)) (node (lf 16443662547) (lf 945832893468000268) (lf 16443662547) (lf 16443662547)) (lf 3227987))) (node (node (node (lf 40133315338245) (lf 138549404860432) (lf 40133315338245) (lf 40133315338245)) (node (lf 11142328850567594819598) (lf 837755296893321244) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769417) (lf 13556768842) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846250171) (lf 12348751928) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161207443) (lf 119857706909760) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 12214255668) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 9002641686692668473352) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 990889780731117618) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361555) (lf 426000) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 7896107285733515526202) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 101164465455116) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 8707854102468317904964) (lf 3162419) (lf 3162419))) (node (node (lf 8191210140627507527822) (lf 1116976278525083672) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 16643981424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104933028083) (lf 107762072190996) (lf 139104933028083) (lf 139104933028083)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 1116976278525181976) (lf 1368227) (lf 1368227)) (node (lf 16040714439) (lf 828737104602660872) (lf 16040714439) (lf 16040714439)) (node (lf 16577880247) (lf 8117450179329202356244) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624254603) (lf 981874339434151964) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579221) (lf 8265069172313467502620) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675162) (lf 945860936517435434) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719037) (lf 134153572876356) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85771907383428) (lf 15033172035) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648939) (lf 138546787123252) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258181) (lf 7305712368694143107080) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 9002920936257845018680) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280084) (lf 1008916274136809488) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 16912449600) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389533805) (lf 8707691942095406694412) (lf 8389533805) (lf 8389533805)) (node (lf 3408193) (lf 1062977062656868440) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 15637880999) (lf 9150548914451132366872) (lf 15637880999) (lf 15637880999)) (node (lf 102158438020456222074355730) (lf 945860934504169484) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643491687329514818043960) (lf 127554489745446) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85771370446980) (lf 548916) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339772796967) (lf 113254932578350) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 1062958370959122502) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 134154512400466) (lf 1056863) (lf 1056863))) (node (node (lf 7896026202252887867526) (lf 136350381572208) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064504349) (lf 119854284357684) (lf 33539064504349) (lf 33539064504349)) (node (lf 6912794663) (lf 8707745983091911983112) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 7748542341442337062972) (lf 3490073) (lf 3490073))) (node (node (lf 121508719730837) (lf 1117015860944044048) (lf 121508719730837) (lf 121508719730837)) (node (lf 57730333745223) (lf 13422690376) (lf 57730333745223) (lf 57730333745223)) (node (lf 13577380161132323242088) (lf 9002893890470824935436) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3424585))) (node (node (node (lf 11208302727) (lf 10939170832) (lf 11208302727) (lf 11208302727)) (node (lf 1941675) (lf 837755296490618908) (lf 1941675) (lf 1941675)) (node (lf 135804116066455) (lf 14966669354) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 111062620389426) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971768328) (lf 13087752250) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135801968320663) (lf 14630469678) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 1062977062656868447) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 9002857878166480322602) (lf 2023647) (lf 2023647))) (node (node (lf 101715094446217) (lf 85766202163216) (lf 101715094446217) (lf 101715094446217)) (node (lf 516143) (lf 119858981978166) (lf 516143) (lf 516143)) (node (lf 13282160193960349040712) (lf 9003074032256896827400) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309863) (lf 7748542345840383574084) (lf 3309863) (lf 3309863))) (node (node (lf 86441664369572614215221262) (lf 1008889885857529880) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1044945627757707400) (lf 119861129461846) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846315731) (lf 1062926485121859596) (lf 16846315731) (lf 16846315731)) (lf 3359063))) (node (node (node (lf 10268778631) (lf 13087473688) (lf 10268778631) (lf 10268778631)) (node (lf 63225610018867) (lf 837755300114546716) (lf 63225610018867) (lf 63225610018867)) (node (lf 12691900407449987498056) (lf 1564760) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727732084845) (lf 134152767569976) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7748434236364146507923) (lf 136347495456832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 100063074762804) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 666607517547266056) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 7453331383668640809016) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627475) (lf 138546787024912) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 123157785346106) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 111060070252556) (lf 7181262891) (lf 7181262891)) (node (lf 3375413) (lf 945864779305205830) (lf 3375413) (lf 3375413))) (node (node (lf 4362346525) (lf 7379517368183718068248) (lf 4362346525) (lf 4362346525)) (node (lf 7315628107) (lf 1008923971792142422) (lf 7315628107) (lf 7315628107)) (node (lf 138555110105330) (lf 9932832788) (lf 138555110105330) (lf 138555110105330)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 1335431) (lf 1335431)) (node (lf 30239724199943) (lf 8265042148516679974936) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092016033906830) (lf 945830694914506760) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9150697582724241866934) (lf 8707773011286746021908) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624369291) (lf 1116982328255512604) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412501) (lf 10469900316) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510321755) (lf 1062947375842844722) (lf 6510321755) (lf 6510321755)) (node (lf 139104664527037) (lf 127556637229126) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838675991) (lf 16644333688) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 1135017065582231604) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906709733) (lf 7305739390291907379208) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 8707854095871248138296) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 14362001424) (lf 86322065875085) (lf 86322065875085)) (node (lf 118210990497927) (lf 1135026961187029056) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 7453331359479384997900) (lf 1957999) (lf 1957999)) (lf 3522881))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 1908873) (lf 9150593950447406153752) (lf 1908873) (lf 1908873)) (node (lf 981902380672499858) (lf 9932890132) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554745) (lf 101166478721066) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3154255887) (lf 138549404860468) (lf 3154255887) (lf 3154255887)) (node (lf 65424633258023) (lf 138546787024942) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135030266232520860) (lf 990902975072010314) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974959) (lf 16375513176) (lf 974959) (lf 974959))) (node (node (lf 48929945329673) (lf 83565970915344) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723839311925) (lf 102266795671606) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638257831) (lf 8707754990291166740488) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 990895278289256508) (lf 3473693) (lf 3473693))) (node (node (lf 8117414157133615939732) (lf 7600761203478323494936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 48933166948361) (lf 8265105225299742343240) (lf 48933166948361) (lf 48933166948361)) (node (lf 1657395039200706664) (lf 8560181039900245147660) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3457357))) (node (node (node (lf 11208417415) (lf 113260637044752) (lf 11208417415) (lf 11208417415)) (node (lf 1941693) (lf 10469408796) (lf 1941693) (lf 1941693)) (node (lf 1108007568553853078) (lf 12819333180) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 127555295051826) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422773267) (lf 109955995140131) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 16912449582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450662432) (lf 7231754255613330292744) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445859000902036996286) (lf 9002857882564526833714) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 828746454143238280) (lf 1134992876326060048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806208975238779568160) (lf 138550679928886) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136904835915977) (lf 7453151215494289850380) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244331) (lf 8707773037675025088580) (lf 3244331) (lf 3244331))) (node (node (lf 1564833) (lf 837753097467363352) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 138552827412566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528306159669) (lf 8707908114877520871436) (lf 66528306159669) (lf 66528306159669)) (lf 3211609))) (node (node (node (lf 110511187370117) (lf 1116982327987077144) (lf 110511187370117) (lf 110511187370117)) (node (lf 92487031319405306755432466) (lf 10469507100) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794139) (lf 15570821224) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 115461338054716) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 29139004497941) (lf 13422362659) (lf 29139004497941) (lf 29139004497941)) (node (lf 136901614297241) (lf 900822184887795764) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876131) (lf 101164197019656) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 9002857885863061717048) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 12482723856) (lf 14698373275) (lf 14698373275)) (node (lf 125357748953282) (lf 13422362688) (lf 125357748953282) (lf 125357748953282)) (node (lf 15906726059) (lf 127552744914956) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 8707908146763358076998) (lf 3424567) (lf 3424567))) (node (node (lf 6509830169) (lf 819738702581776408) (lf 6509830169) (lf 6509830169)) (node (lf 6241689613) (lf 9298276023513268551766) (lf 6241689613) (lf 6241689613)) (node (lf 2023543) (lf 134150351650836) (lf 2023543) (lf 2023543)) (lf 3228003))))))
set_option maxRecDepth 524288 in
private def p34779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1c016870706e200c428885270a52322c6fe8c871d963fe431484091c721d64357806d1d411c1e13087071fd63b1a383c5230a4e3b1a382c22500663fea2bac4570c3d102629887bb070315642048750844b00cc017802d1faa35cc6c083710a4e0e0c7f183c71b0635ec6ba85150c5201b62978fef1fb9001e11180bf00de01b406080b9006200b41c082250aea0dc400382551ffd001e11285751fee00b47f183711fb609540d9802d0ea63f7400387af0e0e1c143ae8fe918ae314c3ac47538a263a8c74d8e451cf618a47f4867b0eb61f3a383ce291c623fa43d68fdc8d5f0f1c5264575806600c46f78c6318ce00b42ba8fe90eba1c143a987af0f763f747178e8b06e61d647fa44e980423e8a112c031005a089427487731bf513a61128371005a1abc1c38371005a148c2748c8318fe38dc3838759833e06a405981ef01ca1d62357c02d06e2001c35783831fd60f1c74f46af8a463f7c27446ad8d5a1b1c357422580663a4c45282248eb3085c05b802b033e1d62452c033006237bc033802d000e3a2c1b983cb047a229452689d1035202cc7d4cb4d02c11d660d48fa88e27086c7e04225846638ba004c7130eb1001e0048007000214dc11283911c971d5c3d9c7eb0f650e0603780c1006600bc0168d7306e20e047f08d8287033f54289802f00660e046b947bf908a20423dcc8330f711eb638a875c8e031c043d647bb800e000429882248e1f1eb4204c833100d088e05f80c1039a0724019802f006200b400480070006060c7f68223016e025404b8e4b1ffa15dc12387630e1e1eec1ef84a7032a102439f88190f7d3ff61308eaa9c9709847254ff984c23af2111cfed030600b405b809504463fe41b880bf00de03040188ffd1fff379c7f4875d0e0a1ebc7ee8fdb1be13ff67f681831fed1d6e419875a9ff7098474a4ff983063fb401980311bde3fde0168ff5816e3fce01081169fdb00cc017802d1ae60dc47f68d811fe3149c1c34fef8f661564387880a9fdb00bc0198d7306e200b41c3802f006635cc2948d830446144c03780c1070300b41c087011fda18a46bd4381805e00cc6b98371005a1eb47ee83809fdb201c1b885590a5e0e061c083c71ae93fa600380030ae6091a7f2c12b03dd1e1e38987868f9f201c40f87ce8fa31c2c3e84fdd80120004721c52f0721202638288088f9f156427785e8844702fc060802d1faa088c3e7877309d11f3e0c1802d0e0e3fac7f4470786e23f54019802d0012001c002800309f6148c2938ec71fca15cc12380b70ebe1d8c01080970e0e1c3c75487cf0f760f7c23f838108860f1c7598ebb1d3e170c22484328447088c0198e2f04663a4a38ac7050f5d088e0c180bf00de0304019802d0012001c00082230e2a14c411287570e1e1ecc1c88e430aea0dc405b80951fb63912721c033005e00b46b98d75078e2b2e1b883808e2b00cc0168fd509d21dcc2bac2551c8513a612a8e48880f0dc41c242458ea620d43b84223817e01bc019802f000e000c00082230a6208943a887530e021c14403875d048e13a42b985750aee155c2ac86eb0b76204c38a87bd080d088e05f806f005a09147ea82231fd23fac0198007000600047ee82611d2a15cc123875d0e0a1d4c11285371d160f2c565833d15693fa6019802d1d263f9e1b88386844700cc01880070006000427d84ff1fbe148c28f8e531bde3a540748573048e1d74382875304460ad41474fdf89fa00cc01680070006000474982611d8e15cc123875d0e0a1d4c11285371d3e3f6e1e383809fab00cc017802d1faa35cc7f58d7e9fb31b942de44ed906a1d4a122c0bf00de0304019802d0012001c001800109da08943a987570e0a1c3c3ae87b3048a0e441838fd91fb63f743b9c5231fd513b6019802d000e0014001800109da13bc29b82470eba1d7c38287070ea61dcc11182b71fb23f7c183827f053a3f947f38fe91fd70dc41e783829fd308f47334fe78a42148c74b4fe59d263b247f1c3711fc314a41c34fdf9fb6097411e8e649fbb097473c4fdb84ba3a127ecc033005e00b47ea8d731afe35d41b883cb07053f5e07481169fab35cc2918d7e9fa720cc3a84fd190521d7a7e7c5310ab13f3607581169f971fcc7e4c8190e4d3f1e097813300553f16098812d00552d360938125005520de3328175092d1c6605f80d483ab07540e6865b062a1a143c48845106d0d961a883648e2f169c37884c9017e080c26e87ed0fe61c6438b87e50e4e205c24180d307f616ea500c09904a117f6074828e8bef17f427d85f693eb28045a682f505d227d25a6ca01169a0b9c50b4a0185e60b941788a009f87269c4d18465133d3f0607485d1051d3efe0ed81e103813ef67de8f0707ea3c4a7dec3f907fe3c0a7ddc207025205827dcc17102ea0fb27dbcfb71e2a10047814fb787f60fd47854fb588023c8a7d9c1a3035a07ba7d8c1dd03c607027a3cfb11b4e0ffc7a34fb188020ff46d24d3b87660f041de8d3a9f5f085c281828504593eb67d68faf1f623a227d6cfad05460a547314fb1853239427a4c37506e23cbc79e83f11e913ebe7328fad9cee0a747274fab80b63ea602f81ee9f4f0bec094815e9f4b010c1c34fa38082045a7d0cfa11f4600bc6ac4fa399e23e86018803519b53e7e7cf8dd707fe3e527cfc40107fa374a7cec20506c5) (ReplayFast.packedGroup 6 0x203c41147e1901e1f823c8c80f0f211f7e41a87de8ff720cc3fd46ff90661bfa3e5c8330f951b1642586c4900b21243624803908e1b12400c8430d8913d640084f48ffb1ff427a47fb8ff613d23a7c80509e91d3640184f483af1d340eb474b8e96075a3a4c74f03ad1d163a481d68e231d140eb400f8e22003a386c70d001d1c26384800e8e071c0c00746ff8dfe003a840c0451fcd0c3e1a9830e86270d4c189431586a60c52240c4c909011136265844c88a3132c228444b8996112a227c4cb089d103e266840e886b0dbc21a44db898e136a26cc4c709b13fc61b88ff0a0cf1344833505986b241621c2c371070904662688118a087133c8214fa586e23e92814c4d32051412610c9048a0730d6481c504186ee410283fc203202d3f6e37a8fdaa04315dc810500d86ea4032807c375201d11162ed84449fdb0dd47f6470784361c1a7e0c3531f813ffe1ba8ffe99070dac641438780860e1a1c1c371070508961b8822480df0d640374837896e20da20fc4d5083d124e268849286ff0dc41bf43ef86ea0fba1f4c37507d10f9e1ba83e68bfb086c2fe42db86b60b6a16fc35b05bd0b861ad82e0887b0ddc21e432d86b20cb2193c359064d0c961ac8324845b085c1164a0184322802145c21b05150a3e10d828e887f0ddc21f43ab86e60eaa230c4d308c1117e269845e88bb134c22e42d986b60b6216ec35b05b90a4e10d8292851b086c146429184360a42128c21904a10eb61b983ac87530dcc1d443a586e60e921d3c373074d0fae1ba83ea87db0dd41f6444386ee110a22cc4d308b1116e269845a89cb133c272449b89a2126a24bc4d1092d125626884948933134424c4fb986ea3ee2831c37320c5418617f90608d5f134c3574e2f843638ba3d6c35b0f5941f60218772a0f701147f15079827e37e283bc1b7022541d63f88735905a1cd23a3c74703ad41ce01c837a8eff20b43bf507182e606ea837c7a9104941b606d9050a0d71cc4412506984160582833c17d0231419602b806307ad418e031854907590dee1b4837aa0c30d6c309812905b9417e33284b70d5111061bb8440a09b04ac826505d83ee0ccc0b38196a0b707e43fc81970e871e843a150598cce0c9a26fc4c709bd0e1601f8384a0af0d6c09482d8a0ab1fc4415c82d105537361f984011b99414e36486cf0d4941461b48039020a1ffc1bd44418bb61102827c171016606ea826c4d30c320e7422f444181ea1102825c3d708220eb2824c3750b12143a823c4cf04161be4272432986b20ca2822c1d903c20562821c20b09c91d963c98764a08303ac22145478a8e150c36f427d842a09f281fc20702b140f65508b7b06662e5281dc37701d6110281cc667065140de1bb8440a06b14bc026855900ea3ece405871f8fd61c7a36bc6d90dae3eca3dfc5bd0ecf1efc3b35033817e09ba818c4f5044e0024402432b86b20caa817c3590cce0caa816c17303813d9e25c842a9e9f1b8c2f186829bbb145c2ac4dcb842602241244dc787ae105c1d64db59b6a3d9c1dd8f4e9b6b0f041da8f7a9b6311d45df4d5b88da119c2358bc4962b2c540a1813f1ab52c566c8813d1ac527be4f78b151b620fcc6ee4b1593de2c541f88db49b570f0428b837a962b0fdc4f74af988260fba4f7cdcb1b8e0ff46d549dd93ea27744f78aeb05ee2be24f7c2eb05de2c524eec9f513de277417689e0a0571b3c3638652a05304ac22e502786b217342e8832c9edf0fe41fa8f6ea04b07640f0815aa0470d642e685d1064d4086109808f04911ea63f587a8a03f07640f081608e631fac39848298d4217da3ffc7ab0e671e4c399475f87fa0ffc67647278a02140c339412184061bc426385a706ae02fc18287ed0fe6211440c87450ece210c3938817203a09bc06980d50b7616f412185310096022401785730a2609243b1875f0fd620a438687ff0eaa003c27a82270242181c0eb86c502ca195c195501d8b4e0d5c05f826ca0371b9432c8597094a1a142dd8813907220ec40950198dd20d8a80bc4c70de213723acc0b30eb2016c015476f8b8a036c082827d0ede1cb280ad0010dee1b7a324c6410c921b7a809c13f02091dbe419876e82c7143c2f7859c82bf057c0ed8162888b03d422242c386aa0b0a7edc3511fb540462338a30850f00ac7e2828705b9403e04b83e8a01b05d40b883e8a0171e54804c8450ecd401e26384dd032a40163f7873b90761cea801c12b02c1400633186610a1d3ffe04b83ea9ffb07340694ffb8cca12dc3554ff782d2120a7f7c5a70b793fb604b83ec9fd712dc7f4c34d0d593f8626382051fb613747efc79d0feb1fdc3fa4fdb840a0d9a7e0c65f02da0c4a722c4d106b219c436f4383808a0e0a717c5db01ea0a3a0e2c5cb0a1e183c2fc41c3838607640e24c8b853e036c0834c838a6e01441c9471d906a1c72633c03b016d195602081b3022d194632a86c90ca1315e38087a2949b081c0ae48a58cf617b23ddc1b50f5f010405b470b8e16208c2f647ad8c3a04d416e47538126006c0098091010a1d460a9814d03dd0e1e28584fb070d1c1e2ec867105211c1606e81068d5f187409a845c881318f432186de844b010c1c141198cca125a089c119002a044a111c3750b1202841f5406f8cde0c9a036c0e701ca07ba003c0b9005a030403780bf0446001c112870506e2)) (q (ReplayFast.packedGroup 6 0xb0c41691c18ef61e528dfc6f3218f080486351058bb244128dec65b0d0946ee05881f5033146e62948224a36f082c09584e50d92117a8dac60108d218c28d9c54d229e0f5a8d8c57f0b3944260629108a35f1f4427a4e15880238528d6c12b02b546ae0e680d4a35305fc3388496a34f1bec32751a58df6466a8d1d0a306cd46860b3919f8cb60c4a8cec349205d466e10484e4a333080c26f51938c16048c1624db18efe1e325ffc47308ce2ffa6adc5a50b752fe6177811d0c060b12519c46d17b1287e5fc8a3f143e11a45194bf99ab636c45fc4a37a32628ba50eca1d08e228da83ac13508c12f060ff9074943b46645e08473143946662328467144128de2378463146d18d630086349f1705bc0dd4f5b93de20e47ad84011f1503be07980ef03dd465e7c28dd707ea3da27cfcf9f1ec946562388bb8a32711bc50d519187a244fa8c7c4ab095a2a8a8c6c1fd067e1ba41788362a3171ba432c84a521d946261ac817303dd461e0b9832aa2433ebc890506fa0de17a28a9c12322a546168ad8faca307011408a51818f161e5a88ec34b2239428610290a0a17f197c85f517f82e640e28bec2e512f9446e2e8911aa2f717442fc51798402407437990090f2a0d9a8bbc1f50dca02c48944ffd83ea1ca43a08ffca1e702c40fa90f322eb3f2c069511fa23e034a8b4d16902f20a2a8b9c5250be945c60258226829701c40a551699c5e45a4146516f81fe07cc0cb516d8cb21a128b5c4ab09622aa28b4c5d9092d459e367870705b9459601e8084a2c704b416c516185b2185c148515f84e63f028aec2730625456e074828aa2b304d422f51578256117a3c2c7850d8945561bb83750929454e30582c2a2a3007408747498e921f228a7c06701a9453602585311fed452e0958f6ea29320243fe51478ef20aaa8a2c70d0ec5450e337824d0655441e1ac9106a28300f4803802aa27f00fc565513d8a8a0eaa89dc12902b944e60ba84b5038144de27c85050bf1449e1259126a26b14842fc51338fce1fba898c793090544be1b28199225b1d043ce512b8182034a894c59721f1449e141802aa24b05bc0b8802aa247173c81d512185a20a3a88fcfc90e951f0e3f387c2a23b05cc817511b8a5217e288cc16d0e2f197c38b51178d921b3c355511584a20992889c6f90cce1aaa888c3db221f1f04206510d8c2a1b7a885c3db221316a420651078cd60ca4882c5d50dbd440e2d4826ca2031e743fa84dea1ff19bc19550fd8d9e117287dc66509661aaa87cc0bf0b4e3f8287bc1670666066285bc341216d43d605f80d2a1e712bc37384dca1a30d0486850f184864072877c529080d3f962698fe4a1db0d9434290eb90461e5a874c10d021600aa873c07101a94396102909ca12342442dd507589be41d40a550e38b4e4312870c0431595431637990c4a1bf073486350dd81a640748048722a1b707a40ac50d98cbe0f6c24150d79f8a0b7a86ac0c5081d434e7ce80d2a1a307dc257909ca19f19c424d50cd82520b7284cc5a52131432e060840f077616f2864c0bf218f0d9485180d2a18b429c861d0930b7542ae2cb86e5096205a432c83db0d0a42ac24150c18fca1ce23a3c73b0e8d1d0e3a18840a107066484180d2a17f05b424150bd83ba07a40ad50bb82520b7a7fecffd033142e6293837ea16f1ba41b250b582ea1262859c5a5081942c62a483aaa15f05a425490ad8cb2120a855c793107d1f8e39987e2a15305fc33884988b7f1b5422f45b98b7e1ad42dc50a783ee42963798364a1471ca43ce50a18dea0d9284fc7f50ed9427637a836521373f7c26e50998182103284bc8170b7940160cc900509b942563328498a1271e7c40e5091a11a137a39bc7370f39423e26e908d8fea206a845cf9d01a942263e08722a10f16a4137508581aa3e742de50839f921cfa825c7d10f4d40d632c8480a06707a40b05019a0fe404e7e580d4a00f014c02a81ee9fef1c343a6480583ae20127f0c0d30b763e76395881c9edf0e5c22f4e43818203526d5c0f50bb60a42645c15b15f3004400e811682430d64090475980821d62425c375209521261ba8af8850f0d6c14341638a4a058a38bc49f0e2d211e1dd90348edf08543b7484583f2401a3e7c5150f9d210e018901290770d447f0483987f63dba41ac0331b5520ce1ab9032905b0d4480c481989923fda3fbc36b1c851fae01c8c8a86cf0d441b3426d86ae09b2124c2130491091e109824687bf0db41ef47e984021c6226ec4c709b90e361b5838c87270dac1c942c586aa0b12113c211044d09be1ab826e86230d4c188426b86ae09aa140c215050109fe10a827e8f430d447ce436386a20d8a1b0c35106c10d7e1a8835e88670dbc219438f86d60e3a1c8c36b07210e561b58394885f0dbc217443786de10da218c36f0861120e2648482881b133420647498f421d223cfc7a10f3d1e163d087848e571e8439541d78fee075a3a0c7f70e811f1e3fb87c68f271fdc3f447298fee1ca239bc7f70e6d003e3c9800e8e431e4c390470d8fd61c323e9c7eb0fa5205e40c88168f8b20643e2476b90321daa3bcc82d0ef11f6641687d88f6f20b43db4823907620e23f3c83b0fcd1ef641d87bc8f1720ec3c54801908a2002388c8450e211f9642287e48faf21143eb47c1908a1f023c4c8450f111dee422877a901f) (q (ReplayFast.packedGroup 6 0x1343fb8c39086149be2cb8bb6a4db13ec27b802d002a00446fd8ebb085a49bc1d584470d5e49b476480dd0b8610cc3ea8733020a0a7c1478e5ea4df3a7c93783b91a1d49be224842d1762116c0958a1b24db04fc68750758c3a41d2935c4f909ee10441d4926980360faa933c24b02f60c92932c5cf24c7121482052398dea137261dc3f31875477e0fb912e98b3038c2e4843498a71a74616c5250bf51d3609f80748da714948ef41078f3e20c204ac10718b230b43a68c5b24721b4c61e8c5f0536036c631836900920d641ad809518a60c1c5588ae9044208f411d923b18fe303c1e0883520a21e9409c8809060618842ac46d3820e30b491c8c5f18b20d6c93186d304e60cc45a246d398be1b4c1ac86cd16ce0cf419f8a7316fa06d413086aaa4c730b4083923918be31641ac825518a60c1c58051f7807647da92fc8310f3e0d9a636c6ef06cd0256912809518da0fcc643523984ba30b2045c411012e12141f4404f8422022c027800ea3df13e491c474d98b230b48f782950e9947be02482b706b62bba63dc0090f55041e92f810718592c1e19d8b668e9b097462f4107a3de31c4631835906b60a2c8ad828d01b2008428185c10a0a13ec2e88251191a314c0838b07069e06e4131874d18f619e46434b07991a31c463186750e9b098c6438573160e0da40248211104a1d342f485370a6218846348c7f24c30f2c2b64b078fa610d423f83f31fda31b2083cc8d18e2318c61e8c5f160e041c1308c86960f1b4c36682610d4d041e01c8359054e19ec4528b07162e20941998106a4bf497c28e8c62a4bf0d641ad91eb1919497628184fb0ad9485601d9214a4b7147c2b648a58b86229292cc35906b6456a92bc5971fc14956024821d0481494e10e80670481494600a801d010902561ac857f0129493e1dd9240a49b18bc2ac524b8a5e155a628c5cf206d01266288233009149265a182ef170d491e2828250a48b31648f78c70a48706d405b470b8f661d3211ac70b0f6101260248235247731fc28b8c628e8b1dfc3a2423598a2012411a47db8a0216723e2c7c50fb5486e292921aa46f0d641ad80e9052548a68e587671065486e2f985050b3941b6292869d0be508d691492370d9a1b64921906d2436194c63181eb03be08d491d815aa43748a491b8c632486486c6348c7f0766491411a923b181e30f463b83d7027e278a922d229246e490c836922f8d9a1b64329506d86b641b44ee830318b541b691b8b2f243631a46318c7f076648bc62c813920da30f491d8c5b0c5e31da921cc7f191a490c597862918ed490e36686d9045e1932920c04d00e948f63158b2ea47314142fa523798c648bc90d835b18fe31a462c83b32472316c11a8c0f0066013491e8c8d0b8a0a7c14e8c3d18be48dc33a837b0f561e9c390880f00ea17a491fc13923b948de1ac9236a47b48bc62c923918b648ec61e829b04be317a91dd21b18d208d4607804d006631fc1d9852f03d61b6422f8c7706f61e8c38083930892448c638523986b20a6414b8295191a30f462f869f246f0d3c0db81b318f60ffc61652358022007408a52338d3e17ea918c03b012e06e405b5229a4523164917c35906b60a341458503245b00741165229a45231fa04ac09504a148a69148231181d48a690d8c6918c6321c1f98c6d0a5e0dac10a922518a615cc914874d0b821724638835b07fa100463d8c2d090a025c22183ed003a48ae280822ca45300cc1dd87a98f520dea912c3591817162405082508093314490d835b181613dc28884f909f6148c2948527045a012400d801d245232341ac835b052631641d782150b8a31dc63f8c690c520d64128852f0ab2314c403852f06d64892914cc5118160d6c913c4f7045a004456552258e021fec3fb85770ae6102c1f58cc2a29345242ac41078e62041a911c0311879488600a8fe6a43f14041f5521d845a00447f34c0b9816314260ac0db053e3054835d06b1085305628a829f182932661c984ef0865325e2198c398fa21ec24d6c46d08e626b261bc9af129e119c4db4c318a2a18a44234c2b899a03140eb4c158b8a47f2605d21b03d60d640ef835b0db23f9c1bf8011002600540168045007e010c11685010a06094422f815b206e305461c8c2b186e30c4605813f0892289a60ac6d903d6117c6348c3d06d63054044921d181d30561b59037182a326464b921d089202a44cf521d809a0d641ad8293075e314c62c821301b631dc37f813f0e3601d290dc35b24331524031822ca42f15f47f65215810a484e00d80b6a42344b40cb520f828601d2906c5232101482e2088222a41314bc1c65207890a3fb2902c0590755480e00a8021016d480629491ff87a20e128fec6290bd547ee0098250a3f314a47d251f780b202128fac3cf06fd47ce2e785f2a3e3148c1bf51ef86b20d6c07a85db052547b62be859ca3d7174414651e986662c1a6e5c5731b95479e1df837aa3cb173c89a51e3836a3e8a8f0c69d0bed477e2e7869d0bf5295e52c8a57066a299a8eec6210605476e1dd852f23b301341c951d78a520e128eac53d0755474e2e480e3086547460758114a39f2bb44f182eb16110f4e1e98523070947362e79040a397169c2dd51c9867e20b28e3c3530cb620028e2d1c516120cd457f51c586720cfc5b251c3866a048c305827305ca) (ReplayFast.packedGroup 6 0x804864476f853e1dba96ac53925a94b1e07892c6a56f080c95b52a38a2e4a8a382c5310e0930ae1ab8c2aa32b11cc8ca510b818a442a86cc16d21b143d610090f4a13b080c84e52cf82624b3a3bac1290ee9468619d91a0a16f07dc85b5139841244e241bc20b200520d61b488348f431bd43d044d189a220da974c51d23cd4b9e24283eca5cb01b408b51598c3a4562971c5390a761b7a970c60305854b7e0108015035e02da96ec175092d4b6e1528d12a5b301841d352d783c2076c0de52d58af2147c28752d38a820ea2968c05d03dd4b3e11482dea59b264c2388946a59737dc14d8e5aa5930d7c8058832a58f079c0f292c5a20a0a4249ec1f7040207f449e52a788ca4a9a961ca7f161a03fc50752c195ca02fc4db52bf86620ccc53152bd84e60ab295dc589014212dc1f650cb8b4a03043ce879b0e521f1c40b90cb01a94ae62d5850ea56f02fc8ba907e90771bd441d52b58182169420752b3813e12341f652b18d961b4435252af8dee192a956c49f20fd44c6252865922da462c41f81c722614aae0fc8196a1ef07dc87b52a985da0bac51f52a78dda18d2952c43f244313ec91052a3876641ca950c4a313414a7e5d8846717694a762e885f4901b203454e529b89f60054203529988922ec2000c00106f54a5e0d981128e5f1c74397529581060582949c041022948ce292923293cf1c843da49ad93ce26b44f549e788ca11cc4f3473785e205260a4873706c5163e24f8c028aab163c2aa5291805e211a947c021021d4a36074810ea517174462952898d4217ea3a4c74908194a1e3e3840ca50b133c26a8426a50742342dd52818ba249fe0748290a4fb1c043e58433086213bc1ed838ca4f7014429b8390a4f32f442368bc88e131f443844a3388e628ca938c527210149b6050858907dd49362e88290a3fb1a8425f51af87b6288a897c0e90229440e2e885faa1db031488150df990a1372858c7ff0201425e23c8e298fbe1e926b5cb3306cd33ee378907f190b42342de4c378de60d82599d0970f3526b62368b3291ff03ac21f444586ee1112452c57d07cd20f637c84b92335209e25880b103ea1b941a090df225d203655184a115351f4e338817f06551e2e273837a8f031ba432c90ec8efb018c858477585f60b7a382c3bd0a2e4932296c9ad186d0df667e829f19e10c5e2ce85010af615e4324925a84ff09fc01f804519e109fe0ea837f007e00b406e852d04fe170c18b8d010e0a1cb43e5837c862f00fc009802d03aa0dfc3ba8d0701ba096467d82130aee170c01f836f078e0f3c18b8d051a1e10cc28a852f235d1dd62e180dd0afa0fb423f84350faa1ccc382825f1a011c16153818b0e091a1633284928c4715f41f5452d83aa0dfc1e780dd03aa0dfc1d7803f04fe170c6878d110a2a14b43e687cb1012207c1e38d051a1614bc31485578bd2165c2aa452d8b8607541bf837d88660c5e01f83c71a0a112468542c78b120fb213fc03f1a250756021803f008a14a4293837d0a4600220c4c4bb02ea13120c2c4bb098a02ae0ba849a8013004c936800919e235646fe84f91bfe02ac6f8926b020b0fec6f940c3878637da055c5c307f637cc1f683eb08fe102c09d87b10fa210bc2248df680d71abc147400989f613e4288802d002a004c00880dd24e2170c0048d1119b601ac68080ab0faa1f2c3b2881f01860a7c67e8291060a0c5c6e58cfa8187170c8fe8d0a815710d423f83ed009f0fec683400989f6144427b8d6b0012170c06e84f90a2213dc1b7804f020a085414f80c30e621f4c4218705104e0134055870c820b13e408287cd0e2a0fec72b83eb0822102c72a813b8a5e0eec0268390820b10d423f83ed07f6395a061c8250b8647f4061872d0f9649ea061c8250b8617ac311862b009e17b433b91fd00d603741b78705020a061409d92790fa2396c3ba821504fa09fc18280c30a6213d42b982511c8d030e3b182c50efa1e043c5876b062a15cc04484f5048e1c2429680c304dd013e2e180dd06de32246428e61053e0b1c13e827f0aae20942f691fd0bd61b8c32d862324f61f543998705020a062c0c48185031a04ec342883d107e1dfc0eb81d5009e18ac162455781ba1cc44218ebc858f03743ba87310fa6210c93d406b854e22940c588250e621c12004c4f70a22170c06e84fb09f20dbc03582a7054a0a3c14880090f6a1f544068433086a111c23f83ab07da0b1c29783bb009a0e442ab88ff07b61d3c2c88eaa858f3a841fd8e9880130c1415a8765001240c471482c71cea39946e583171c7d38a61828e391b9638b418b8e28904f10cc22383ab1d3501ae06e836f24fa2094413873100d549f628885c301ba13e41b791fd24f61f54399806b8e0a041493e806b116602ac007527d8162264a93dc5c301ba49e621a847f07da3af493ac3fb1d4935ae93a836f0b8635ac93c85c301ba1f542198447075635d41dd8b18a4f30dbc2e18d6b01ba1ccc0048105027a35bc14782b5058e35a4818c53122e135ae15382a5051e0a446c08d711ade0ad416383171ad235ac1088531009615cc8185275a4ea49de14f8d6ca4eb170c06e9275020a1cb439787cb0e3a10cc22383ab249e35d293ac13f1af549c69388d82a4e714bc1dd8558a4e33b2c689801301ba13e475f83c307f63ab41f683eb24d611fc2058ea30892)))) (q (q (ReplayFast.packedGroup 6 0x1e72802c0b1095a40129d4c0b1275118de0838636932326441a18968844f014411353ff881a0f649fc4b6b867e2daa0a4c46d029146f62cb91bca7fb076c27253fb866e0ce45444955867a0cc44aa53f9896a42d277bcef51dfa0fcc77b4ba58dde2e923a1c3430e85067607f819ca7ef12c42538be6a7eb178c371820105e647240838634a7e707f40f98956a7e315e42ce53ef840a137a9f6c173068e0ca25b5c33916d54fae2cd850ea7d3208c33f509b8dea426a9f3c0f508854f9625986a4a7c34f849f1d3e3131e0bd44a153e385e20bcc4a753e1965e25a417b8940a7bf0bcc1768aaea6470b94562517da2fa4c8c4c7517da2fa0bcc1768964a2fb45f4597532f80a24cba9eec03b0109257e4af833f0682254a4afc95f067a25da9edc3a300c94f6620b9156a32b04e451b919508ea2ed2571c46715c52b86239846d15c114b609c852ca7af005c01180b6a7ab0e6c03252138022484a9b1c8c515dd4d7626693629e331b4436a935c90e321d41768870974b1b8c5d248f99e1e3c641d98f04919b23e417588cc9b930fc41ff8dc8a2d70cdc5b2458f8b1e45aa9e9c6ef06c545ae8b58c068b1f45ac2c753d181d604425fecda31e720fd47934bf78bf21a9251acbfd17ee28d451e4bf788e611b45fb4a3588ca28d29e7c54107594f361fa8e18a79737f414f8e60a793174414753c794ee2c4c5b5833715092e8637686ef17414f1601780311ac53b46026804b1da14f0e10281f903fe26f29c1c4cb270534ae69583bd07863492695cf2b077e34aa9e0c34317554efe7a08f27078234a29dec46d17614c6e98d846b08ea2f7298dd31b145d4eee2c18250a773128c5d953b78a424ae298ed31d16254eae27b93aaa6134c247524edd85363b729daceff1c120a7c76c5349937a0d0c50c4a1fa69228ba50eca1d143d0a1e9678286a6d74de49b54a7986620cf419f8a78a76714c476853b1942607cc5414149823e05229d7c2f316a54e2e5c68b9508d22dfa6e3cdc70a820f5a0cec33d271644b40ce53ad8a3e4ae29d5c4f90b5d2bc63008af0a75307dc19e938b225a064a556c33d067e2ab29cfca4906822afa53bca7714ca0ccc5824a77867a0cc453b4a53867a0cfc5294aab867a0cfc55546db8dba1b4436d86cb273d4e9e2c083eaa74b024c04881eea747004400980ca9b6b18041c58db5089d4e861399152a73f151c116539d88ca289a8cad19517d54e6e09a937705c14e661e08ce6a04f409c2fa53978bc6297a9cac47317211d0e32c84a902d21d0a9c9c2ef155d4e462a98f96918b03fc535487590ea0bbc462538fa2164e363e3879ca71707dc19e8362a7131f4c25e4f4f8a0614142d74743832e1d0c7a7538785e22cba9c2c16718554e0e30091c6a703085c10d82daa57314e42b64f3b8b5a4ae26d3cf3b1b4e3cb29bfc2f102914df68ab92ed106d3c6e78d8f05080236420a4c1fd01fe0cf40a4537b808204429bac30126e94de61bb837308b14dde10d83770bb6143a9bac6cb0daa4dce2b58652a6e30a9c75f536f853e396a9b6ce9f076a3a4a9b5cfc708bd4da66f78df307e637f270ac5cf0bf118ee7138e151ac518de31d86b30c6d4d9e06581eea6cb07e44ab509b840a0cf484d536387b61d229b0c4031b5d4d1e22f934708b14d7e86c87c322154d7624d81e108c14d6e2f189e4a6b31dfc1615147a28e1e629abc4b721694d56010801d01954d4e09a82e0a6a32a7c07f8b2ca69f1b2c36a864aa0b7416c26e534d9bf63b249a5c29f1cbd1e161aa860b0f0a464a9a4c0ff15414d1e0978442a68b0784170471d823a4b82381c71d0e05124e24c849302f240da84dc4ad21354d0e37a909ba1361e829a0c6f109bd4cfe37884d8a67b12cc24c533b8efe0b126dac1d1081d34ee6da8d3aa6730f041dd8e8aa66f119c5ed5335872e16ba999c3b71ea94cc67db8d971b1a0fcc6c74d459aa635141fd8ceaa65f14dc1ca532d82fe05dc221532b826a0b7a994cd531ee20ed47bf532786961aaa7c6cf8d1bbe0fd47b8530b81e24c2a416c1f7068220b23f3c7e70f2d4c967be8d4f1a7e0ec469b4f7d9efa3d541dc8f689efb0ed41df8f7c8337066c0e3819c97fb3014521846717f94c8e4bc82e912d14c865f78b9305da2d6a98fd31f165e2bdc17789eca63f4c7c17a82e913fd4c7e5b182e714854c7650a82f5174d4c6e2348a26a6330a7c6f353179d4637c414f8e54a62b00fc04253139d2a36041fa8eaaa61b4c345f7531182fe0cb2979d2f31d563a541f88ec2a61f0ff46b9437d86fa344a5fcc6ef03fa2fe2986ca2d08e62fa26a6c5e317e134ee6a68d3b1a614c2e18c8290946f465451b530987e63a3a983c65910014c163ab87b3190547068e093051a060ec4682530587720efc745530387f6103297ac20525e94c063cc877f23253dce0098f72a5ff344c1da8ea2a383342c74783b51d352fe65fc91c106c54bf60188d02a5f70e2c22752f980da043a97bc3bb07823d5297ac6f522021e82979d2f31d220fdc74652f387e60ff47535055a0aa137a978c82b1029367e6cf83f31b354bbe9778e8d07f635ca977c40107e635da6d3c3f51b4d3dce00d80849bc73dcc7c783f51bc54bb602c83a8a5d705bc07b4759842e1d62898c6e9226121262c08848850f142c14352c984024b22914c5a72451448602f9120a193) (ReplayFast.packedGroup 6 0x1bb4a4554f3a7d61a9aa10c211284153c622491da9b4b1a7434f8da4a9df149c8f6477b808602da155c2e904e6196c2f1877b0eee0aaa7afc20b02b91dee3bd87891ebd53b6a02878c9fbf4a9c7ef8874a9d705d410484b5037d447e05f911e88fb184422c445188ee11f408f8450a9d314f41d254e78b9e40a2a63c17d298d52b601d94aca9cb026c1f554e382562106103815a8d03210434054e1a98215dc24c54df8f5a53762ed86aea1d71a0c87593d2a9b703fc59554d98b9a173c96e54d182fe433c22094d0a9af0d3ca6ac4c52351534e0bf94d18ce20ca2420c8410f3e0d920cec2f10339533e292859ca99b14a41bf54cb8a52101c00b850e8aef0dd42928576a99352342e785cb03d61172937d26f1775531e0bc802aa98b44b41b1446183d21182867c17f219d530e26484c717c132e69f98cb8a98319a4336850ea97f30e41c754b38a3a52caa5ec017004e0442947c013251d2f3626684c7179952ee9048c1aa95352a4a5845778afa143a1efc261185d023e26684c9011e15dc1ef54b98c22192aa5bcccb27e6313a714c37b1c5211daa5ad04b06f552ce1bd904b2963132426585c3085d52be11f8c18a95b025c01554ab8996131c09f8479294652a63e587dca94f1f843d85209899a132c90454a58fc211e2a51c4c90996037421854a181d600aaa4fc04d071d05ae3ad808d049205ac37f427d8b9209f2a4ec01d04520a2a21fc489088610fc30a9156a68708149a1536d8bde17c479d4fab86b6184c36f42c781420b1a39ec063293d0746308864c828b3eac11640cf83f603fc058819b0e7a1cfc39a8fc9028a07440675339a93a4ce49b6549f8a920ea2a4ecd0f1a060ecc682549b8c32117aa4cc37d07724c5aa4bcdef053e394a860d1050519346686091ba9a2f2eec58c85e31771345668c8d1707623452a4ac9231242178c45c549382d246eaa48c5d70ba61b7aa47c6150dbe175c230548d8b9a172c36f50878cce0cb2062c0c5210d440637a9100a9171e743fa9198a203081488054898c1e18342874fef8de61fa47ce8fee82970d9c0e887990e6a052a9f5c59927d5468e10091a2a90f04a4105861320c20bfc0ae9281234d421610080c10de61694842548585fe42eaa41c49d1075468e8d180d4829707ec0a5547d8abe51f2a40c6650cc21b3c95785f1268e0e7480052a78de2466292fc6ed05e6497c95343e387c6107aa3fc23f0ca151f62b29000a8f71bdc35254798d7e16f293bd2771ab14c6698c8e3ca8ef17bc9575475814a0252a39c61108bd10ee21d849aa8e3010ca37c523080d51b62a286dea8d74b8c2b64bf789f214145fb4b71a38a2dc2a34d0250379519e29384069b6b11a46da54658df613925fbc66317ed511e1179446a8c70804a1554618b4e4aa2a2fc2fb1f75517619c833f16cd516e100836496e32e241988b708ecf169c137876725531bac9544db58b4a1bac2a985bd102a206c3ec8db4a8b3468c069545782520562a2ac23f047a05626dac7c71b69514e2e7843ca8a3140c2b6544f8b4a50aa084c5a50211513606091bea897011456554498b0a0f9a7adc7990f2a1dfc3c48f5b05854aae37592aaa88f08c40ac5445845e0b82a21d0ed2212430e3e3876c82131bcc86183608207042400281028b6b0f6c2d286e50b2e129432c85b510361e4c3e3848328830734206543d8826088aa0ec5270b39506e1b9943ca3cf00c48f3512181da44822a1c5830a854fce0da941c974b1bb45d2533d83f64fca5d0c6eb17414356332933c8e3b0bbc38e45a98b524352974c03325d14d5e3329356a6571874995517f869645fa3a4c4cd0e910c5e28f83169b8f50246e35341a8364d02a1fc41725a550f62a0850ea81f3d946e983f51f0528ce519940f17d550ee5da8bb908ca2ec29cdd39b0d5d50e602c92d28a7314e42d75437872e456299bd33717d150d65c88a7f09462e3aa19c527070950c625384ad17c150be5648acd06662942a12d4251ae150b62348bdaa67f07dca1352838de24a0c99f5337a66e28b2847c6f1211e16eaa13d42710e9150e2a185aea77f150420b85ae9a5734ac9df542ba84e4292a14cce1076633aaa13d0932815509673c83f51cf9508e8338622a84301447fb4e3180960134718505181ba4142a0fc51b0a2e3b1aa0ec04127a150661999418a1bf1bc486f54078a263aea9f3cdf7027a39ba2edc5db27cd233698d88cca763501c9d8541b8de23212599c6f31666429aa0cc16723bd4f0e0fe82f710e94ec69e193b08c6f1bbc31b8366a77b03bc21f52aba682154c64252a98aa616f2466ca1b277a2ee2440d2a9119a0bdc4fe487190e222028cac16909464aaa51bca37232a28aa43ac6f306cd21c643882f710e92d060b481671681505e99f908da11a16e2880d1011fb550561da8dbea827465451b8a12a1231bc48485395972a4e545075411840a1bd426f8fdf2141382609f8e08a81f2f742338a2ea81b1bcc2db939da1264292519ca33273a28aaa05c6f30b7550261b9837107ad501e9e181fd03ee270a3dec7bd0fdd23369548b609103233444053d98daa4f6299ac541266950163bc92bca8070d347fd54018dda119482a92a6a5c307840f480a3169940162c0841307cd3d7e9708f5b83960c4a4f7c203200920e64f78f5b1072100c1ff8f5ea1b31f9c86c5287a50e)) (q (ReplayFast.packedGroup 6 0x80c84754098ad650225e0c467178154f67628e5d053239c2342c37506ee1a123e1d0b30f86206219dc0b1067554ee3089378a23312d488c52ab88de4aaaa9cc37306ee5196095845aa7a7082ca32513383c2076c0df511982ea455212dcf6d1a660eec7a84029912a44cc48c911927a600a412d8877208e540212dc1fb10c500a64319133123200a40b2817311ae0d4c0ba8913099244640f1891d2916525437c93d30b1a4604a9c825b208621daa9cc1d71036502c4765495aa024f4a899d13311d9522e1b983750b3e169420f8906a26700a40f1886322324f4c0ba891302e6235c32f816522654f4e1b88375107144ce2c686f504060dcc1ba891d093e44cc483841f0b3e423a88cc02902ea244c0b988d727a6246443188a9223224729e9c029014a05cc46b81d910c623b4a3289210dde4f4c19888b8a7a7431c8c0c0bf11513d2623984671e922484308891084b70dcc1bb811d023e096a7adc0c110c53d262339379122100a601488b884b7231c83a8910805300a4491825b067e23b212dc50b09fa00a42fd825b12320824a3294951e91096e014892322aa244c2508e828053142c27e8f5b0bf21ab4014866704b6461a014c4fd0a163d6c2fc892100520dcc1bb88d70522460410381bf1f5a053c41e845b1232244423282fb118e09cc72d518189fa142c7ad85f9124200a400c8877022a0bd40df81f1041254b447688631232522c9e94f5ba2aa244c2858029003254e4463828f22fe235c32f82731eb621dc08a82e7037e0824476891906621e848c08fc09eb709cc1bb82071b6223b4a32891105ca0cc448c860b1eb61e82a9cc6f70a1600a4a9c82910cce461c355825b84b600a400c902d0386081c08a5539805200648308115037e076c17e94fcaa6f49346d580f1023144ee17f913aaa6b165c8475313840e4622977d2ef262547a61a08a5694f3295c53c91e8aa6711bc5ca5531802a004c0d38180aa5f36c46d59060aa5b54b46ff829d1bd154b614d82a71cc554ae34c868d0dbd188e2088622a94b0d1c838549783f2128c82d541f893e12b454d4cc388020fd4661539b8a8a18449024cbd87fe0fd465e5367a92e3a5a2bcc5790af61b7a9a9d3a526cd0e761ce861d273549ae37b86529dd303d435749ff93fe3ba417582e71625483e097881e9de7173c2214ef18daa1b2c3294eefa83e3a542898e929ddb17bc2f8850e9dd73aec3158ebe940b286419c8a049dd327b41728a14958b0b9c56249ff95ee27fc1788b4a9dcf151430883ac9cb339cc3148e769cab02cc9474e078d3a533a702cdab0f59075656581d506fd36c6095881f8c2211723e2c1f909461372226c60108da047c2d280c1081a1f1422648138cfe16de40985b6901f18749a947d5890a176a3dac33904e6457c6d891528e67012c90745e988224b622abcc0b04a60ca22aad4a50f6113ce04d841507d1122e4f39240801310040048e5287270d24262407389165122004c00900e6512c6f4407387f6395c0048de9079e0ebc27983fb080641ec02280731de63bc47778519001a3bac0758fe709f63b9a039d07b079e420428884fb24c6397c1d784f31cb2396c731800d889214bc1b586290b8601cc006800b07261ec43808715101e201c3fe85550bd113ce00483fb09e60f1c72a44f389e6029ca258e0489e7512c70340a7a4d6104420380110026487c1d440738b8614bc28c84490c5210cc3e687cb1012207c2ab400f827e03741b78035009a0ee422487d509e613bc1c987b50e661c840078101014e01ca3eac13f01ba00d4026844908663ba43ea443588220ea2004c3fb080610d400a80211fce13e40048e5d25ce395a21ac435001300241d7952b079e0f1c7768e5ea97f14a42fd4eed9cb600d409f8e551cb2013422491db01ba1ed4774c7330e4204040588072801354ac03380f90b1a02948f8837f299a2b2c0048e58886b3ba421a83fb2a4e395a774c4031cb93b9e72b95271cb910d672d84fb1fce004c1bf85050b8254ac1fd84032a5a0ebc1e783c71de23ba477392e707d60fb40268eed081611fc06e8449297e10d2a96d52b09f60dfc7f380130a0a17041fd84031cba395c1f683c708fe3954a9692e71cb154b606e8435187253c2a95d19119f954a62e79527890a110a94ac20b02520bec94a54858c2652123a2d0a301a11c7608e87450e3943e60fa80b121f11efe2d387bf2039549619990a6aa470baca13433b82ce0cec0cc53fb89f214142fd4a6f8a4647d252bca5714f24fec53755218b9e17eaa8fc51f0b39490e0208097248554762828442aa3709cc76c548da50a5232886c4d3221954668828292a4af1b9492b54a189f61672187c167061d51e622b83ac839345fc194866b0bf5035e01e94a081a303440e480d68c731bac3cc879b1056205ca3c8638aa2f077c0f5815aaa2b1ba40b484a923bd44ce24f83db09ba44cc24146b98d720c4a8dec6e52379544e27b85030bf54236846907e85570ce415555118c26194aa87c47109bd32162d386f1190a4a9a13ec0e304f954369d593f0aa1715f41f655098ac2159c28755078a020f9aa82cbdf08da28c2a81c50909fe1672a80c50709fa1672a7fc50109f215b2156c2f3067e178c15654fd8c260b72a7dd125037553e6041815ea9ef01b401e92e5022a068c3a854f583fa08044a5548b88e6) (q (ReplayFast.packedGroup 6 0x36e605b87af007646b26dbc4af107536b6129832c9b4314dca104d6b83f207dc0fa898a9a47086c10c8671065930ce0fb81f510b924be24d84950cca131206bc01903d2031c064816101ae0572491c923067e0cf4551492396620d0452f4921927a0d7a48ec6f31ad524668658874922701c48d149118a3a0dea486c3bb1e01241e68f83b31a45240e1da83c11e2123b6118933891af090c454c0a504c922262d3888891471b4435448958df64dca444c21d04dd21ee30982de90ef09548c348639f7a364a3fbc6cf0d511e4e7b68db307f23d723c6cde31b9a3d841fd8db68f070ccc1b247038e0601d23a3c6eb21f11c760fe88748e1f1c3c939468581fe465200cc0191ff113f60608f3c86ef081492f42358a2a08d43fb4373867e0bcc3d043718406404a014c7c70f260f6ca2090ac804b4fa43f74019803254e4454837306ee006422d81db06e24de436484e52a723e0443d4019805213f41b8802500321a1482380b729291a1648c891108ca22244904375a6b21e32014c02909fa24441b891a51232118c7978902805313f40c1837112220dd445189190052218c823832f124623b4210891d0402241c2cb944e89fb24441b884fd1f1e3cdc46b86fb084223b4272893d06a207640ee915510ee047c7ad889489fb3e3c1b891a51e6d0dc627e871d12221a141b889188e3b0dc448c87471e5e1c723a3c37109fa1e0a38ec4fd114624421bac90308d224821b8c375004a006405b883d2a0213f4488890d06e20dcc48e89231206165c3a3871d1efa0ec47bf823f1a7d24361ba80a5004a006405b883d084224744918863120e169406088ed0402495a27ed53b121a3dd441e84fc921b465c1ba48c7840e06ec45cc1e102b922a67a4887691471194490488991123cbc34289109113135c3c1cf3712211d2618094f88a171ba48d143758a160dd4798468588c6240a283c6f30b790dd6283850b2a020dc41b983770d0a1e0c1ba83fb111236b2342c37306ee1d1c45c83f51ba211246e045078a0e1a1421087491146218a3a4c749120d228e41e80b111291d26285874907b6244a283c50710c522262248da886eb0dc41b9837506ee24ba3c1c40107e61d223a3c37106e60ddc7b184491ea91c761b88373077a4cca283c50b06e20dcc38e850711121d1ca808449123a248c6d0859707ea3d523a3d50106e20ddc491891d1b42165c79245078a0e1d1c48145078e921e0c283837106e611244818da907e60ef46e08dbf0d46547a3a3c37106e60ddc6dd83b11b591c7628580b103ea24343a3871d04e2244c0b48903099611a44909061118e228c4548123223d24363429119112a248c454917712391d1e3a388d790ee11ac481474788421d1c43b474986e60dd41bb8db90892370a3a3c11f099612741ba8377123a2434431890703ea02c406085a50e92244c867868511ae248c1a981670e8e0cea3a4c16907b630cc3a44f8f924211b443b4f819e922462285c9111eea24447c088892a7613f6490950106e64de436a837506ee116c0f4841f03c21b3c24d953b0a1613f44898907123a248c2f983db0b6a165c3148f8e9f0324449bc837306ee116c36a837503d2107c0f086cf093646041aa811b1f0207cc7adc913120e24740b483db29163d6c3a44f81aa7221da7bad53910ee3dd423989189eeb54ec4904f3d87b642ca797c083281122ae6b88f2f07ea3cf238ec71d115624427abd48502c208e43294f379232119c43b48abaaa222ac3c18f31893a2464231890311da081448e90170fe63f241b883731152218c2d380bf236633ea3c1c783111320f444a478392461e0c1ba83771e62130c86788ed066a2222798cf3106e20dcca808863123a240c45486e50b2e3df48e588ed1f3a1fa2798d119084254046d0891307b6241a792c3f51ec5368645c8597123922e61b9837506ee22e2486c37306ea0ddc23588951206446441e89130842248c48e9501120e165c1ed88b99f0211247ba48ab8e3a244445c95510f0722ac48683f50f0522e6476833d117136760b49496925f3d5c2248f4c921b0dc41b983771e4a112479048ab86e60ddc6ce84491b4121c6908945a900702c495b478386e60dd41bb8f3108923cda38ec37306ee41d4a9d953910e21c74a9d837306ee116c0f4837526f21b5420f890d03c21b3c24d892f0bfe046c8c082c30f061f1c88588aa8e3b4de42ff837306ee41d4a9d953908b621c408d918105861dfc1aa871d06e60ddc22d81e906ea4de436a841f03c21b3c24d85ff1226241c49184c90cb21b8c40185a5123946061b9837720ea231a38ec37306ee116c0f0837526f21b3c24d95392a7641d4463892110ee244c1aa8f490992246441e889510c607cc0b491810e395546aa8837106ea540497755518d460dc41ba92ee8d0719643748682aa9f184c8d341e783ce1b7a3b8c61305b509f615b827d0ee213b4113554d82e60c928f4cf3307663d0221bc4cb099210da8cbc025003202da53cd1e914f1353e8cb8d4f1eb20fec6d7540fa81e55347ac83f91b5d353e1f98d4eaa9b0fc41ff8dc49a9f10046e24d419a6235041f98d4eaa97315c1bd55498d9e1b1c3274ff986e20dd47478ea507ea0fcc7fc8d7a844f14dc11355478c9a551636786a691470d541ab88a2aa8702fcaa0c20301a545d6101917509b91a162598684aa7f) (ReplayFast.packedGroup 6 0x648a0475980321d6249cc0192029058e00c8162838b00640e2492780324002485c0191f89241600c8b4c91b300647e3402b803200aa287c0190a1d20fe2a991b48cff12942d285970dca1964014883f0cfd1ae63cc87950efe1e2435c48c1935a2cba45fd2771b0522f608f86f51781009e013801702290afe10d8217057e230a45dc119069d22c601b8d7c83cf07940f348af8dca44a2442c20106cd21f63748f248a0f169c283487383fe543a269c4d3299121b61028fde82931bbc0a442878a1a0a1a435c6f527dd219e2a2947890cb0814a7a477b812e1dea21dc1790875216e3069476814f0f1c05341f983f2416a0a4c2f7029106760fe819c850f185c143478589961e12302c0c927a9099e1758bf8839f4cec3cc40df90c223a448d820101be073a122d0091065037e47480df066222d206fc8e90436086406f9059114e216c46c88af0402169c133887505e60b94122453585ee11cc88045098b4e2472162c6f921f5073e85281cf114d0afe82b8872857b4284805826e857302fc8df42818b4e50aa134c1f9202d071e3ce835e81bf229c0e382e301be23ec49c886f0b4e1bcc10082b881bf071c47480df03ee08040fe885510a6373417d830110b6216442b82ab10d9037e47486e9038e0b8c10d821906ce037c32b86bb0cb60c9c46c826710b5037e47486e9038e0b8c1b38795114e0d5c28684ff01be0bec18085090bea0a0413482bf10ae0af44364269914e085c10c85a7126e22f42f18ed704d23b3a15fc7950dd2229c1ab8267126e22f415ec6030bc6329440042818f2a1ba445382811192073e2d3826681bf23a437481c705c60d9c3ca88a701be0a040e785a705c60ae61338366839f21f40e788c88503229c10d821710d621642d3880f1eaa3d74432885b270621b206fc8e90dd2071c171836701be1e7414082b910a61e743a088e90a12215c7b1885b1a4637344338855057712a48b742b986ce099c45380bf06ce1e741ab887d023a075c61584c7121624cc8d1842100e22412140c8a706ae1b0c2d3886b10fa02fc08e81d681bf1e643bf88e9038e0b8c453821b0432072c0b2832501be1afc2d388d910d621f419a81cf11920b141348e40839f086c10b880f1eba249c49b88bd08da4fd206fc1cf039a1e5480488e90dd2071c11d88a706ae09bc13688010a6a0ae415d860b0c0a142406f424591823d7446d40df843634047289171048a0c2c06f828085772194133892685731e5480481cd114e09b410d821902ca0c9415c885b066a0c2c72842b98436085c407879520120734453826f06ae1ba40e788010432059419282671192236415f83351ca1099e3cd88170f3a1ca4453821928163d2487a41c78a1a086c27f88b1057a071c453821b042e0864374850904ce215c45d88bd0402516c26585a70f3a1e5480482b902ca0aec19282db1e5e22ba15cc8a710ae02fc1ab821b042e0ae479e81d684cf143410d84ff1f01071e10d82170432203c7c7888504ce059419281c7117e233c46e88ad86623d820e3c21b042e203c7c7888504ce071c28684ff0dd214241b287951f020aee804821b0432059419288a706ae215c45688bd115e40742d3865b0616200441982bb1db1221615e850918c10af610d88bf1ba23eb2133cf8f0436085c40788a706ae086415e88bf127221bc46785a70de6080417288750f3a1e547ba826710020cc432b832711b90af67c7821b042e203c28684ff0a1222140fb90b70f3a1e548048f810571099e45383570436085c10c82e51db23b3476a82bd04ce075a15cc8a706ae086c42b88ad117a02fc2d381d704de0af415c8ed8910b3e3c28486e90436085c40788a71ba23eb442b88ad117a2214a2d85a71b9a1e547ba91c7115d142619f85089f1f143410d84ff116322c47c0c5fb1f593dd63ca90090f3a0d5c05f820110660b040eb4f63843609cc7284f6185ca546a284c5091b9a0cfc1a088849ebb086c10b82fd0ee116de37285b69eb71e743e391089eab086c10b8219064e0c9436793448b6f16dc8b64f498b1a22a279ec11b05b13cde09594729e5f17fc8e3492b9bfa0a5c73049198b7a019c2a68240861b0c3415e82bf10092426100891c91a708043798918913b080443a4509916222fc19a88ae80470864132832f0a12008c1f588d310d6242c479889d0182080405880d3218e1c8c35a86e90f8224e42068f2f07b624aa469c21904ca0cbc284802307d6234c797890910be21bc42a885d0b4a165c862490992122234450888b1e63165c619c201289d242605881f512121694060944d24ae23ea484c90f104e2392469c32f11a60d246198f31016207d479b890f121254544724c3390be21bc43390ab10a9234e469885f10ce215442e885b094e30cc86c90a491a73cc405881f51e6e242447288d3094e1bcca0c4f378b4a0304a2680d311de44443914f31911a225c44585a501820f6c100928721493cbe27f801709663f9c41c4f25866a516a3e1c3db0f85378e10d8219069241626e8c50d09fe17ea6e6c21b04320d1caa64dc3895a439235cc6b90585348e0bf8d22881f1bbc8d1438b87161f043eb840f0d7e4bea5e1c0970f5d2a3e5e38a8f09522f0a6e0c34b037d36ee01c8dba9b7f183c2a54dbba1620dea5c1cbb316da2eec5d887b516a12d965848b8116862e0c5c487b516c9))))) (q (q (q (ReplayFast.packedGroup 6 0xb06224813f01ba11e43ee87010f96326215fc70f23b509ee82d812f08b509d671790ce83a7169ca06401f803e22d2011c4ab21c9007e48d801f0de623a200fc8e901be229c15f827b065e30dc3cd88170046074c00f820f119d007e06f801f10c209ec1978c370f36205c13980df065e229c10d91cb001243220e9c0df069a2242011c40f10c1007e06f801f0692235200fc8a70b4e008c15f827b10c202fc00f80df065e0d5c10d821903a623ec46788dd04021bcc61b8dcd12621e743ca88a1099205a47ba81d71002047432b8883065a0c04a3f901e83a7229c13d80df065e074c4688c370f36205c107c6e50b2e472a0e9c2bf10c2348c6e6820f03a609d44778169111509d613a840f112d09d645385a701be0cbc80d420f9186103c44341d39b9a348c011827b10c2007c47488a70b4e037c1978c3703a61b047ba41d381be0cbc61b87990efe229c2d392c904421e543ce91790dca02fc10782c103a61324161889710a24324a318b332346164c13a42c184021b9445385a7017e0d5c0eb8801023a048c32c892510f2225c308830121a2469c4944023857e09ec011886101be0cbc4538357126e232c2d383910582236c691892d099223d46f186f3186e24ec3ca8f75260d0b061c882bf0046232c49b827b10c209cc45385a701be0cbc47a86f3186e4b243ca86b903a60b048e3893b069a227c207c6f301be0cbc45380b121910e464538023126e169c43080df065e23d41c888db02ce227c1a6885912750e466918dcd125a05a444f42bf80463d7448f427b8046086c10b82e304f61dc482b887f05e223d213dc27b11d2229c2d382e310c2037c197821704021bcc852879d0f361ca440b89190fd109ee47982e5119109de308864e8047008c17182f305d20bd415f4023914e218400f802301be217c11d823d04be09741c8891b0b4e1bac2ef827b04ee3e642de92f1081d09de2a8854f04ed09d6025827484f7336c6ab827b1aa9177e45385a7109a24241b583690aa6213c74b83c71d45103e37585df0c6615442a7827719b6355c13dc621114e02fc207885d084223c4201901884ef09ec025827684f7085c71d42778436083c10c8e631b063b2c7268275805e02242b9827b206209d413b8ff684f71d5c276870d04f61ff22f2c80920620ad488845df8c4a3b221c8c0df10be097412f823d0476008c2f285df0816083c10b821910d2343c7638ebb1c6e39246bf804b0ae60fec75484111d3e0dac1dc8537072121a620586291af63af47198e471a160fec298857300963a942088e9b06d60eec1c8485f81be217c12e8d6e90bf217c06f886904be39d2434c21b1c9e0a7c6f584ff08024204733485f803e39da15dc1690575007e27f850d003e17e242ec8f511c2154c47942b98de216f200fc50d09fe17ec00f80df065e0d344748dc31121007e00f893310d2037c19788a710ba21bc47880b10571217645385a701be0cbc49a859728c623c226ac0bf2031007e011842101be143427f801f25124f4a00fc6fb01be097c00f8217002e021442e82410c7a217c8cd93d709a9217e06f850d09fe4a2242ec0df04be143427f863f04ba4a2426ac50d09fe13542fd4853895240d226ac01709fe008c37d840709ca077c26a80df0d161b7c2098838867707d4258833a8047037c19788a71236169c0118853017e217c42e9463237e100c872485f840602fc37887c90f821cac3f6881101a6137420191ca90bb214c48d88e52132008c45386f110ba206c8e583f707f64ada401c4ad1005217645388e5040602fc39480d30de21fd426e83f92131214e42e885f0046229c48d85a701be0cbc87290a1040a50ac3ce87c707ee4422011c0231236214c44d888d11d1226e45380bf0b4e037c197890f11f61bcca3191bf28b60fec7ad488d914e169c06f832f10b3165ca3140238046037c42c834d111921be06f834d113521664538853017e246c01185a701be0cbc87d888b0de6518c8df945b10af1e743e3885587f64262429c0231236037c42a8853069a21ba429c85d0dca229c2d3885710a61e6c40b85972815214e06f832f0436085c1b0918d05c60b94429905710b1008e43088a7017e246c06f832f0046446605891bea223156491f80748047037c12e825f0306008c47849319a46378c498510f8bc60dda87dc34d01bd43a6482815aa1b314842fd456580c24b422afc5650abe143a7fec0b11ff9435e0bf867123521104194490985e62422865cf25037937060b98dc08d6b034c35a910f0e45431690b83ed0b0a1aaa859c207208a06ea2a3d2850a8d42c6a76915ea15b3a2414f8e50a1570324015508b816a02cc46c503582d240d43f3882ca033080c80c505b88b2456430a828e8e170774029900287231c2c1c850158cca1a9a014c4a50b4a00a2805c6e50b2e45b2800c6d50d9619327fcc4ab2a693f7e0fd80711f8f422c9544fc5869a070a7d4c04523a1157698282268ab71574273855a8e9b00c43a64eed8a8251b200cc0191dd93e3e00c93ea9f030064a844f638032532a7b0c01929c13d5600c94ac9e930064a794f3d8032530279dc019298d3cbe00c94fa9e4b00648924ed9803251f276bc01929013b5600c94889d9f006486b4ecd80324db2720c0191f51374600c92e0994b00648934c2b80323cea5fcc01925a92f0600c90e8969b) (ReplayFast.packedGroup 6 0x5062492c9252936143aa3bc0391ab14ee61ac81ee951f010447d44a1951e12849dc8a92a8db018409583aca8d714041d65409a8123902167c2cf026d5056a0a91a89f6b2414015806d02b936861b58da09b3f3ed46cf539386b20c7c9c94fb587f63ed280ac4bd202a1312a28cefd1b16100477a544f901e1cf48ac5441895a20ea5a9c53b0c3d28865a98a2113ee0bb450552498c2204da5a9d24905d60bdc5a9543fa5ee4d9c1df837ca853186c16e4d958c36433258acb151b295086022946683f3059c0fc511188e62caa562c61b05c1273688889cd05ea2b124e6c9cd13b5505671793108abf19bc335855ea81b275c5708ae4a81301040af53efa91a17e29f5c5210d16246a943c32d0cd64a1a9f4c097083d4f9e5438a5905d229a27c2c3f11f094f5e36a86cb0c9d4f56335866f1f013ba677487aca79b1b640f5845ea77b19ac19653998d9e4e629d2ced50c95273617489cca733162c30d539383de4e0e0768ff6a62319c498853798c1e08b28b9d48d22e548fe00d923ea6e74d44516536fa0c6381670286ae9bab37543158dd8a6db15941d553598042032a9a9d48d0bf213dc30f533b8d221994a248838a45b48b41474e1f8d22387a999c61b0dbd4ca6367831b05b94c4e73b8e4f053e37aa982d30528520f04a0a53078dee2422982cda91b660eec66f427b9c5e09ea260d0cf0981217e588885f14254bee4c4894705d625ea97cc57b0cd6143a886d10d0c32143a883d10717454bde6fb936f1d7d25964b4894105d62592745d2f71d160edc74952f7877a0ec474f52f1941e2e342338b90a3cf479c5d542ef96920bbc5d152e5935225bc4d3897b055625fa971c1ff12850afe28a862b057d4a1e337850e99b314049434b15962a33640a08ce6a5c3365c6c783f71b254b5616388389c3f1a6c36f4d95962a33726c8cd910c5236526b3d3cd1c3d357e6ae8d6707e6357a968c93b0751186e30d86170a1d221e296888693f7180c4fd52c58b0a1b7a954cfe30ca141268869048a50f141430f52858c7e191436f52779d763a3c1d98e9aa4bf342c75d83c11d1d48fe01081369e9723cc2fe4e0f96860ba45c342ef85de284a679ccf30286383a22bc06108ad346e68d8ef5077e3be27a0c09901953bee77d923f1e9618b47a0523f8c5618bc7a24f35840e06ea795cf351e560edc7904f3587620ef479a4d3fa6524bdc69b83b31a7d485e5da93b915153bfe76a864c9b5f37549cc8dae9df73bfc77d86291df148462a58926a3cf2d3c1778a189a530a8c5974cf399e605046944e0f827a383a704cd1b1c123be28e9c21d009223cc16985790a1d471e49784bca36b1bdc35351b38d9e1b1c3265197835e06940f74dbb827e479c6dd87ab00161c843a642898512143a8c4ced511c14606349948ca2db107c21351559d0a0f046805151854a3a228a0cf2503dd44f6074802aa25314a4a905127928e25bc07f895aa24b249c3524a4d920a2932888cb2f2726272a883c2e9169144161768b2ea1f73cec24b50db814600aa860c24d0b1542b61528ebea0e7236422d505ba94e11da81ac7e108ed406e04f809b0ea1401e18c831f04c93fde479828e895f112406e85c3192e2162250c4af09422a320bdc17b1f9f05dc0154fab8c9e1834147445788ae44f2799cd29076a3cca6f1c041029a054c48c8de3016e067c4724f99813e0fb27bac51f23d93d7623891009eb7077486d470786b604a40f7417d804205f4383849a9eaf0bfc309856b24d53bb606384289d470c0437d820b0c2604a47ab4e3ba15a37b26f1c01f123201045e080b689131be425984e4890f114c24384890dbe1594a1f4dcd841604ac0ae4dad8822418a02fc05f00b607ba6abc5151f9d355682b932b08811ffe28e90728fd71fac3ff89109a87008408a4d2391f632660cf81ee987302740f74b4d8602057a4f3c3eb07d2161424b494f8c22194a4a4c949129e050c09f8dea929f33fc0a08cf092934f9c68545f3a8a217ca2b2d2850ac924ee9428eec92734a148604937a50a4d4a2bcd2850af124d6942931292674a14a954931a50a5462496d28529ed24a694293bc924b4a14a47491fa50a4b1248dd28528d5246694293a4921f4a14a484145a50a0512484d2851f5523ee94292e48ea34a143a848f5a50a4b8a18bd285062d23ce942910491e34a148c440efa50a03ba477d285169923a6942910691cb4a148034759a50a1d62324d2850c912386942893888134a142044753a50a1d4a036d28500d91b7e94286de83df4a140f748dd83ee0ccca62905c91b7081c96b815c91ab350c69783ff19c5234676a864e919f396c15b8e3291974a140cf92f891934a142b283a891871beca5c400d876e145400648b588c62f72450c1b50225227e5078a31066a281a44dcb2b08ca2c9a44bc5630a1d224628185f8911b279c42c488b876e2182443c94b129211944a748838022454243fc03d01064a3243cc521220521be3ad8dca90d300f408b48618892216461c91d290bf0b9c5a4485d807a043a397cdad069d04061e180750e5e040242cc449190521465358b5709462d62427c13f108d213654e870f9532119455046c188d22f62312c46517e5177e3f98fc92a810b0602682c0899f0d6426786f90cce3bb22a8c4ab1075153e37484b101620672207c4ab26850e464e9847315b9)) (q (ReplayFast.packedGroup 6 0x1a029f4d4d309754f6e9628fec932304cc4c850a3880234ca787c09127d13c261da8f0e932303249ed495f92be26444ab40258956009268ecbb914360bdc5bf490d9e12243468e5049910a428c87a4f1f83d2522278ac09b03dd3c4e7898b1693d727ac6cbcd971e2a284a6cbc2f505e22e8a6c9d5bd1b260ffc2008f1e9b27365c1fe8d929e8f461c3e994489e5b40bc3e9809e9b373d1c6cd8f2d08063ca2700c29d054e38024f5cb2f16220bdc4f54f1585e628fa789ca1905ea2eaa781cf151e060ff47894f159e163c7c1f88f14948348948244a39947229042328a469e0f480c9bd4ecf816a02cc7674f039e0e0fdc78155bd9e163c1c2018d8cab77243c21e55b9ab6e02da68fc24d0a1d27f668f89fd1a393cce7998f26ab6f025c127858aab6b00441d555b3819601b2a73c6f321f14b662368a988e7b1cf496c541b96d20a3a2dfc12b221a16fc36a94e7283556c602288faab5f56047374d2d878634b2ad6c68b26a61b7aad5d46d07ad56a60228e40ab4f115c20f55a58a7a107aad1c013022d568610c9584ab3f077c0f58160a0670774819559d8a7a4db2acdd08102bd56662d382bc9137226c597559791ea143aacac61b05bd4b6699583a525b2151416f55938c220eaa7c1c3f31f05564668583bb1d35563e87f850eab1b1b7c49d861ea8df186c16d45878a7a47022c1c5830b0e102281ac04528dd301e3d3862920692fee603846d17f5562ea1b8a329b2336446cc5111a2222cbaac4d06307ad561e1cb8426ab0b190c31e95849a3f0efc1d88d1eab0b2384a4690d8ab07169c84855819d020a8c75f557f96d20a42abec28f1c5e483a875c92321d62c32abcd57917120d0c53d557b867e2fb2ab7c645291a55ba583c34f238a12fa53cc4011ac9295e53c8a57160e2e5aabcc33f067a2a4aab4d56907554716988825329a52dc68e28b71163d55de5bf8bbb06822a2aabac99f128e11b44d35573923a4bc2a18d431153955c65c68b9508da283a527c5a70b4a293aab7c673250955b6164831903dd150642d8541293555ae14e8d6caa471664a91552d866a2de271dd52d1c7540465f6901117bd55a6393893aaacf1a4c3439332a9ef0784a7b41b18362069c0f755659e76126aa5ec0df036652f2ab1c6510c2211f49359128aa231b64366864aa7331b549cc54a785223d3c48f531980562da60768b68a4ef01b408a4e8b9d1649da86ac6fb0df217da7dec6fb2a213c46309864a9c274c647264d8fa94e4bda431cfbd10c63c441f88d8e91f33c0447c4d6783b243526afcd5f1ace0fec2008e1292e325d44a0846712e1549e96283e6a5cf4b9c2829526aac34f242e893b981e203b49dc828caabf4b141f6555d8dee1932aadca1b163203fc5455559803212fa1f7d529090a00849fd83eeaaaf17ecaaacf4f29194b162c092c49de73bcc40f529fa53e286aaa9d3fb299d4e1e17b9386aaa31a2ca8c553b8be22382492c35b0c2615e23edc4f70fb516fe2df89249e233ef46c64f019e023c241d88f109dff166c77f4f01876e0ef47805539976e286c5688b510e6e2dfa90fc411243e4bb2a9ac6fb0c9554ce37b86a8aa570f348b6533386b64cca42dc85b1f1d548e2cd949aaa434e9c1f583e90cda4a12923ca6b14fe270454f873714a10a4e18f9247052551de01b9476aa3705cca6055198d9e1b1c325526da4da302aa8ac2c729a6302a097c45f08b204bca94526da9a649b2a4dc6f72935543e125802aaa132a7454c84671381540636786d10a95528628294a09d1b394c6f7829b1cf135de6bb8e8d1d220fe46b94e8d87e20fd46be4d779aee3a341ff8ea6a9f739ac6b783f51ccd53de0ed81ba9b770efc6dd40d783ba035a39bc1fd0e6d3cbe06f8f2e8aeb15142ba538383d64e0a3f5c0390fd5402e252900a907f1bac41f4ed79db23b5aa4bc5d9292d50ce1e8943290cf0184433443b8cd210eaa7ac48509f20fb401084fb088551a6040807b003e00aa2a3c21d0a8d21c60fa8870839305cc0e447378b4e548a0b5c21302d510fe0fe8736873b0e748ac40f381e610fa8c7c20728d1329610d8ca4a25b463c8968a9c851305dc14454f3840e413c52644458fa611128b7c16722dd53b614e8e5ca9c30b749c0890aa9974c441a7542981be2f0479a47bda852085c16c4405880a1ef426e53c1a7822a1a875cb97068629fa371c6e321d53b3e9c08ecea8fb0bd45ca53af85e60bc45174e0f9c1e0b949d749fd87723c02440c27302ce1ae2177c88105dd217e42f947d13d60b944fe547d85d60bc457a49f385ca27ca4fbd1cf05ca0bc44fb4f1387e63c4a144c0df05120caa95fd47d03dd2da607881ee8d831b045f54b0387f63c4a53aca7516062c4419b8b6896074afc19e8b0294eb2a0c95f8a74a99305dc192512d89622fb246ac3f911a9066e896819aa5974b2c74054c797da2ddc19a8b90a4eb49d46bd54c5aa662dfa144c24d05120ca26a3c8d908b9338e6a38ce307e633b26a3c40107ea351aa60c09d04a152e626b943b116b11bc45a40258dce009426e54ad8c2249aa886d10d0dbd529e98b83b126cd526e76a93a50d0e1b7aa4bc31b0519027e04f83e8a92b523489a54918da21aaa1b0c6ef06c1523e8d484412621151e0248546a91724ec9b6548983c2028c4855481865605dc7fb8326a8fb3cec7cc54798dde) (q (ReplayFast.packedGroup 6 0x422b12c80f2c4357d43574bfd89761f4c24e83d705c60bec2138397082228ccb018b7d17f9586e1ad823b04be037c2cd85990d1a1a6430d86df277e585611e83d69a87004c6a1533f8a7624ca2dbcb930b6e2e3a695c4c30fa6295c695933f15a1462eb0a961b23162f8aa96d52d17e15856a1385a70b4a2b4ab08ca9f14fe0804a13560d9312256c199897ea9cf2a2c5bf8bb715a2539c4c955f181462362aeec7db23da126a86dc4271aef0e6c20c841121b51c3eaee8d8280cb095c12f82610b1a0b8c11e870f0386019417e95192c5e461ca998d76ab9b54e40848b7d1a5535deb188109abe225ba032c26104be1c3c7d88fbf038608f4117823b01be163417181091aee082489c883d2336070481686c902e2573417d8bc125ca109403283a32be22df46958b82abe32c3455c8b2d2baf0804b0055cd9f7e0c0c17094a12bed35de21581098e1e097c130858d05c635dc1048421107a40b4a5081092bee58c26bbc23b04c2097c3878fbf038608bc06f8d77040e04340e08f250c0a109a6bbc23d04760f5c1308303084e50dc6bb512d965e3c8e4f28b0d0a6a2caa6bbc4112c691c3e11e823b04ae097c2c6870f1aee0bf41809519022654ccb1090eb1c7634acaf896149aef1c3c11e822f0476097c1308d7708561be427286a92c66082c21286cf0da2152c20883a1119a575a6bbd0eb1a5658a25efc58d283d1c3e11e825f04c2163438782fd060254640899533248e43ac5ef470f847a08ec1eb825704be0984171870f05f63c8c6bb904704165284afc4d77884e10446bb470f8e1e095c12f82610b1a0b8c181912d08425834afa86af283e293cae69571067a2f7ab06ce3b283f2cbc52f896f15721d1c596512d84ae097c13096111c7657d43578a332b9a270454e960d14fd1c3e11e823b07ae095c12f826105c603e40898af905f6053c791925922b617f4afa95f10a0614142ea85d908ba4efc19586df10960eb40b286e10842574ca078fc30e1e2a749d48b908e1f507c38780b110893c8e2c68f23208e5864ae88a572c4a57ca791cf232c2244b4af95611ac22580a791c3d72c6e574c21386c92bb657cc8a584111e4612b43875637abf658cab1aca33281d58ce06f859b124e1aa2b18d5f316fa35c41ff8e78ac5f456c2fe962d8bb2461a908c0df0b364842084cb31161a2c0419a8108ac575284212841928350c8e0f783232afd58a668b8e88ac4f586c2f18b9517de269c6198bd0ac4b1084b0d84b12c472a7c53f895b18662a52b10ca5f161a2ae4596892321c5587e48582e0ac3b297c2538b28a4231aa43689210ac2b55dcb0a4737953e2704528873714d5586e5cb8bf117a630cc4d44a4f953e270453f8a4f267a509a084cb0d165a04245905619864e0c9436381d909c9585e1458939051a2da420d8f4ea67f2edc5bf8a8b0b4e4cfab0ace832c272eec54584a9176551761d084249e472cacb048d7107f20ffc7914b7da8ba2e5c1988b7cac232cac2568a5ea863507ca18560f83c2207ab06c5351541582e10395f6ac132e44aff8331223a2ddab03c12b08ba57f636495fcac0b11945c6557baaf62e42b01cb0d10762caa996c6af1465175e3e985db064e0c942eb932cac03169ca134f899eda376c1fa8f88abff2e4419e8a9cabf757ec1eb55fd8d9e1b5488655fb8732109aafcc5fd051e04940ad55f5abea176aafbc1c3205a49faa1dc5fd2706056a360c6c1287557d63e98daaabe753b474155f18fa645a2af7cd13053a33f288fc357223d57b605880d0abd7296c4b58b1f163a45dc55a52578b4a495aaf4c89d2bcf02c43a255e59bf60a9c76455e3abc21a34af1828d1e9e24e2af1c32b2902078c7a7941aabc3528426187d30519577e3148d7ea5b34b6455055d5a94257542614e4b9c96089aaeec3f51d5953b6a768ec4abb73a04aeccebf053a396a9dcc6cf0daa1b648864f998afa3e6245ad3b9051d1b0645a86c0abaf35ec74783f51d4957563e98290a57f15f420a92beaba72ae452f8b2d1656200c4b755d196622ae452f8b2d22ee25baae7c93b0a1d2f7e7418ded031a35c2312cbdf0c4a2fb2ae6ce811af6064475c55cba69e3fdc71d55c9936e02c45544c038956127c5cf82f71805571e5598acf05ea273aae2c1af034a24da3afc75f1a6e100c66f4e0f9c1e42ca24dcf3d09354c162e48da0a0ab415470882f305ca2d7282ace11168a0ba45ca49578406255a76fcbc505e62e126f0c62d0c5e37826cec3e10c352d8637a8d9c95eb2d845978b1105da2bd2318c6ed20aa1bb43184e11965e2c341768aee9c07384415282991c05384670882971dbd23a64748d1f2609570e1f084bcab83082ca2b55bf924e1a9aadec56503de2324063802aa20f15940f7809900552d8688382e505e62d82ac9c90500c9563e30d90baa9131f9c85f4e0f816a02cc482903e95db383c5764c39813230e2576cb2f15da0bb4584530591d2563a934c0e9123d36be5178a0f05e62792675c2012315243618c82d883030eac9b6801b0301096e69f93050806100412d43a5874a0e9c2809268920f36bc4838ceb077a337a483c3bf078636ca481c90d1206241a784c9fd1a4334847848f04a39f00740658b689687183cac949f7a39e27dc50582e7168551267f68f02a02710540f742358b8608d2439c0710406404c43946818dd2) (ReplayFast.packedGroup 6 0xe7432384d3003e163451983c70a96143c6d285411d0110162cc80650d32423c2024747a30e4e22202c68d0d320194938849d0476166412b825f04c2149c2c682e3078e4a0ca8b82fb204a42f48178f35080a1b542cf91570e8d26367fe879c8e8f49c424e858d1fe200541458e3b0e8e3cfc44d8203131910161bc893912ae38ec1ec84050e8d4a0e00f82e3060657ec999859f093a28cc94181092c123a02941d10125062e4aaebd27100c91306260834ea11f007c293842b079e4e924abd5d708551016202883b17421bc45d34405880a20ec4ab4f3f8e8e423cb0d4f399b463ce41fc8f3eac0718a428a9272abf70f1c8ac4931803e0f1c4988426abaf0f1c8b651e981d641ca795cf2b23d23c9aae6c2cb06361b7aa06c35905154d1649681ba9eab4c349a293949dcb007c9018f549dc7345477183b51dc94b6637b93a50d3a1392578c60315e1300627281db28e519ae195866b051d2b8e96c89c0918338ec4604ae1894e3002531d40d15c2298c4ed4ae1a81a2b84571427584ea0a32ae5c28b0bb20caaac9c05d0195508e343869312354d1643294268c0b508c48286049b4b186c142934520713626ac9802a9acb1a746d28d65053636222efce5f1d0a0a7476444d98bbe136255dc6eb0b75298e232847313a925d649992108e8f2cbc55d8a6316721d1c4ba55898d3a411aa65d4cb09854d6657c88fb26b2045aac1c6fb274953060e0902d298154e627085790b395436314867ea9cf00cc01c8cf0a8530624a1484c4a87f02cc05a802aa87702cc05a9423840e2f0487453c18d2642aeaaa85f895ff2bfc584833314b542463be86af243135de55c8331159134ae5868b67066e29fa65ecb0d25ea2caa4c6d1012506263263dd60d14ea50bc10191012b062e4a4abcd6b12ad30b663d9030984b47bc56283029797078c0ee81ba93432f2c4d08b8f18662f8a5fec41907ad2b1e6a18115121603a41704aad90b60f5a191c3bf07723b820f3c2c905960c8c0f381ee94e32ab49e0470f8e1e3a5a525ce851d0218a47444a0988425622502ca0506620cfc50449319146107a455c3a122b122965d286e70de23022451c0c72155216e2bc93bf0dbd1fde1988a7082ef41648ce8177279115069d885408daf30ac21246478d96228a222c4451b55175e5b489308a834f1c53a91012122169c5598ac7066e292a269c6c90fed0e6e6e8815a80cb019411d825f04ae1634171839b0c8e134c2a08c2d20460bf418095cc8a831914323825f01be1a742128ecd2a46077c272842a89a701941cd86450c8e08ecaa983d70a4a097c06f85990d3a00642a081df09ca57ea1cdc0650a4a45ec8f0822f0bee17e434985cb073610ac27281db04160b84181439b80ca14942fc85cb0a0617dc34986870b3208f48f0823b04be037c13083d7277e4604ab384d303ce077c631809506060704a8b8af9109632f20c0d423114901962eb839b17fa08ec12f80df04ae16341718065047a0c04a8c934f0dae10aca9186fb29025732032cbfd060601942eb839b0476095c12f858d05c608f42158425041613846459339082e106436b81812c5650fc0a796351a551b5e6318c77077e0ef461241818416037c2cd85990d1a12e4259910d291624eca40902501ce06022ebc39b17fa16342eb83012a71175e2c6839b17fa08ec12f82610606175c8128f3529cd175e5fe830305c616341cd8d7700ca109411e885b09c608ec12b825f04c2053ca1d94a12bf2175c36b8d2b096a55345c146d7a8ca117420c86d71a55175e68b85d724c62dc4455543b8b1a12e4a735013a566404a6bbcab5163a25acaeb8b0898bf4ee422e485b873610aa311d63502b510ee21d828a873708f45fe823b04be037c12b82610b1a0b8c1eb8623073607940ef83592a2206ec181810d021635dc213883d02122df462f439b8c4608ec11e83d700ca2ff412b825f04c21634171839b09c2108427184b5107a2294a50950d10b654d41808ee70022007408481152b95216e1718303287655340848b7d2c4d0e6e311823b047a0f5c0328bfd04ae097c130858d05c657ec213839b083210441cb841710b612eca5081890fa60a34051942906065464055903b2c51216e11e8bfd00ca127412f80df04ae0b8c34c911d1266216c49c83032c6e580a311c23b047a0f5c032825704be0984171963d09c21084271862306b2097c2c6963f19171634084462380ca08f45fe823b04be037c12b82611916188c32583012c623b9a311c7db0b1a0c0ca36815b15f20eb4311941f21d6589eb1388aa9917166c2cc8c8b0a820c0ab1ec3d701be1634afd8427098a12f4208885b0fa658f2b1fd63b18bd58f6a0f94252c7750bc9e385a72c2141be837870eac3720ec58946238afa4acc311809b1fc9322e2cd85990d1a4efcb0d893b221a219c64583acac73053c0f7506f9222147483756379c76053c36b4bfd97fa08ec12f8257047a58dc11782fd05f65894466925eac6f58dc5fe825704be163411782fd05f658944668ebf1a2e20f4a73563797fa10aab1ac1ad034607bab0dc68d126624ec2d75611ac1a584419e833716cd2ff617e835b00ca08ec12b825f04c21634171961b29421f6c11e83d717fa08bc21084e305f658941d6801d00ba04c4b188011022a23c4b19d57f2c5158c600e858d05c6044caea96299c76)))) (q (q (ReplayFast.packedGroup 6 0x12747058b2f1c2216343f5851f004a39647374e0b9c163c1676d91511bd93b6e15182a11bfd382e73289ad9cee0a9c6f547eb873a09845e58e1123da4fc44ab839d04ae38442ce857b230e4fc48f68261038612745e587db0306163437e90db165e0094a9587ea804b2cbc4f593e114e2080c846953f0c561aec2d38025157d1fae1d7801f084e3ca420f8241072e48648e989ad1db6382c78e87eb1e09436e9f8801f1f5a36ac96395dd097538462028e10a11f081c707904f1f1641be03f807900553f8636493b89c230e7441e839d0b1a3f8483780831f763842837cfe12259384670881089fc30e7412b911d003e3f848c28427286e56bc519808328bd3f8612b911d1f5a36ac130859b0b32070ca7b86992b5e317ca7c8a329c07407c7014f29884e2a861e5841e8c3740f45508b951b862faa2bfc2a31d8a3a5c1ff8d82873b186c86d857f073a3f84554d5af2b16109a497c20326c9186e86d857f0c3624bc5508beb21362e52497c61b1fc215fc1ce8083211e436c80f8fa7125e15a42cd90eb1df524be1ce82571f5a163400f892f0b3240bcac782332c763bea30dcfe101063e9c86d857f073a3eb412b861b09f615a42cd927f15521f4c25e858f21d63a0a30dcfe101063e9c86d857f073a3eb4847901f003e186c4974aa9ab5e24ce316862f1d91186e041908f1f5a16649bb86af003e563c12b901f205e52747d380e92b5e098408b8aa9005a491c30d492fa9421bf49f888e924fd186e0418fa724e2423c1308257203e0d6c1d786750b3240bc7c7861b2b1e17041198dc7109624cc4979431207a41bc794524785e65812554d18b2b922aa45d1833d1ae1462e1798b90a2c74be419550db8afe574a7f0cfe10afe0e742c6811313ba507c4ba8e65272a57fc84d92469fc315fc1ce808302be3f84a5085fd073a3eb4ae94fe18afe0e74041815f203e163412b919d230a507a77cd2031f45380e00f90db07ad2496832822c8e1f380c9da457f880a3f8477c89250b1a15fc387825726e243ac8c5941e8e1f24942b491ed080a3be4130870e9fe30b6c16c86c927f91c3e2c683cf0e1d15fe2028fe11df224947f8857f04ae507411894c92666458ca3454c989861f4c52b95d1231725d48c58e64a83b24942028fe10afe3fc412b87db048208a4a648e3b0f5a2cbc9d28efb283a01bc52b54c99fe215fc20282410452249412b835b05a653242939538a9931f6c94193a48aff08fc492951f0afe3dd47f884051fc2007c130823329920b6478f83cf008d5326a8f857f0ad2532414195d4a993007ca5082911b5603c4aee84c29fe310147f08ef9124a27747f8823f04ae578471d9333165e51a477d94c914ad3fc620287db29de090490c822d07ae00447f854ef880a52843ed85692a3e15ec2bf942500de295c7325425851e0a241465371880a3eb412b8b2f2c324dc29d2c3d708420eb27f0cef902251c3ea7d93e1284a3f84151870ea71308cc99552118416108490853339f5a499c999537194ae3bea999ca571df62cba908d5ab02c13be694a820b124a101404190332b3e057c03694a1051e3eb4ae84bdf87a2566a492cbdf124a411c20286f91f5a095c105842101064a54acf95e295c73c7477c82a71c1524962c685990b36101412b921119163eb473786f9003e57d4732933315c64ee422e892527054cd61e78240a6673994737928315c755c419e8ae2a50758843d65211a7c23f84ac08fad23172774afa86af275e55c2847c563045609027f0cb2f14e21bac57090f91e7f571c17b89ca95c3296417b89ba94e32c4c17b89ec949f2da414549759d024dc46fb4925a66a116225cc4b115c110161ce84050412097c13080650b1a0b8c93881c3179652940dd84b903ca5284b194405880a248e85c8064918329c45974541948a27141a08a1489a707d40588fe0880b10141ce84d30416528403285270b3a095c12f858d05c642047f388c1007e409485e90ff2c65134e20294a100ca149c2ce93f1073a095c12f858d05c6150437d892509a60a3484096288a830194202839d04ae097c1718303045e149c2ce857b294253bc2c690811fce589400a96292baa124c21085412ae2248c49e918a8a8343ac7404405873a095c12f80650a4e163417190811fce005401f8541041642f48128707205e10122a0c0650a4e0e742cc801f0a8208f4ac1454180ca149c7f38015210216641ce825704be007c1718303045e08f41ad861b2c4a0f1c37c858d12ea4844210849d1e9e15048ce81651e7e55c449e8109149e0cf4490879d0e823ff489381969e7f3a04a0f8a4f067a4b0c6fb4541852258a21cec42b0a8201941ce94ef04ae097c29383c7283a109c9f894a1083e078c87f82fd051a097c130852721022f2c71d95d2918308eca8b464782e2028a2a0c25f04c21504aeb81c3073a095c37e80650a4e4fc42ce84d314ae53bca19842712ae07b485e857906063ce416594371181134e2bd835900de134ca404541873a0194a0e94a10dfa53bc2bd927104ae097c1308ff1098a062425d801503763cd405581df060640dc2bc82cd2c49134e1ad82cb0af10e7600f80650a4e166411e839d0dee4e921cec25f0476095c03282e32bae0e7417d9025205e149c2c68fe7002a10161459628873b097c13084052bae070c11e822f00ca0b8c18185270b32) (ReplayFast.packedGroup 6 0x4d960af820b2b514d7e1ff83fd1bad4d4e29e83cb08694cee0779528a66b12d48cd53338dbe0b2c49c4f7b80ee407a769ced327663dea69ec3bf1a7903de0f180f692472ab44914d3d876234f297cc7af0f76466a0cac1f50162065246ac8d51a65430e2d490c321d93d661fb8f58a5c712949fb8a9a9be73ab41538df2a5b313dc27d922ca58f343c09f8dfaa51f18449574ee79a9e337c09f8d5e9da714bc29b8ed29b3b4d3c3258f55003a3b9a2e9cd9d2731114e22985450ba6187a941cbc102b949c60d09638a48f2cb42cb8b30a46f39bc69d8aeca45f45fc9f44b1d963e165c58e52298d961b44353521f847a057a90ec66724231be435351d38ca249ac2fd5189a1b21a242045185aaee40e457f40f3a36e03cca32518192760eaa7cdc3bf077a343a57fcaff0fef3e6c19e87f6a2d7037c29595be99c7497489a4cdf99c6337a7c4c69b0df9372660588388f273e246e4879291971a744654b5f972e2d7c1768bf2a2c74f2c7655151842e018c015513d8a520e0a888c0df22c5411610e804928ae41140a2489189ee2242882c6650925436e2e880f09ee32da47b84f9ba2d629ea5b1c2e505e62d8a57bd10515ed3e161fe8f849ee3506c7a78f549edb0a9491e4ddf891a027a6edcd0307863a4a6d3c01b28d5367e6cf8da69b673db46d98ddf07fa376a7b6cf6d1ee20ffc7cd4f6d880610047b648bba35222ea862cd3921891df63be82408a33436c76385191d91436e28a85131d9534e669c8d0f07723a7a862cd391d7542560178c308c73154c31c508fab9657e269cd59107860edc682427f876e0f0c69c827f19c102760f78b69013934de0f0834f065a086412589049a5f21947e7498b90ca34bc0fd898a81ef07a407b88a29a5f21947e78a1293f718044fd4cdf9a6e34bc1fd8cde84f7456413d50239656279459388bd16193fdeaef8d829f9f080c9714f55a81a3fda7a3cbed094a2f8279cc9e7092938462bc95ce821f06840874dbf8122032a6b2c93d1379122e245813a924b48744924aad84be04224dcc07921d120362a3822c851300841448250897312e440649b3864a499c7e7497392e626cc25289b8936b2b8459749738956127c4da496d82161d624b3cb2b09562cc24b0c96112e6259c9af896c8e6f16648c441779e8e380c7d6835911e504261308aad00ca1014293823b04ae554c2cc81770bf2408c29385f90b9e45ec00f81c52aa61a1c83d8e1103860b8c2c683c708b21cdc1819589204a125ca1881091d72359463dcfc30162213239bd55305c6163400f835b05f6559c9e0859f0842104c7aa8c7b1e7105de556840500ca554c2cc8261047a08bc12b82fd060205dc2938fe7003e058c009955320f638440e182e30b1a0f1c6df859f0dba3b34a90842725b2076484a81092c223a0c6f692c30e6e129c4d04e118d3a554a556caad07a22ab4293826104ae431401291e1243641ec0e185990d2641ec0af85f91fce140c2e785d10022384411693349c234a0c3de81e103b60464272943114663ae2645d28f27a20464a854aada18a423c2928261003e486c2cc8aad046638442e8946f20aa173c90d91e110c606042099110955b007c84790c524362ab41208081010616648f0852504c2095c86d8c8b13ba218a86dd08f218a486c29290db003e423c862921b0b322ab412080830a4a559c4ee85f92223316c8c050db8dba104c9e04aad8d261a1c2cc8525043a08c402481c5155943162b58ef1245e007ca919553211f009477fc56b0ca1044694795b302211b6e0898af9219a1b6a5f3c49f09562f9a465c5990d323bfa0f2c1e511953d1e8c28e0a9dcb484c77244b9895a12e2796c2231e8d0a4e1118f2c813b0274149508d879a487a452c4d71149253e37d894e86a7086c89e430d86a60c32841c6c926a53e660fa90829ec31a5c9f5468f8d1e4cea691c0411a4517ce29085f2919707644654f49812e431279fc5251ec13c7e06f8f4884d304841344f158b42168c3fd4f138c2a4102708c51f112d380e70585fd1f59322e78f9594980707840f495f081e30a3c14680f1205d2aa6117880e94773e6478a950a926b0beca2b47eba4fe17f40948934873b44444f24025880a38443ed839d003e00943f58a3b24e2007c51d810d04ae0984041906924223dd46e84a3b840e423c82780b514991d6610e80490eb11fae130839d004a38443f5810d040e007c51d81c11e4a01e480f4a3b84c2095c085810d040e068c25d92712942007c0419003206e577428f8e028fd7007c130908e8aff228c21340258afe0094645457f9c2252843f58fad24fe0e7412b817304c248dc2fe80e915520824afb8d43022a28ec60140258fd638441ce857f04c2095c59794a10b1a27749f08a71004a1bac10485352452472c10e881d0f3e3c4c7df95f721193c4e53886eb0346350c6018b0d05ee516c4f8833513bd300eaa6828321fe51a4a8f82408a6b3cfc5974025965e00944f584ab1e2614d44f8457f873a3844a5087eb1f5a49fc0b992370bfa03a43ed801f04ae09848c387d321fe4be4a8f85270afe08240e08d43022a51a41208a3b85a258d421093a28aff27ac25d857f1d0612ac601849f14751fae1ce826129ee382c70894a10b1a1fac10494a51f160a44084908d965e27749f08a7105b21bac10e92291e7d1fae1ce82610386)) (q (ReplayFast.packedGroup 6 0xe762a18e6f0e1e150c084816d01920d3406f883d1062029405a80b3115a422ca568439093a12dc89b8a37073a4e547f68ef7066218dc36c9197261a109c1cb8bfd04f6019c8bf883b0e8a260a31bc83d0c6d10e606f911726d6351c45e8439226e512245ec02b073e10aa456c83d084e259436486d5069a1c3c41e8109222e28cc2f88831034a037c30788e90d9e172c98394251daa150c0b680a5019222b412a858a915b4bc42088f01253e277c99b806720461d1445689a3117a251a4b2c0c9107a49ac51947458e8a2272418c543021205b46c98543021205b41a6883126611c3e2a1810902da03241a6883d0d5a3fac5b9849d2aba269c519839d272a2594387933128a24aec41d96088e1f037c05a80b3036a351c717870e934f03241a6810916e65574356854302da20f478d81b515c644b2387c70f1c023b747064965a9be28ca326cfed04c9150e08480c9069a150c4ee86f72a8e150c1a689dd0bde17c432685010cc650948bf86f702121aac24e9403107a217c0b680df12ca269c2c08aa1014a06d404a86df0c224b2c97882f121ca0cc44f94aa18c9a20f41a6816d0212150c4ee85f10bde198c37b86ab1062269a4efc41107ad269e97780df04aa162c615842692cb217c69789ff202e1fb43f29009134e0f644b249a7934e2bf485f8b0e934f269c85f8ae905d6277a4d3caf305d627a24b2c96513fe109c615858b0486407455c464d8a862774064834d0be2037c0e2926a8a6b14d4ae382f305e2276a2a1c86501920d3406f86f70c2619342f885430d12249c11586131d9e3efc43d454381921bdc309864d0bde17c4084835b069a037c35586df1856269c2a1911d154253f4926801d2b8a0992550c2d104ca02d405994e0934f184c1ad8ecf10f607840ed81e9268a09024c7cf831f2925e684f901c90cb36bc43293af28f9219659782f7161920c695d826482db05b426ccaad217105b60b684d90a52527226cc16d069a13640e182650a523f9c00980df1796533495d8831107a109a418c529078e107c61593bb0ba245fa26cd07b02d906be2e887eb225d05b61a6883d24521ab40b68265257606bc840944b09f20f1c8b68045107a28048bf80e9126108d64a58a1313ae45e451e41af869a48a40b6826517961ab495d883d22da0d3435683c71ecd05b60b68feb069a527427c8fed21c20ebc3568387036a02cc05a80a516e648a406480df107a0f1c8c8936b255e28cc21e842712ae102c05c897516e64abc356849d0cea06bc1178e6f165e4f844f58ba109b106be75d8ebf1a163a6c7578e31046905b61a686ad035e06d405980b501be464487440c9869a04240b686ad019206bc0da80b3016a20bc5b980df107a3d9c1e583d521d24dac5198975107a44b2064c34d021205b4064882f81be1bdc2b085672b7d03261a6810902da1ab413292bb245220f40648bcb084e2a847b340c9869a037c0848265105e026441e816d0d5a4aec21380c903d248345b98f670c6e4f2c6a7482f869a04240b686ad1ece0d34084816d0d5a099495d9229107a3ca20b6c34d2a160424417816d1f7e3f1488b856b047a08cc16f871322fe44dca34482f869a04240b682652a1615ac29084b70bf244dc2e8917f058e47ec0b681091fc64bba0b6c23d02d918de7b7842682db0d34084816d222e08cc76786370a42542c2b5882f0a0a5364a4e8fed13ba3c0a417c34d0a42037ca8585630a1e542c2b591368c6f0d34a8580b3016a18da38bc10b25d518de04180df040e08f4720416d816602d41a680df036a06bc0b6890528a905b612a911d046608f425b849d014a542c2b585dd0a9a20f40b685ff0d7e3b3c41788650c6e1c5c5f78cfb134d18de41788650d7e180c31b8b5919f625ea31bd30d263e18da417c6bf105e180c4bc8b4919f62d2a417c98f174e33ec5d1416d907a05b238bcc05258226dc57280d31f3a141a0b6cfcf106220bc5bd8be5134e2b740b68bef0e2e2faa417c2f7105d3f3e516894713a64adc5154831959a4e545c98b911f9e169c9a0482f974218cc41788310fea1e7ca88939517262e449538988aa2321941b3550b99c61bdc084834d0a42037c2b089271ece1aaaa77c5ef1f0104261a6883d021210aa5b9c6c92a8922b65aa88ad16e5532634a8689291a565aa4ec0b51fcd52463778632a8d739ac1f98e74a8d3070c13294c104a2081c6a153278cce4c9aa2bc50109f244dc8925445869a445aa06c6a5281a506aa0fcaad084926464c88424a83b5114181541ba3661a92a06c6630cc23e029bbc5a526ed4fae0f495a69cb300f40ae4933926639629f4c35b2a220c0a890c17f262244840f741e783ce22d28b9c69d22e545a671791a922d14f2e5e08a32a783087402482172a7549264849248a773533453788c29e9b4c9466f83b9077e3d341fd8da8a76b08941c2918ea7670f6c39187c1213118e631c889ca73b56b42fb5399817e169c7ef538f8c2622526adc6e50b2e356a0a5c1fb00e211d437782f70296468a9c0c49b09850e2e0608e4307161c8a9bbc0c103f60bdc9e19303a84e1e7439487c72606034a9b8d38f1109428641e81129e2f4e0416d85d10a1d3c362b9824899874e742834c3b8a0e424c8504c35998630ec61a4d999b323c341fa8f169f3f4d7c7cf53618d9652423bed1d50ef94d7e9af93611ed1) (q (ReplayFast.packedGroup 6 0x60c17880ff0336248242cc1e112191f0e5fc90008f5329bc99847338692487236ccb970b2e2e4a315c4a70f850e064998eeb1cdd0d6e298838083bf01dc03e817a812b3ba48a840498092025489f81de83d718ac6ff41df86b6495436c81df00922b2c04a41df812a011401f835b03d6077c0ad93e88db30124a66809486b7025402491f086b311245174049955a0d6404a83c7079e0f44024821d048231dc1ad8c7f190e303c63485130db230f4911813f23ba211a36cc09520f64fa21acc6d9012a0f1c0f5845f18ee0f3c1e883af0092077c0ad908120f6144427d8c7f06b240ec2988559100e1c046078c6929e231c21acc629191907ce0f9933d1ac90ade03b807d0055025604a8c63056e097c2008c86856f0d6415b806518b50ade15b8c7f056e48ec6318095009200dc63b87058e0a0ef43d4880a86b302544548c63014a0d646058c34856f08f4631804906b6316c11f8c0f192e31dcacf8733077e1c6c51087011fa60f2c634822710b20adc9224c97847e303c11e8c5b18c60d6c2b58d57192e27da6abc23f047a567a69cc57d1c0d325e1df8c76945f325c8ec484391ea194a222c27b088920962e894be8f0b3f846a34101806204fc080476f80961e14314876e8ff703d4a94478587861d323b7cfb31aad1cc62088ffe8e5b229426e46ff83ee31b20b7c16f092254747dc413da662337c09e8d5e84df169c1374677a0a64aba313c52f076e15622bcc50f124e15e435545ed8ba24a222b8c215014e3a7a299d4f51fce004c00a92e687bb026c45183ea86db03a47eb811524fe06dc79688a30fd5085675483f71d823aa41f98e93042a464468742159d520fec6bf80431f563aa46fd83fb1afe08543a28e9e80d7483c035421587f635fc8fc906f1d9214441c48d391d6608542e28f291cbd08560338ebb258e3b2451782e3077201341c480310ae20db483586271e524d2c72f821501b61dbc421872d0e621c043fd86ff104a14dc29983dd0bda0e3c33b8784a0d73aec794934b1cbe17ac06d906a945f057c3288933145d34e601880dd0712019c75d92c71a72112493e871b248141be1fd8fa51afd3fde1d892989b7304ac48c8db89fd706d477c4d238daa3fda0f6c1ed1a453d2e92c8f4a934f037c4d341e583da0792399c0330e65378e0f68de285830ee4160475383da1d4a7bbc6f91fd5259636a89649a5f0f347bb43c9807e0f2238bc1250e2d326636a93ea8a870b8c2a143e3818e0f8a4c5c98b09ae34ba612c1a903da3262497c205125d0c3694e8c2486170c2c1864da58a425612286c50d1b492b1eb04957a804f009c56350638432441a474c0df11d1408e1ac9480a02f14a49f74ff78db2420a7fac5212b41392e725927a9fd719949f24fcf8df6194c7de93789f9b03040b483db032a1ce43e087e5081a1aec40c4fc5860219427dfc0451f99225e2b4889683e707cc0fa81f712853ebe7d7850f04560a3a0e9c20103a50ea622e845b0a8a0ea27d8c08310811bb67d886ed0dde2e127d8cbc50dea2e1a7c8d207090a1414279844325be03ba7bbc41125d93c6611f921e9a9308ec6e645278c5e050c4234461812e007c01d8ee50e4224148cb443b8a4e47d213ace2f04ea433c21d43bb9eee35241dd8f9081573c64055841f0d9e118270ec3fb1c393e2e28f93ad0ada4cfc3ed4721a7ba48540298055232d01be0379311036e130a0eec1e303ba06f236ed06305b50b6695c95a50ad904c609882d88d9b2ff421545e58f461eac3d28fd30e421792302d11726c223820f6c0a503da025227fce55016d13a607591e283db3ec411d8fbf078e4f3463b8f8b0092087436e81ed0082420427f84e912ae28cc213877b012e1812274c6cd03be139497c81b509d13efe0208aca9f173ec47c586cd0db208f43254fb19f620f44a254fb18092087483e82408007201c405875b0e3e092400180749f5706d47fa4f8ba0f651d21c0c38120613e0e115958e9edf1494a114f2984f6110276ec01f287506c6103801f00fe01e40a881b121953836103801f1e6a3e2c83790249c0308fc0af405f840e017c180815d18bf081c00f8347294a413c05a8904969305cc5a44c05934643944c44beb9082049c103801f2876529202fc301021a042c0b98359040e017c1908beb0ea202441a38fb097d72fac7dd834716f52fae103835902e6042c086824b0643007c4778e4080bf06dc02f832096f705ccb17832480bf0434085817306b2081c00f94851f761c1c02f88a31e8208e48159186864306dc086810b040e007c5bd88a311e2241493381b706b21c4c147962f27ae140c27d85d501420c825bdc01f036e0d647968b7b0e260a3cb1793d70a0613ec2ea832191c20c825f2c7131f552dee0b9801f065240ac2af8424864338bc389828f064217548d38184969355841964afd914610a2579c27120c114e62c195a1082e14e2087c0e7021d2ba662f81eb221923ce7fb8d7a83cf23cc0f34ae59e76110a571cef129352a8610d922501424c624f9ce0b165d269e0bd902e930707cc9c249658d920b2c7aa48e58aa602fc7f792530ecd22f67c091b2915b57f422c483183ba07a40ae444da4e6492c09d91db089a49021e4c059079202123a2c3c721c11cce1df87328e1f184caae41e59106014c00881e50352239231bcdab101d10e63b087910689) (ReplayFast.packedGroup 6 0x2b546f68ad7093a18441a786650dee51ec36f85dd1d9a4af45698ac315b64ad41c4915889b72b6406b89d30956136c528811301fe37b41a48db715bd136e06b89d312c62b647ae8ad1155a12ac07984db00462b7a26dc6f7264e127484e44ab92c6035c4e981fb01e60cbc255879d0fea2ae46bb833d067e294456f81090dee20f48bf8667236a3fec9938ad90ba2176c24e86f500d641fc99b84da8e3b2b6c2108ad318fe258a255c0d713a61c7456d40d781e60c0406b445b807650221d1cf812055035e56d896301e62b3410080d715b21bec9e9849d0746294402f883d266a494c56f8ad70b2e1e021d1c0f327a612741058acd0de6258c46e8adf09122b5c058816923be0cf455c40d792c62b342558ac301ae21b41728ab881af0cec5688acd01e6229c2318ad51e6e36c455c82e511a60e8c06b885508b6294242ac12b040e31a472c9002895703cc7518ad9159a03cc19d8ad10956294402f8d772a5e50442318ad489572ae422dc33d1b850cee0798301010615ac9ba902b159a0cec561929528be4c1c56c8a5121a22b7a19dcadb159a1bcc4b1820101e60c0477f85dd0e9203e455c82e506760d9c02f8799159235dca0243919f4a0f5a079cacd15b603cc56e8963155a21541c889d308b62b646ab8ad310e221b441d8465093a2b54255914b288a2b7a6abc96315b62b3456e924b18fd0e4656e8adb159a0bdc4b1813908b62b641c8886c88b7355c56d8acd12c603cc63f845a90ab2b6c56689631aae22743ce87c714a203cc55c833d10aa426c56c485592c6108442a8ad291bb209c4b1433b959a258c528833b11ba209c56f48dd81062ab41a488dd15b24a54a7c8733203e1c4c81c48dd92c622743ce87f5095a41fa19dcacd14a22b24a17833b15be23746e18ad891bb53e446e90468677258c44e879d0e820cea46ec0f9093a23726abcacd10e3492c56e445b88422b4a079cadd12c62b440798ad30182116c4e98d5715b5116e22d8add15a22b64237925488b703cc22d8adc8dc70cfc371445b95a22b34569896315b6234c2a98db505c6421456a8067106d03ce56e8ad1249e11d44e9846915aa11bc56c80f312c62b3456d85530dd6116c171889d0f36205c2dc823d0429116e0798acd02564f641058963114e20dc0ae807d00ee03e422d841903de31a40b281df1e762944a178ad7094e21c222dc12b08b6035c20f40f38256082c208841501e607ba92acacd24964402929cacd159250bc19a883d15bd493e56d8acd12c62b4456e863924970bcc55c50a987b242a2922ca2b29b62a7291dd23b13f20b944f2524194be0ccc580523b85e20bac577426793ca2cbc1338aee9a9b2cb46a68beea2df0cdc8b752258cc61a2c88a4579a22e152c2bc522384763e82907cd7b078635fa903d313163147ee7e0831302ce2a6a469cacd15b62b4c4698962a3eb08c43ba80849b7325bc5968b0d289a2c82024c0491b71210e02488428af301242bc4f9180923e4229cc0490a71478e02492768643012419041b1809206c2230c04908c12b8e0248ae28c0b01243024f6f80923dba390c0490e413e2e0248f8aa037012480d4c39809230e28eec0492739476602494c8a2e701248b948ad809222b2890c0492241473e0249332a30301248c041e78092079a8d9c0492ad9465e024933aa15701248555189809249c28b6c0492b613dc60248f70951f012454746238092188a8a8c0492311293e0248a4ea2830124ae64e118092384204ec0490139044602481108e6f012439b4a3b809228ea896c0492a7144360249634a20f0124b0350e780924d62867c049257d175e02485d6a1970124b0b485b8092216a809c0492025427e0249268a1170124add508380924f6a837c049232d418e0249062a0d70124ade50178092405a82cc0492ad116fe02485bea0030124ac64ff5809255ba6d2c0491b493fce024957e9fcb0124ace4fdf80923fd22c1c0490b053ee6024955e96d301245b44fb580924b127d9c0492a4d3eae02495549ec301248864f4f8092522a799c0491f69387e0248e1e9e5f01247b04f2980924db2790c04925a13bae0249284890f012424348c9809223222b2c0490ac924ee024893a9273012449c4937809224da496c049125924a60248928923f012448f491b8092246a48cc04912313ba6024948c828b01240a248fb809223ea754c0491fc91d46024875091eb012447a431780920c5a077c04901dd23be02488ee8c93012432448e180922382204c049081101b6024806c8dbf012436f41ef809207ba74fd037121f01247a7890e9d270124a538021239d35960fd90e69aaf16947ef40f181e24162693c0131fe5325e7668428991b00f47eb4c87a0c20bfc30986fb290e193c7de828521b121562d2946310aa513263fc2010b4a0304981889c98ef012491a80cb24ed31c614d829d1bfd31a602482072281318e024815f00fa3ed262dc11f0dea119c9bf4c3d802a0a0ca704c358092555a1d2c4110749303e9cf8ab2969f007ca794aeb840e3cba10cc2192a1d29b67eb960b225d29a67998a6907720ec46924a699e420efc6934a2f8c5237fa510c049292924ce80284130966108a236d1db249e11b49394921808a4a32486c295054237a20acc07702b122a6454890d15d60d0457d490d86860cf45a748a994d2295419f8a6c8337)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ec02e80f3018e1092079c42500ba01f42db865900ba081c311815d024a007c01581e101663cd4129820700ba16dc32c862302ba049400f802b107a05bc27080f300be12d426d9059016637441ec81e11e6a0cbc11f8e8b24de2ecc5bf9131177503ce2db820700ba1964311815d024a007c01580b30b6e1384103805d0cb2188c0ae81e109b612d441e801f1e6a03cc20890591e9e0c746e840f380ba16dc32c8623040e05740f08f3502de04a400f905501e6374412c933081e705bc02e85b70cb2188c25a84db040e03cc0ae812920aa138441e900527061a143ed94a118be187c1f246859e3608fc78092068cb3007c008801b024e443452645b780ba01dc02e8207084a16dc063801f0c46057446d8125007602cc0154623803e04340a68c68818f081c00f81e900a6031c94145b7847601721f1c01f00fa01dc634416fa27e0176103805d02de0f8ca2594e3204a4ed42bbc4f71e510f8e02e842502de10441f183170aee241ca078793077a0f0c46a457780ba05bc18b93d3084a104429e925b10710f8e02e842502de104418b883900ba4f4c0b78317107a1094208945f15da17dc2028862862f081c00f8edd016602d42b2819f21d105be02e816f231e21040938edc82df01748db8207084a139436586c7003e042c08688a3083e05bc96e82c7062e05840f68a3b2312099218bd44b021a4f4c103801f03c204a40a7890520aa3c3c0e0821984be364a0b7c10d003e042c451841f040e23fc0b783e3120a07ba02ec4b500ba04ac385887080bb12d410385b7062e01742bb81730cb21a140af8219047a188c1de8d3c8d0b081c2bb801f021a06dc4698fbb0f6a3902311c62307720edc69a46239a5a3d4a2bbc207003e188c085810d0d0a15dc311944b021a017418b84b5107a081c00f903302c23eec720812709c241644fe9055084a4f5c32887c3083d15de311944b034606d4086805d062e12d441e8207003e43542fb95131e521b8c81981611c8210942bb95530f863d322bbc83d2a2617dc86a81b7036a12d43298ef10c1a15dc13282c719311b8e41e83010bed188e02e8317040e12d42db90250c4619668708acb06fe53348f881d509ee3ca413f8f790772352a311cb4d108204a485e815f00ba0c5c103883d043217dc5278405264a5264923405d80ba12d424e883d17762ec44c98bb3040219643118bb928be2bb468b86e31631188e02e8993040220f45dd805f190e2db45a891c316310c5e311815f06020c5c02e883d17722eec5d8899327ea2c62311c317107a081c00f810b021a06d40db944b114e1c740a7862311460c0468b85f71ed637647a283f516e23cb47c3471d907a007c8198fbb12c6017c5b884251e4e368c38e84011e85258e68b85f712c5229e0d18317107a081c00f88a71e523f947dd84f70a02544cac18d1712c72bb478e4317907a081c18b81b50346512c4b18f290fb60e946a74963862e512c41e801f1a76234c819842512c61f6c38e925a92c70c5ca2581b7036a12d46a788dd858e09923dac24b16f50c5e10384b50b6e086481287b5243e34ea10cc841024e138425a883d17d6416202ec4b5040e017410c94e3204a16dc5bf83170f6b0dfc8f881d509ee3ca41dd4317907a12d402e821929c6057c171884102522dfc103831700be16b63da8b0c862f40940af8b95062e3ca47f286d917261f6c9c843179a760c5c46e421989c2081c41e84b500ba042c08681b52896234c26d82191f7640cc0db801f084a16b44b1871d24b648da4b1c207107a12d4085810d036a512c46984db04322dfc46ec6d9264916b641e85030b5a107c1638b7b07ca183c29d8d3b15da2d9210cc161024e007c27083a520b208646e848d38216043400f82070d0b053c3428622914f081c00f814f021604340d1910d114615941d343e587ca1b7a2dbc8ff217a24a202ec4b500ba16dc095887188be519478994e28b6f16dc180938a8f6b2e5c5c68b8f16ce1ed45a2405d896a20f4103887127161bec02f905900b2049c02e862290e316dc25a823b0e1704ac00f82071082188c085810d03460174451906b0752140c82045b78b6e2dfa2bbc01f0aee19ce20f842487cb3ee41f286728b6f12d426d938b00be20f437d82070e160574093905903d204940af9191190e0a2c5868e8b1b1e109400f95131b4a167c2a6849d0e3a16dc36c8e748b6f24345cb86d90b6d1c2e26d938b107a321c02f86fb096a007c103810b021a06d40db81a322b60c8400d90590e1607a40a684250e3a21c4778841f01420992438c01b20b2512c9c587c30f52367c66f8b7107722c341df82951dc11f0e80283e51f023ba4306864e8e3b554ca5087c30ca23dd420f470b8216043400f910d0d0b228c21244db896a007c103812b20063734085810d125a1c2c45183a92082140c30a937c81e720f42fb40d781ae274c0798acd05e22ae2255c79f28b503ce566896301ae274c0fd80f309560d7c3ce87970e52208c26d86fb0e3a2b4403880d10162294441e93350d0a2b7a38ec71d09b51a1656b900b15b5136e55c80d713a6258c56c8f5d15a207ec255835f0f3a1f1c3a087990ef203cc4538aad09b61a144388ad511a62b7c37b834d1dae520c35548d38956008a438c0d713a612ac23394108d0b2b2406b89d301e6258c4538a510226316c07f868522de) (ReplayFast.packedGroup 6 0x52d4a5143b38766062a28ac52507aa4fc423d418b83164a8a27fc07309c21b7a23dc5f32a3e029e2bd84088117029c61784ff011641f40218c8f23222b2c1e38c790a2a1c9c23d4515989a1454621472798d6155626584c7027e0ee42aa87208c4f02dc0a78155123113fe045919120fa13fc380944b075e0f1c31394bb184d189e04584ff0e02512c1e383af20fa1c843138cb48e431334265949e8c4f48246354511878e512a27fc80718f2022c0218fe70a22512c1e3907d191e320463586290c4d11ee61385151835023e23d8c7c811731940458c7d011e11ee1fe8c888117022c6324461876a3042045c47b191e11840458c2100661c9c624872109fe52cc3ff8cc70f461214380900f0d0a104465844ff875e0ed41e08cb109fe333a393c08f19a20fcc9218cba846f00cc01c8c0c82070ebc1df83b1184e306c208853d1bbe2322045cc8f08c211ec39387b5011630749218c0d0072040c6138237075e0ec460d84ff88224d4c6ef842309c6159211bcc8f0072040c61384cb098e1ffca5987a30f4e307c38087e1090a11dc807862d0822305c60d87c3046e304a045cc8f00664ba41df87930f4652cc380868509fe1f8c622808b188d1f8e9218cb88f6b323c0478c1100660efc3c983f3296652da393cc8f08c204e460884cb098e1c9c97444ff995a490c621446188f613fc1d784610e420ef43da823f19811ed604783f3047e335a390c08f19a20fcc65d44618e423b94230805d082a108a27fc08f0f6a334423d8c8f09fe312401c94b307e6331c7c88cba89ff00ec27f47b588f600ec3da84ff836a378c27f47b58f6a023c62787e307e631123f1cc8f08f6007c01d8097211a3e446218c4720e614547fb83d518991ed6647847b011e132c26380390ffe52cc08187a70fc211e409c872107aa335c66483f31f2233023c9c4cb098e4ba409f8727877e425a23dcc2f014f1c9c20087e318ca029c21687b508061c9a053c7e318de31943f1872708f6323c0538841099647c489f81d519921e4c60f48418f621f44a5884030f6920861dc94af19511f8e1fd87268f871334265932e8f27476c6574727811e322228ac4cb098e0edc314905b241111ee047847b0a2a32ac01b8727196e33441d7808f191e040c4888cd70f460f5438087928a2b0ebc0478c8f078e0f3c65b8cd70a2a334223dc3af191e1f0c1e383cf07a231e423d83fb08061f8a23dc4cd099620843d8884108f632d2420c4cb098e18a49048477295232ba410c4cb098e1f443f094b108ee18a466447e398fa14cc63747c38802319228ad2090a2a18a43dcc701100e189a3dacc6f18fa14cc63947938d0a30a2393c08f07961c9c2008cd68e4f323c01b808f020617ae2008cd08a3b1004665447b871e013461343df992208e460c41038996131c081418b98ae4822081c3bd180e2442047c3df191e2ab439390b904be095c26584c718ca3154630851d00ca31e462e82a30c5a040c61f808f08ee0ef41df8c81047e3042047c7dd0fbe1ee43e58821011e52c42f58c6f18e6170493141038996131c0c5814108f61f8c0814727955a098485c8c7d185e0ffc632471d8df609da385c3b324111c26211807309c23c82371d4a301ba1c22370c7d129451a1626684cb009a0ed41c7467b9f0a3d647b44659931e3d92243d02922ae082c37d848727a5191e556824d04c916de6f180b5169d16b64788ff289b7399c2008e74892b4bfc74b443d8516488414643dda54a10f219dcb7d161a2c0419a8b30863b24a4845841b08490a7624a84151e71049612e94ea8203094c12a951b037503ce008801b1371017602e8083053a21040938edd231e12d4a718101068e20f407981270842138443393cf28da1c9c36f40f380ba20f4080929501060a7442081271dba463c10384b5024a0d1c85e8a4f0306020c7d0815f065e08f4079429d80ba020c94a8101068e20f4103810d036e068427293d30dc21b1c210829d1fce0f1c27c84fb236e40ec24b83e7063a0b8c06b85ad25ca22143ce879b0f8e205c19d820f179e442c5f1433b97e231fc5e9431d834206cc086810b040e40cc19082530c8d0a7602e8101036e081c94a81a10366020c556801f053a0f5c2b28bc1243209048c4809b10710c5e44e938d25690a7611e8101036e017494a81b327a6017455690551b250966103801f209e43a2080c05d107a081c00f8101014a02d40598905063a042c0da8de3033e4be40f6832127a60c5c37086c705c646dc94a829d230e09647f384f907ba4fe419d43e58402516219dc33b25ca41242d6431d803e040405a80b3120a3ec402e429d84aa040602e82070202413c706410180ba2ab413281011d0e44e41638e7d07f635c2080c05d155a09940419139058e04049774259821a0174103801f1c822f0411e816f8aca0f5a080c20700ba2ab41328101034604347f384f702de042c89c84fb088648347f182c7021a042c121805d107a2ab41d78207252a09042fe82e3029e418c12c8eb51c723af475088611cc1096612c8d830cf655ac14e425980120fec12c9246853b2c5c59e8abf22f225da12cc29d1d5905be94a81448203043489c805d155a0994163820710723f9c27c94c081e704e4079837d25ee4d3498b804d186237fc73180db020104963a485f681e72c345988b2912de491c675405d80ba)) (q (ReplayFast.packedGroup 6 0x30846498239199d01960458c2f0ffe01bc0328163020602ac0a08c4929460ecc3e68ccf0e2a1a143e184011842324c66883d5042d05060558163020630bc3ff8037099a132426583b1028210c42178189801613acaa5838e82831ffc0b18103076230bc01b84cd09961f343e887150f4e1e2c1c640ab82c6040c0458065028202ac271818b00de1ffc6238cc70aaa0ecc1d88c1f19920f54290818882c7022c03281410156138c0c584e10ffe30bc2088ddf00e615947908aad0a3a02ac0328411028201cc27084e31bbe15947908aad0ffe30bc2f580ab00ca10440a0807309c2138c6ef85651e422ab403787ff185e058c05580650822050403984e109c6377c2b28f2112762ab41d78d2f0ffe30bca5584011851040e0458065028202ac271818b00de30bc3ff8037188632c40818caf0af632d20c5c48509e6465a081c7ff020630bc045852103122ab40c5418989922ecc055814100ca022c26584b3090a24043908bb0820701940a080ab09c61ffc617808b075e0ef40818709196a062425985150317100465b41898ffe01941d781410156138c1de81030e1232d4617808b200a100423d8cb682c710046274141985e1ffc037814107fe312a0a0c18900ca1ffc266814102c6333466983bd076632cc2088bac82c71ffc1ff8c2e82830194045845f003e058a032cc2f0a7e31e43ff8c2f07ea1ffc61783c10156062c25987ff011613345568065060e2eb2032c0ab031612cc556808b0a4a01bc62284e30ffe0de4265921b00ca44b46508c990c2205040ae8a26831702ac3ff8c2f0116132426583f508023314292869d17ae486c308912c815713242638be1185e02ac05884c7134502ae05584c712ba30bc3ff84c7015610042668a971132132c55381af00de00dc1b480a908560d2c1d78aad072e12146278ccb196e1b8c0c5804d19ae0f5461441af88560626556845e815702ac22f806f0156097c0e140ab815604be556842a815710ac26484c717c20d2c25b8bcd075e127461787ff0822100403787ff0116177436186bd0d6e131c6278cb703162fa44098bec80df1ffc617812f00de0fd42008cc501562ab421140ab80de04bc1b6808b185e1ffc1fa8401198a1a740c484c5090e06bc0db80df0a4a1b4c24d83a10155121e03794c2886b30e413243e18c22121a037c06f025e1ffc617808b07ea10041b68cc509665284629406f80de0174105812f0ffe30bc04591cd10c636c481486c909ca47841fa83c1880233121b6c7ff185e0fd41ff8cbe80df04bc037834b8ffe30bc1fa8401155a3312037c12f0ffe30bc04583f508020ffc6628cbf0d3a41dc65d8ca300de0c1e1de83bf1982145460e406f81161a74097928b1936149426594cf23624784896806f192a18441838b6e838b2be402e9234826b20f48238112825f04bc22f808b0afa0604292812f026a173c81d91cd114e123c24880df1fc23d847088413274e4fc400991570212322a09ac08b0afa04d40c0c5250d26167209ac08b025e06042098135035e15f429287e30d3e1a1c06f8f60830315f429281810b3904d62be808b0a4a533c00f86f90d0e071436f412f81161ed469c808b0696104c09784e11dd21084932813511a60db2097c4cb098e2f641a584110826022c93281350ffe30bc097847d0d921b3c414917301be1004209808b0992131c1b6852115d20f845f0434b826a022c93283c10696088c097847d0b9641b4414826487830f0404587ff185e108c1e584011a720db21e0cddf00e61ffc61784e309c215947908aad26a610041b6cc2f0ffe00dc6658c9f19a2335c071904b0f250d2e26684cb179106be26584c717b104d604584cb098e086c38985d125020f0409a926506da004c0d7834b0822108483a8bd88697377c1f5822309f217b487f41af8116499426684cb035e1abc5d741af8116499426484cb098e10542089075177a2efc24684e3096a1c1c089413581161c4c94083c10992132c1a58135235206bc4788bbc826b04d4045434b81161c4c940834b0026174421a903b0c3a235447f8bcd11ab022c38985d1250210d4a1b903a88bf1ffc617840107fe335221ac4c90996131c8d481af0822108422f43c18f6a022c3ff837911aa4a042e8871306960044009803d086a184c1e085fb0cce1bdc9838fb508260faa1e0c08b0a4a148466b83c1185110d61d785d122f644d44488525086a34fa1a5d2810ba23f5c536912f0696017c2fb445fa0ea2fd20d7c4cd0992132c3578bd4826b04d4009809b035e3f5a09ac5d10e2640ec30e8135120a104422f4905884623fe1f590d51f6923c6208907491ab0ebc2e88713043649941b6803d11a64ce435783a491a7436489a893322a1232602c9164914f173c91947b5985e10043ff453f98fa0fe463741638a4215f43da91ed0c86058c34388f4842f14fc10b925b0afa53bca8f4871a736194a23dc69d08f51c2620880590e11218e26484cb154a02c44d54821876e2082430c4b502ea08240de4841932602c454547ff98ca17243ff4721915a11f48f746e18e4215543d886e1198d1ffe3ff8c3f10820f1c635855518f12106045852923fe30423ffd4cd01150f7e3e1872107bd1726632907b011510de9048721184d038e2e480e3086d1f8e045852523d91ed62be8f6f2a3d1e4e1de87278a2e0dea2bdc3bd0a2e) (q (ReplayFast.packedGroup 6 0x18448c043a1a3ae19421ccd0791a190e56009801b203602121c7c6df1e7a3ee2082cd59020a37f2191cd1506463b8a099c3a526a61044008801d0266108c6ef84e320d50e36a358e6686db01043138f0686a702d4023430b9e4a24da183c21b0026006c0108c39134e493216ac0ff067a37b20c7cd251a66063c67a42839c2e38642018d5c825b17e430982fd025a474a10dc2830ba20d2414880ed003a0a346d586af05aa086c36a830b05be08ec183430b84620c1e0968dc6843709742e883490522008414686a12a6e1a5c34f868b04362424a2b83ed10710b562e886970d16086c16a85f1060e1b5c48442d5860e174498586a1061645ec22081190a5214841a981af05a60b5416586970d160d341a49281052200748c0836d02ba082c3608e8b242e3ae21b6d25104810d4e34f828304ba0c2c2e8930b0d42110408c8349052200841a5c84910710c2e35783491b550c1e1a491ea850717441a48291002a3f8a0d1c9c7137a0bcc4dd412d8ad644d2065c34d060e0e7418381a30a520a0c0c085d1052200846d584d1051a13e441e80cb07da1abc519808a8197068c2908529050608ec2e8828d052204b401084f9107a032c83791148197007401086cd01950c1e2e88283051a0a440969281040e0bec0ae4283a23a05cc185828305f61c4c183428386960c2c0c081a306060a0c29484f90ba240dc1a9410382060dea1a9c4d1107a28cc88e825504960fb46a7434b86a60d2a1b4d437146d0d4e0c081a306160c0c14185d108864d5c41e823b223a14a4290842b24160f5a1a5c30b03021abc181430b82e644740d18521073a174410d8207060e03a43f5810d01320d4c477805b04810c1e12a8f34849f3f2c95341a3a2f60606084834d0301062e7f1801518a106060c083070346062c1ce8bcb07c642ca0d1c3070302037c2f8839d04ca081c085810d06163b5488b824f03460c82185c181019217bc2f891d2860f06042f785f1060e06d488b80c923a50c1e0c0830701be383c1ce4307830216dc1ce4181845e037c41e81810d123bac7668426830317bc2f8883d0302109a131c46708e62e62000c001223d08e6000830a846f0004402422580021d2a0ebc00103ad085e000871083db000436241e5800220020d7c6970d161b7a0c5d4f70d424b5a0c4cfed1f7218fc89b41818dee03241a6801f107a4d842bc842b073218120b1c35329c1050637b940c8207012c29885e481c701548b240d9a1fa43ea055c3a9074d023e0a7815503d9022e33d865880cb2dc4aa6957680570bf47aa400b8a423ba4287400198f21ffc005803900020efc26584c7027e11e43f087a706f6146c032826119110006608823f00ca000404781391902002c3ff80390996131c1de90970f2500060008c6a80170004032808b001600ac6208c430a520f1c112402b8b92002e032800b187e010405580d901c60194020801f01d6071401540e380ca022c2e7903b0002024404b809312323aa422a93f319660fc465640d9841608249e840ab80ca03ac06c80ab03523e8a06cc065003e03ac02088a3179902ae03280ab03c207b2055c0650116173c81d801f008207bc7548e5511b1002e0058c3e811f0f348fb406f8a4214f4930400b8016000403284cb098e32046358c73079614f411f8c1100660efc037847908ee04e4310925b1142023a037c4c909961f743f087cb0f4e10bc275837a801701940058de3000231ac1e688c8801730441de85170996131c019837b0f461e9c3e587e108f204e403284c9099631cc21880d9252500061c48001001601bc3ff80ab267210dc38087a301c6307c41a8cc881c7038c05587ff046e01bc0058389267210dc38087a30e4e02ac0378ccf189a155461340e380de002c1c480ab0116173c1eb80652076040ca5e80e31caa0192071c0eb0082038c4c8802a820703ac04591cd0b9e40ec1c480651e6e455c00f86c90d9e186432a8fa309d217dc0cf8f3f0d5502ae0008c730156019401d8c3f1bc64742055c7ff00de0ecc64040a7814e1a7c05580df17f1029ea8187db014d02ae7b78687081101be045806f0b9e019408180ab04c6037c5fc80a70a0214ec3ed81810d0e1b7a053cbf90a42496c053850e815702ac644410381562ab4644406f8156000403740ab847e1ffc1f983fd0a36000408180330156552c342410380ca307c6118f911839038e07587590f5d02ae0058461194e0ee460c406f80ca0984665400b811614a47d2806480030194045842d00160004294907b044a31248ff83af0dc23082000c00118c9002e00080650996131c00587cd0e2a1f7c3e180ab01c63104648855500de306423c92090076015c09c8ca907aa0212071c00b0f9a1c54032808b0a5241f411291ff075e10da055c7cd0e2a0004045907b0f863244037920907be32a2037c3b9076e306411c8ca88017000404584cd0992132ca518431085e002c06c84ef072a1ec43f0806f075e0edc055913d104102ae0328c4120fa3132037c4cb098e11e409c80652526019404591f91881000626684c9099601bc1d88001086210bc00281888003133426587cd0fa21c543d3838d071e139c000406f81561e8c380806e8157132426580ab2946038c218842f000a13ac1bd83af076a01946248c21193a01043a98de303ca0d4a055c7cd0e2a01be34287c30e16) (ReplayFast.packedGroup 6 0xd66094906883f3097c1978137018e0b8c01e8349069a044c0949069008a010407c81f90c36462c59541f98c362e841ac838f1b8607e45b3438fa1ca29fa1acc49d095a36cc53f862f282104de82a80c785c600f40228041002a00441ac813704821b4c063902b0ca208b421584272aa650dc4ef8c510dc504de1ac82e3046615ac21586fb026e184c3b888790c9d04de2b5842b0df610942b3856106b20b8c01e804500220e3c09b864f074a0f8a09bc6fb002e005400980110c7a36949fd90d9005a4efc20d85cf0e4210cc0898137221a466a219c03d002e11221c7c56b08561bec21285670ac200f40228041002e004c008838f086618f4053802d25dd1126086901f27024f4a219c2e30c9e0e94224438f802a0b8c2b5842b0df62f942b5842b0ace15841ac82e3071e043491d438f807a011400b80110226407c41b93d30efa130c79e91c50e5e295c53495ea86b30b8c01e8045002e00441c7850109f2166433183590a9a15ac06484250856044c2d588371d461024470877d16e60cbc1f184490a2210cc596451183ee08044a9444985ca47045a844339986035a1f1d1c116fd0e3e37b838f24d653bc327438f8d9e3b542b3835984821b4c77893070459031e7e78240810b271c1788a86806f0a646b6402d88260e3a002c02d010a00dc7f184331b0610cc01a808507c600dc22480c71af2170c7ea8005241e35ec1ac85111ae9031e2248fd5086600d4205808507c6031c01b802d0c4203ac9a7920f28960f1c55689311aea3604299813b1afa1c0433c87ce8893021466d8433806a102c04283e3006e00140178d131a1e1b741d783c7155a342c6828d111fba1ec43e883fb1a0e10cc68485330e1110ce2e1844908651c2668884031a191b760428035289600da1f1d20d006d0f560a7815503dd031e0428037006a1084a254037806e340c0178d72810b08eca3f80c70842021401a802d227a071436e841525dd031e11d83e3018e49441ea902b1dfe0f4401a80e501d60074010801f010a00b408986e103021b8c20a83ed221a43ea371c1851071031e11d803507c603ac073801d003e00b43a880c708361054a3f92010e1240acab291c728621b8a384c01f0d991b8e4588e90810b08ec01a802d003e0f8c00e80eb01d203940428aad24a2054c867801f005a10ac9e986e32aa6130caa495648dc71a74a3f4085803a1c5c556808487c700d401683e281c7053407143e3803e228c08a8117029a0f8a370c11303024fea36ec0850ea2188c07381168da713dc281860f23a51b362b08da4806b51dc01a8fa107a61b349119477006a0e847d046cda8ee00d41e88fa0806b35cc01a8dee8d8b1b7c8158fdf0c9d0256995809526d51b0e48784428d7b4d5407746b787ce369c1f443398cb609cc19c83128d6b0f0c6a746a382ce457234fc2230b12404a346cefb0ca227ca342cded1cca0a5c728445b8026116a33dc15f01be231c01d8a4c8cb3174410d85fa8cab0f0c3b746198ca234a230acc2d1069181603c807f02f5166e01284570d46037c34c869d0b32166c46889dc804b1814351869d0c2a009422b85430b1a34749f0861900ce494442e8e0b165e29c457085530c4f16e47ce95ec8c33181422b86a30d3a18540128d1d27c23e2c2a181130a6a090470580bf043a2cbc3b38a708c2b1a64346869d27ae2422302c59b0c0a04a435180df0b32563c118906908551816351869d004a17b62b5870e8b97044caad8dea88af2ab422b85cb0d46037c465869d1ece09845dc88411b2117ae08992c31bd5172e55685ca8bcb24bc6b58a828b971a6434688f50a3e172c2b644578d321a341d785e508ae147c48d44578bca0ebc737845721723c0222bc42b0d1a1a8c34e869912763c7c27185eb0c2a481422b45eb8d321a3442d445788ae18540b088cc8bcb1a8c06f88cb0d321a3428f88f50b971a8c06f869d27ae1cda2e4d56307ad16de09092a68b3b1b2436786d5230e247a053c0a724ba17bca5041ab8356348227fc42109fd06ae1d791d513f906866128265034206ac0f7457b97de2e4c2bcc2f316590a4e21089a505262f3c1ec8b930af2017454f80b10402030435a90c68af328b45c9857905c627fc17b938f17dd0a4e1498b928af310842bc8293865e0a4c54f883d1e5a54b22bcc421179e0f642bc879d0f8e442406b4579934a08041af4293865e0d041998bf105262de20ddd00d041253ac80781ba8aab00e497e453f9b26403c781451d93ba0c0c6f54515a6a2044c6f644ef8dde1ba460444eb8402330a028c051077222343a644e9888e448a273c0e9230502ae20c80aa89a337e47b68ec4899b0a2cb16828e89971b7c18d891e89930a9c6fe44c784224532248c083203d123e0138302891b27b42cb89f0890f188c57544859cea39ac1fd8d6e88f7007c27b85011f0511e63dc94f088ef18f47da800a806f00dc0198cda88e733fc96d8cf088c311bc8cc445f8f5a0eb42a286dc8283007c0a044558212445a220c6890d2a1b7a21bc6f7030209da1c5c11f03f601c41c54431a7aa40aa217c301084a020c44a87490ad63bfc834907b10ce0f5a1efc1d911710f06220932b1c5d0ed6556826486b314bc1ac43b39e9a353a0f6c79f03d90ec623e85cf268d0e461eb852907210ea6021907d2551016e02d8dbe874f3e6c6ed43a58d9e)))) (q (q (ReplayFast.packedGroup 6 0x3f5c047912e850b141414282508cd3055410643a38cd219b41d140ef83de03bc57246e399e638222e1d3f70b851b4e195950122211b0e29e925a8a7714ec92d46bd93464a844ad468381d2460c04781168c33177431686188c4b1944597461b8dee060482f44a5847a4e22247c4a50d050c9635384570d5103de02380f6852f4c4c30d829686171af436142df9ab20a946c1408b9f3e420c045429d811e081c0df424ba16e1f9c85741c1811e383a079c0f31db906ce00f830a8353023c3a4419f80ba2e4205cc75f0381010611781a9011e010424780b923c6106421340b98496123c215856b084e06a4047804123c602e411d8bfc81730b8c04781b5036610ac2b582df01be01049498171033e06a48f180b323a20a7405c912f014a41ec19292f1266e1bcc1f289732be625c2192d5db12ce3ae2125c48f016606cc0da819f011e0104181808f225e0b8c1928027049617dcaed86cf06520cec65e448f836a06a40478041234a1394364848e8c470f942bfc0bf01ad11565b58622864b474499642df88aa0604957424b81be1154117961e839f109ca1b842a838333a48518d5082e300848f440f3803e03ca086cc71053e37b2085c08f040e056c12c80b529ed03268b090ba811f023c086810b0192053c02e910d003e15fa047c0c91246073c064810b021a0174103801f02e215fc0474171a05a07041328175058e05c412884f9210220e20e7c0c902160434371801f1146092a078c0f105bd032610380c9039e1b4c02f8fc52502418419083250481188e589833516090c860a28f7b0459092e02e8426839f0c8410e832500ba081c311824b28be05848018e6f0236226c7e18773040618945ee8b8d16aa0dcc30181ce8c4b11945ca862516b91dce5c88b5917b20804312d3012391092e1258b97049601745f68325049601741038773200618923b9d1010c4741541928fba80131d6c7e98f0d206208e4004432186420c9602e8083003e01dc5e08eed0c45092e085810d00ba007c125808300ee2bf4311432181920902125cfbb0f720324120816d24320f5a064c0c90f72081c041823d200640cc80f810b021a0c84a2f805d0ad6153455680b305ae1dcc8ad88b5068e092c1924773913617dc7d681b70ee50b5e737917d15ea0b5c64293208ee741543b98d928f7f45f457a82d72642169c67d47b980ba10aa3dac3bd1cdd1b8679785f28d471b8489b4337866e1a8a2bdc96d0af51ec633790c085770d0c15d45ed85fa17b21c5c46b0715056609381588f5f183c42147a79db626b2286c5050a1913be37984ee8f270424065478b804230f23b7c5291c2911ee17d847a8eb33eac2874325a30e05cc2ec83248e9b3c446ce427f808609fa088c88302211b6e36a86da8a73148429c474ba4921b7a39bc32f2309175e9c985d68e4f129c7e647178a424762388c6f728351c2e8a891348e0b037c4d9450d89f614321d3c3a724bd1b8e0aa91888dbb3d5416984ca8c370a641528de8852f37fc7318297262512c6258898c8c2f097c70540379ade00dc6c14605841e22bc40880a5201243c413245d391d2181480f452f8a5e45222e1d2e3154509e686380d1039a02f405d8007062a467c1238279228915ee05a81a923c50e961d2864a884710442118ddf00e6138c27085651e41145e9c38a4705e627c2224c2a51bf910ce28b870487c72e1c19e8a9087834f04aae438f96a22dfc1728b1884b702fc64292a70a9a096c3f6435d817e0804379945b19861e542a6825ba012222412040c78b4e1c8c39490091036031c13741f9945a0bc459641f1a63a4e1c4f682f31485031e10e82410a9a16f200bc0c7002e043443241a1840207ec50a41378b4e02fc45780d30e52206c28385bd0dd62eaa00bc017034208cc1718113026e42ec078d0570c2e49fa00bc1a10466031c01e80170692044c82a82e310b20b8c6aa8129065e1534171816103e2082c26288bb2862035c2bd85a71986437c5c84017834208cc06382e3008a010400b811303f203c412b824d1b3e0b1c1119515082a05fc1e091a920aa42ecac787070d921484105901481e309941da825b0fb6497423d80f083f3068411980c705c601040fc90bb08f61b2436786d50c2e288478f90ea84b709941da925a83f315348be82d703f2090c13283b524b61f6c92e80f083f307e412d81f527cd0b5e16b93df26462cba16bcac115660ba4567425b817e07e49f380b121ba2d2c58982e9174d07e61ae87bf16c62bda0d0c1a104b6043416b81f9097a0e3a0fcc2e3018e04dc0d0825b05ae07e401e824107c62ab42138449238a10cc169914b21ad11260208013222a141489b927f16e64332219c041076a2ab40228017002a004412691c505a63ebc8a5852b29a21a542098e4487c70b5c21541f9825200f4120822b008a010400a8013002250a42fb86fd071e459c2158aad076a07e441c852b287a290486b438f808a01042158aad25aa0ed216bc137071e096e063886483f32ab46e483b4834307e4171803d048204dc11580c704b61bf412f80450bee14ac12982e30082005c00981a1021a131441c8db3084e00b416985d309723b14a9e923c8343044c83b8839084e105401682d70341096e12f813705c600f412080c7008a01041c7811320ee0d1c41c825b08224dba12dc25b07ae34721c7c2e3007a) (ReplayFast.packedGroup 6 0x28b40ba8a9f134a153c596429d82ea10320b8c175153e007c0b883011b621844216808d17e206544298be917c622541f0419597e205d46db8a9e811b0c04a56856b011905c64d28175153e07d45f786ef05261e743fa8171041606545f4417197de0a4c3ce817117de1bbc3fa8be9134a05d454f81f5032b12b426e4171853a03e45f782930f3a1d040ba8a9f134a05c45f89047091212740ca8be282e32cb40ba8a9f053a03e45f782930f321de44d281f5055a1d0c57c827117c605c45db808308424a548018b5b05562de40bf8671065a3d041ea417181f205d454f89a503ea1d0c5f1801f075e05c480182fb16b60aac8e28b7882e304ac03e87cf015605c214ecbef05261e743fa86ef053a2fa46a480ea86e705d454f89a5089e122424e8345a9262f8a14ec12b134a056c0418461176d0a4e0ba86ff153d05d61498a2d00ba2fa44d28b9304020a745f886e902ea127426e87f90f3e0d14a2d8885065e0f121a2c9a51726080414e8bf10dd20a4c516805d17d205d424e84dd0fe63f240478207126a15fc8a74293965a2e4c1498bb7134a01c414e850b17e10a761498bb7107a047c5f48bef08de2e4c5f7857922010a4e1498a2d040e023c02e8be9053a2fc45c9834528220cbc1e08b79223a0954838429d97260a4c516808f053a1d245f7429d934a0a4c516805d17d2080c0ba849d0dce13743fc879f06e62cb2149c29d17d220f421c8d4d17262fc4596918d0f2e208c19f848f17c612d499a86c7052642d221ccb93053a2fa441e8bf1165a46343ce87c70df64cd42108be3179e442c06b429d97262cb417891010aa20d145f841759726269402e8be90406023c10386f502ea2f8c24f84dd0ff21e7c14e8bf1134a1bd4a2d833f16590a764d28dc116f20f04a2d417580ba2fa4047820702ea06fc21c829d17e110e6197802287830cc4596429d853a05d40bf8a9f16f212042698be9089e2e4a14ec29d208e2fa214ec439153e0f0414e4439934a080c05884ad172610e426e87f309db3f2487a80d689a726940b3848113de1bd45c9448186662e4a238c86b17d1113e4d2805d153e02c44d284392192035a225c57917dd10e637a86ef17d24f4c5f743c1865e0f04a088b92881b044c9b98dea868b135c1e08a2d0a864c3499b8345030215ac94743c1803e023c1e0823b00ee020c4188855023e52e21e0c08f169a538c5f7846517b50dd62cd86a884e7059c17881f7067a047413986b906c61ac43598375066d07e60fc82e30252521406b8231046602fc7518be907822fc420290f3153d1016047903e87833a8ca42822b0c26007c1e0870f1eae325a1e2c2e30cf627fa0c7c18f131107fe0ff84712681063e5c9854d047e0f1426b8439031e283c0cf8a7f0c4e103436c418f878a10140c78b7e878b2e4c2a6842b172215ac22593950789112e11e94f9011e29fc40180d68873019c5c984d7080a2dfc0388a0f033e29fc2068b9722ee035a206c23d081910dea3080d6881b135c0cf8a7f03ea02c410581610912046c5c781690002035a202cb930a9a10845c585a50182101441e8a7f016207d406987230f82103427e83d9171e359c244440581822e4c2d28b970db21b942da8fd909a62e3c40d8a7f266a1f1c36393fe878b321406b418f875e10ac038818f0afe35920c7ca6f172604e411f854d0e4a1c8c39487b70fca206c2dc86d9107a29fc0c7849d09662e3c0b48405103212041f98d31078a11ac23a8389171a2e54216847c880b1ac435d85bc831f20f453f86f90b1a139405c81d904aa0974783919d058a063c5b38b8f07e60ff485f434597d23d745db419582d206520d7c1af069d0c268a08f4a81eb03d448f426f811e3f5a124cfa9011e3efa11cc17b0655089653d8a930f022a320c3d06707d5047e0c3811f030210120c3c181003e3d9c0c3834d2a65061e33186611179047e7b3811e828f1bdc4179546823f06047f440e18226449c6f5408d8dee0c0479b8db1086e09dca5685cf0be21b34615943925a62be40af40698de608e4175808d0f36516c08f820106a202fc112830900d1023605f86f31f921dac40b8d650fd209bc8e585070b2a0d6a034c23905e210e404687d70e4a01a2046c2390de61cd43ec80691f921ca43cd881b028e516a034c351040202fc08f82f10872085c046900904de1f0410982eb1aca43d43f480af028601a40c391710eae1d547e88249204213c484c870d1c96038422541878c1214dc227414786a2080405f811f04720bc421c8217011a402413782eb0de6472c10785070b2a3c3429887610eba1e442768809068a40c42ac818708d6051a21cc6f30e461e5440890f528b6472c10780b10872372a11cc0bf0de6169c100889d284e45e41f291a3123a1e643ca859500e21dfc804826f0a620d6c2ac9153100e08e44374805869240e2400c421085d142e178857f0a15121e047918e80f301e403f84868fff023ca7140eb841646b204cc0990142107a055caf911f6045c07580aa8fd7481480f8f288fcf023c5a6467b811e081c827867a814f2ab405347e3867629a23f0c6a12ac234da3efcaad1f151f3e04788688f9b023c46d473983ee128c91c448382d202c48dd91df0e721ac43f284828f970bdc5c547c3817e031c87a47738f3a0d74394914e826f07d4058813684db402446b826c8cdb)) (q (ReplayFast.packedGroup 6 0x167c7ef82648233047c20640fd817e22141f2826d0f2902ee2b5808d0a9a02ec505894513a2080428440bb847a08fc2b58cff1cde029c04685210a9a0efc05d859f01fa247410081f303020dfc4a885971e1503f605d859f01be08fc2b580a7011a15344a189cf023209941218583203a53bc80480fd1431046611e947102ea3c2205dc23d047e15ac06f8561014e18f4321808d0a42238423b8fdf00161ec41329471113e346a046c23d1c0208fc05d8561011a007c6d2408d811a04640bac417084902360e380bb1e6e448c2908119011a08cc2b094850e2608f480f801f011e0954943825d1786109424d8ecd02ea12e425f8a571d05071e05d81190ac208f40e340bb82321484047808d003e08f4a7f92b9047e17cc8198717208e10a45e182d8811b148408c80bb0a7a08f42b6823f02be023c0468db115f21df2046c23d0a4202ec08c853d0ada08fc0af8233290a1c4c053808f203e007c2e791cd22463e041d1808d0b061cbc13240bb847a380408c81d103f202ec9db41f9823207440fc94ff0cc610220fcc1d10232007c38b90470855074611f823d203e023c08c82330be652140e886d10e261cbc1948561014e1484132858304a20a24ad141d1847a08fc2f98561038f190c819801f08ee19ca08cc11903a215ac0e3808f003e08f4290854d23ca07e4053823f0ac6249c8bd913720723654883821f04ca0a24ad19114843f40cc0478a8f04160b5c44d9055109a399419e8d2a83f3071c047823d03f104660e3808f047a04640fcd01f01ce21a208cc23d0ad614848bd823320ae20a40e886972086153408c87bf1ce104662b581c7011e074441491e502321a5c821943083a315ac2fb41cb8bea295c2e68328838f08f4a7c41bd83ea434a0cacffd038d041ea48810718d9064e8f9872081fb20447ec40d5a8de2772068c5551bdd033686a90aa817b169c37585bc8177007ca7786cd0b561092057ca0f140e0ccc4e0404984160122003c3492225000e595800316ee02ec5f08007015e047c0c081491722268c1008331214a1e543c4915f0bda2d6205dc0af0dee001c0c0811f00062ddc4d18b910402052430d84b70cca0cbc35290a50bda15ac59589230f322d640e8877f05ca4e845ec40af9722268c0018b7717da21f43cb88230f2a1e243ce8729298e001c1008149165602bc103808f017602f45ac833902ca06f424e91bc817b418409482ff04e210148cf8067235502ee003808f040e2cac0018b7713462e4405280bb22762d6205dc08f10fa1e543c4879d0e52080419c91c3039a2f64066806729c502be5158b2b1722268c0018b7717da531c48a89170c42052443e879b102e1e5c41187950f121e7439487990fb2196c37982012016165c10791bd0b721a04a1585e70bc21afc2d085a31e2a09e427a87fd0e9e1c6c3ee8807015e0fe405487d10e2a1d941238315062207340e5829f18b203546b2843f089a1142003ca9d134605240018b7714ea02c45958b912a4a1e543c4879d0e821e643bf81671346080400f819301fe28ac05d8bed000e2d6417293a1011a2f62003d5250f2a1e24595879d0e82059c100819301fe28ac07e8729122a245c830827106260c3c32e80068177059c8d0833904e20652003c6f3237e432406880bb017a091c0039144832b41845ac4003965605244d18b910de6000c09c82f12a221e5480480d7203a090c563879d0e82065454e811301fe37ac6f6834917da0aec5f0931105fa2a740a48b910de604e459582f12a221e743a08bed05762f8408980ff1bda38bca6b41958292268c5c886f3000604e459582f12a221e5480480d7203a090c3cd8817223a083c5f64003832a052400180d683af157c81540039456017c54e83af060a2e444d182010c42169c595833d21c64294661879d0f2a144c394900900061fa41ad8832800708046618513017e169c37982e522f2468c96485730442087c0018558832b05245c889a301ae2cac05f8bb50de6065451582f11225065602f8301153a0cf4853879d0e521fa4033835c82eb130c9e9417183ea579c1af41499726052422589a5165a0b940fc8b5a829326940b88bdb032a2fbc149879d0fea05d42bf814882eb2fa42328470829306545f782930f321dfc3ce817117b605241a889a502ea2a7c0fa829d285a2edc94a8b5b0246454c0eb827102ce05a45bc91c517c50a760ca8bef05261e743a0879910561bbc0a4817117b605d454f89a50c6a2cb46a6833d089e12742598344832b0524180817117b626940ba8a9f03ea2cb419e8195053a1d247ab8eff09221c4c5ad880502462de4440835e853b05d454f8b2d067a05c45ed8bb7053a2fa423192f4853b06540ba8a9f165a0cf40a489a504160dcc39f80b109d906565968149060205c45ed8175153e007c5f88195105a2fa43cc820b1d461bec3bf8b5b23264e8410e8b7908621ebc14e8bb70fd60ab4537832d847e3c22156c651299a23e214ec301010615ac120414982ea2a7c4d28a2d02922fbc14e832d165a153c5f84149945a05c45ed8175153e0524596417182e20ab41e0867502ea35342fb811326e637fa1e0c2ad17de1bbc0b88a2d134a05d454f8bf1165a4dcc19e851506922de40b393a8855b05c40ba82ad17e21034196ca2d02ea2a7c17e8b2d02264dcc5ad833d04e637b41a48b78855b) (q (ReplayFast.packedGroup 6 0x1045e142399df6189201dc01f0076095411c43c5808a1a0a192c6f906490f06058912a85df0bbc5e343bd83ee1e0a196c201017e0cb2056c6e904020d943ce87c70e521694a268c331c864ad459980ad0b26211a1d9c58d21f10e8e6a18c76874307d41008a7a86e702c4037434b81d21b721a2c25f1f590cee342829b921a37ac14d8e4e86732ab419d83391cbe147c1308d6d23da395c1fa837f1ca50cee19c8e5f0016007c19c8e5f0a3e248c1a2857d0696397434c833a86972ab41a590b91ca50d2e13083ff1ad90d1619c8e5f0876394c72b801f0a3e248c556859908561be41f88e5d067723443ef4339867209846b64339955a0ce42a689231c9e097c728833b1ca60ffc1fa8e5d1cae15f472d8e070c32398a19dc923286650840af8949121a278a19cc3391ca650cc67e83c31cb50ce61de8e5a865b1dcca2d424b92b2261c4cd824b13290c5635294970d590c4e047866921cd0c4618083130ad60c42189c3110ca214a45ef43118622194489e8529070a057a188c5230706057c1e983a0861f248c68b90b91b310bbe5c28997178a2c6c9fa8bbe85b318fc32290051f6a3fd216bd55b1bd90aee80381ee821f004408742b9865e0cec83890ea855b294c607429f8592558214ed24510764b0a14ac113248a37aa149c3af08464ce2144d36f24310a167618d7d08023a4213ecc151d9509e651c8bff17f509be537813c84db36041ff8e94848f3ef4309800b234d01ce0398ddf07d2401427981ef003600843a54227842a3e32110c8cd1cdd087e402911484330f6c24141ff9e7a43ea0fcc04504dd0746363872e838f0a1468f829083470d3c52b8f2a83270cb447c413d827a363466e8175877e39ba09ec3af026604f47db84231e1104f609984570a3e47b4a7d41339cce39c41ff8d6e8233104c2124101925639d206fd4d5097d035667882a71a25033672d82991d7d01be4da81a305ea0212019c0db0e05002e290800b0066035406f806f011b17e489b85cf115900ce01981010a42002c0468a330842033207bc6f30f8502be26d8d6e806704041e780a7075e035411f800b00de1484119823d1cde02bc7408d0b1da23a3c74d8e331d7a146c07b8033129237dc7e982a120a2089c1f98eaf119e1fec75240f79c6645ec72d88cf052a09f42ae84e91d5d00ce38d89491d1e00cc03a40af81aa3a0411e8e6f014e0354046800b01ee02bc8898543276215340f889eb2682169c29a40af81ee08f4737808d0a86002c0c7903d05ee02ba080c00b19c5035600586e1001608f411981012656023408c8e6f263e035417783cf014e153412e832f28223e7c9af86a1282e165c8f3411981aa0234005939501aa002c046930d01aa02344c5823d001608cc080932b079e029c19785dd0a9a1bcc8528cc30f321e6c41588170b7216f42cb86bf139a09743198d930d422b9a080c0d5011a002c519800b02020354197808d13160464a0889ea82330354046800b13d6002c290917b046608f42ee854d02322e9c9a085a7159d046631885ff0c02180c16d8b4682030354197800b011a08f42a68e6f272a28d461b879b102e141c53140d5801614848bd8233011a08f406a9077252e3fc405389dd02020f3c6c940d584ba007c11e8521001608cc06a932b00de023408083cf0232277410c41198d42064a080c00b0dc1035611f823d1292035207bc00b0bed0356005852122f60cbc046823f046608f42ee854d031e03549f0893f129a30dc849850681ab080407b835d0a6a275406a89da81ef07c452181070bfe0b6c4fd40d58c02041a063d29d23de0352005c149018e03dc00f86cd0016158411f856b014e18f411e8521084a47c401684131dce097487586e2818f08f4005823f01ee007c36686d10b3e031c2b082330ad6029c31e8643011a14842a68181186a17ec9fd84130836105c2e78f1708b2040410491f1169204f412e833b0dc504064c5810113ee07fc42f4101aae639ba07bc01f0d9a031c2b580a70c86023489e81131a861a8c7c080f704ca41dca6c834a81ef15ac97c842a818f007c2b0863d0c86023411e85210d8a160c7c085d104a6031c0898d4303924eea063c253003e160c7c085d129de08f42b086430c7a1b142cf800b047e15ac290854d0dc643ac08081c904122dc40ff94c68177044c371400b8292002c26b808d0176262c2a6808d127e169c2b592cd268102ee005823f014e023411e854d01ae1bc42d380bf0572031c40895432012029480e824304ca0cbc61d8a0e805b3b34470400b811a002c016832f047e08f451e8a1312960d744eb402d84ba00b405d856b084902ee2b080a70c86007c53780bb1072104c23b40bb847e02343508a6f0ad6029c11e84c30746102420984170766286a016c56b0c8602342909335234a082432c9077034e06e4212801f0ad647c411f8047047a18f411982db0ac2029c046802d0a7204cc20c8fe5180607ba016d1f10c7a190c11e85210762514c07b81ef247e00b43d483b313ed002e00585050ac215ac31e852127f6037c36b88e0801704640a480df047a02ec2b08233014e18f4321808d0a421534a778f170016167c0ba8a0f0de60b942de8a03103a0cfc255417593e227841008605139504660468946817708f42b0856b014e023405d8a15129a276405f8119148a1ba41f280fd014a) (ReplayFast.packedGroup 6 0x95c01280a7124608e4328814500fa017403b90570e0a295c823905508ad051605389230ca2088459781451cde11d44f0894113da23944e54145965e248c29a93e103e223949cc89e0821f08b408781448443248c05380250689029e55690b92aa616642928923014e127c09780250d3a1a4c27281db0f7a411c4ee826102650096097830f004a0884147850312460c941058320861f04bc1878325804a088414793c90bb2248c2ea91a713ba248ca50825f06490c3e0128221051e175427d85050a064f241458e2f1246120c0978aad234e082c92d87eb0482077c27d825704be1b4a110c37504660fcc0978375003a00944918fcf155a0074717922b01d2248c076830f02be008400a84ab04410fce1ba802525b10dd6556801528ce03a449180ed155a0c3c1ba824101da03a4556830f003a0094717892307e63c24361881f23a90fce074892301da2ab4187815f004a024a1bacaad01d2248c076830f02be252450d430f924604bc7af925085a342b46fb4025955a04bc49185371f7a0094105825704be248cafa86af0441009609789230a6e3ef4012852522f50096491812f05a21be401242d1861e248c097852705a2087429b8fbd29420dd4491825f04c20fcc30b868d0a2a55dc4af8c0f016202fc3b38a6486eb16b412f826117950c3e491812f0a720d6429382d10a6e3ef4115825f061e528433086f906e90c3e130825f04ae5084074846305221f4c51d830f26724104848430f9a3a0c3a29cc2310a4f149c491812f0a6e0904491932b025e14dc7de85390252088229cc12f12464cac29b8fbd1246088402e8538804b00942724527825e248c99585371f7a082c2934539991a057229bc923048e496c23d86c304f6149e491822190ca08821b8c371254d14566c88de11ba9073642281cd22e9143e74b82a51bdd12660188e78889b113421343b18c2251cc22881e128f612641d843918b9a19bc21941eb86220f5a0c4c1eb1bd5025e25d8fed0a1e12f200fc83d2372485490986f9012e09741628f491fda403c7dc8501226e184c00f8390803312cc37c80190a4e025c0c4401984ba20f490184b30df21ccc9149211123e198c7f6801904ba485487092031f46145471d8b2f13ca25bc23a80711a81149e41e921521c2480c7d192130df20124344823d23024ce42934019803214dc34485f10bde3bac21f84248a6f0974016cb73105e4aba00cc01904ba051a00cc6a10d1220f490a90e124261be43d780190a6e109400fc5ef0be21a8400f802d0e162d0c99c4537907a09642128aff003e1ec2293c83d2ab64da2290c0971fda420c05b91370c7e184c22d839193ee172a1b6d57704b105be0b793a4864f08044ae40fd8b4e03f2068d4e701a1032e5b68b7f151651e45dc404984ba012406587932406174414782550fa65372065c66704aa0c9a024c0cb0722012437c825d12460b14901924d06da08bc40783030c7e17bc221881f0236076c27284410b3e007c0f9814901ae1484291d2c31a5637b2290c92305c61bcc43a80fd0f3a256c4ce8947130625fa28fcc7f16410e4611e823b0856561c1c8451595fe0962065c1810082032c181823b29c5032e49180cb1551143e0c091368a1708546a98f7f077210c610a8f96803f007c21841c1803e07020ffc01f03fd071e00f81c6818f007c063408d803e0232016c01f00590ade00f82b683af007c0eb40ef803e03ba284c01f0eb1141e00f8d88812b007c04a445b803e116a27ac01f0ba513c600f88d089db007ca1f40d9803e0362274c01f18c5077e00f81de89b7007c44b44d3803e2b12255c01f0f0905ee00f817a893f007c571449b803e4d92247c01f22490c3600f830c8907007c883439b803e0e6a240c01f2b1d11de00f85be88e3007caac446f803e351a232c01f1e65006600f801888c7007c7c74461803e3e0222cc01f1db1114600f8ed6889f007c76a444d803e3b32225c01f1c8110fe00f8c2a8877007c4934439803e242a219c01f0a1d009e309802688633b34914442d9c4e375c0c68f94885345a425c441b8016194a1ffc3c51f590fe65e887cb14450fd6a828bf284a3094438e43f38c2e2cba1f8ce6f1466233421083e5aaea55c40a48c7f24f2288a1e9d2e108062c0a1d4cbe71e8d0e8601c8432817704e405d438780820db20e0c1c107390d8612e80b885cf09c49f642d78a263a1a161c36106be08044cc42bf840607ec1d08b8500ba282a12cc11305ad0946005894e836b44dc2fb903904a104760058240812748ec5078b4505ce2c32048c11d0c0e07942e382c2806300c426c8e86806300c4a668031289629bc1f240319d02464468083cf1d0a144c0188d71005e0f1c73d85271cca06d44058093012239fa049c22f1d0a3a048c88d011c5a580c0288e8920f637b2048c0311ae2024c04841b5812246441e783c71cf600c46b88e851d0234043d994f11cfe024e29983fb1cf902460188d7108063a0a018c3cf1d0a144c2c68e812322010c1e38e7b00623a0c7f18e8914961ab41fb867917e639f41d4877b07a6096489981bb28e64042018d1f914963a1474091911a0202446f68031109d02461c391f914963a247428e81232234040da87bb1e0e024c04883d51cca0afc23c8447207639fa1f2ce891d0a3a048c88d011bda1a3432a822f1c5906ee21081ba87a7))))) (q (q (q (ReplayFast.packedGroup 6 0x48ec0ec93d302260974099837f1fc6062c2108101002622ec1f483d2803f04840d880c5014e17c437b86df089e184430784091dd6242410281810d42059c0cb923b01763e9490995b71dee319c425801e81770384a288d8b232202c405d89c0832f1bdc0c085f10362081406281210d42059c259849d014e1b7c2278eeb1212082c18881971b3e0f64163902328a20b9459f897b16ae29ac5a08d19217d065e22d95b882cf0934198412183621bdc06286df0c22183c2048eeb121206044c48a7f168a2e340fa8355024604849e9820b062212cc5c7816902ce10845c58149018216949ae416796fe1fac7454121812617aa062c5ef0be2060437b843f0242127422693d3018a262453f8b8b141e059c39187c1049e0e240cb8b7f071630045c641978bde17c40a480c5131210fc5c5818114fe048424e81670e461f0484c83d9049e0e24a0f81b10762124c2538b8e82cf0ecc4c440c58302048424e844d27a607cc2f885ef087e507c0d886f70d56086c197814901ae1b5410286f306ca1e54804816712b626744a380c521da087412184e503b2076c84382e112fe09cc4bd4167824212742f885ef087e507c0d886f70d560cbc0a480d7017e44642f885ef087e507c0d886f702421274355832f0292060454a9623080651320b2c2e3214e1e643bc80bf237e063415941218292035c090826902ca000c4018c0482cb09a409085ef0be2052406b843f02ca26245c581f5017e065c0698f990e46059c0b487c116ce2e3c84c84b32151065e0b28989016209a20b2c269024217bc2f8814901ae10fc0c086f303ee429c3ce87950e824024199899d21da090c0cc80a5033a044c8938ded032e417410d8165210e25fa0cec5f10bde10fca0f93d306221a8425990051b3d06660fb8205033a066487b894702ca25fc9e986a1205d0cce1348121029226348534269824217bc2f88149087e06044ad8a7f152a588c10086f306ca215ca2641218bde17c40a480d7087e08140c0832f04d2256c447889314fe2a5410083310de6048454e8c7f05ca0bc45358ea31381048609084dc84d30cbc2f785f10292035c21f941f040a060419e88e71a5623ac4c48b8b066609a4001433393120b141de8b8e840b06c42f785f103021bdc52f896f161a081419783331602093421f941f16420524355849d06c60b1459483bda7660eca126c9090dbe408c126844e86c72cac45b88b312de035c1348148840b2c340c08a5f040a370c59542058302297c1028b2909662c340a490a70f3a1ca49e989e512de02c4af68db900e2108458c42058302297c0b4847f161a25bc0a490a70f3a1d048dd81812c3906c60c086670cca081452f896f16022c340a486f303621e743a0961d0666059c8dd42058cce06041028337866234aa115cb91171e465453f4205830208ac0a282050f121e543c787f50cca052400190a5131250d483f422b840a1e243ca86670d161a240c093d303e60d8c0a48331214908162f8843b0cc61994333868b0d12195c0c086f7040a0fcc9e9811306c60cc46f6841b066e47ec13882d509ca076c11584d285ab23144fc42058cce1a2c0c0820505aa0d8e089852285ab06041028113125e135c2f8843b0cca199c34586570d9e1bd41988ded077a106c171833723f60d8c97a82710f3a1fd4228873905aa28a2228c5f108760604a848a6b11561144a2743bd822637b420d91fb066e0ef49b189f88837281c07f8a72877b09c411582da840b199433386570302106c1de8204883734ac5b38b8f066e3f045798b4487e72e445f08b7714ea2a748af8fc116b209c4830811305aa28aa1dec1810d124f4c0a286650cce195c17182ff0292000c37888750f3a1e543fa8789077a297c3e28b28877b051419886f109ba1bc41de833716ae128c53543bd94e61f145ba4337866e457c54d42058d9e1bdc20d412f88ce0ef409781811b862702097c4d7025e0ef4872849d0dee1aac10d82050dea0d943cc877f030241846e18a7314d60b949d043bd830249040c0833186620cf453941b194be0ef458040c9825203220acc83102b101e60d880788783455424c43b383ea0f021bac2fd271d0c26184909e86d3086c86d43459246099219cc08f17d50c9e0478fb0857f080415f41c1869a0702086c5dd02190c960478c5e821304247fd430f86723982147c02525dd06ae0d5933884ff1a1c912426f81d22f920acc15909d106c60ab81b084c300fc13f425786d228ca04ac61d0129093e06b85a9171508e6047815e8443165c50a41d38d6a337a0e2c24f2a8105166b581448327161c1d34145925e0c9c2f24065a7c20382012c12f028a1534053802512462ab412f82571f5a0194aa493d7048e469c37d90230c1a183c231819302922c2455a896b16e213aa0c9c145155a029c0328923047e1c741238261032647540e2815f012609ba0c9c4d9028a019449180a7234e183c11f860d08c6095c37d825f048e4f5caa490230fc501960a28aad04660094491925b0d8614ec16d80650fb613643ef8193208e2772032c0a7028a2ab4012892304be3eb459782570a9a16340a48b09156a25ac03281d2828b2ab40a240cd819a39ba0a2c25f025e088412b8025014e248c11c84d90ca22cbc0328145051e0d641209219267101960a48ab512d6019437583b3107a296a147c2210462) (ReplayFast.packedGroup 6 0x814763802f155a04e461883c71d41081683d8eca83ff07fc05c8aad070e36020ffc0b9070e2ab4977920d01720f1c10a80b902fe41ec1c38d751b0600341248d7883bb02e40bf838702ae2ab466f907b03ba33bc67683c7079e33846a2800d049233920eec0b9155a055c6888157009d05fe5568387023349d475e40b980fe01b40bf80b9070e512c491823d039902e6036814f00ba2f0c0bf807f28960814491820b023207742128f9f017210441df83b91efa3d442018da882334f4c14981190c91077614994ff03d505fe0368923041601740ee81ff02fe411c24486a109e60f5447d87332a6105fe02e806d03ba0e1c1a781ff2896248c1128425082a0f540bf961305090896270849d03ba0174036834f029e07fc1ec832f070e248c171820b03d6160418491c504960afc0a482250b2e2a4c0ca8b88844b0afc6c080b10449081610586c70b0a07ac82141ff80da512c1c381fe83ef16ac2c541dda89601b41c3814f1246082c02e81f715fe55dc0ee8007005a44dc0f592ee83ff248c97741f79246367c6cd869f04c907ae959901329ca07ba0eecaff243a55da0dec14914be035c4b780bf28c202c40de41ab83560c8c0058299092903be00f865080db082c03f80ef062240cc036802500ba3e8c47d81d3802e02ba077d44b041601fc819806d06b220dc02e80ef0df212247d188fb00260a3c0d8cfb919b20fb2077c07f06b240cc212805d01de410c36581b1083e2f0c82a81328363082c03f9033004a058441b805d0bd22a3c41c40ef841601fc0b0812706b220dc077877d036107360e98226836300940d593252642165c5af40ef80fe00941ac805d20aa55dc07780ae833b35bc2008e6681df490c12e8ef680ff01fc3a88de32896109420a828e80ff055c077807f208503be07381e30d961094077841f072a0ada077c03d00b2082c0a68157084a104427086f90d92078c6f1944b10721f6ca5087eb01de11720ccc7eb0a7a151432941978ac2183c329418b8ad607aa0c0caad005a51ec22c955082e31cbc194416792d22c4c5878b0b09fa1f0440881671ab62c5a0b3c969161e2c4c58584fd0f821fb49568b110f921cac41e83b314b10306060862a828f030492b4079811e1f340ee8079090d04be6bf8d831ab2336c32a8d68819f051c09780ff12460b8c067823d003e4abc829849d145620ec507412f875e047c0a381f301fe033c491801f1eee0b8c1d7811f005a0cbc4e0812f141d051e18080fe825f06542538a288243007c0a040ff81fe048400f86f70c9e184c01295490d4a0ebc08f81f3093a033c016832f1382283c04981948243019c00f86f70c9e09dc1d7811f0622057c8198af9168606ac215820b024103fe00f80250dee552435280ff0622193c3288277075e047c11f815f20662be45a1842b09c606ac090c01711f503fe00f86f70c9e184c06783af023e270450780932bd20522067c3af023e00b400f80ff04ba033c328823f0272044c0588b14819f009400f86f7025e00b41d7811f00e203fc012825d05c604e4197849d0226033c0a381712585033e1d7811f0272044c038802d065e11ac09080cf164d051e11d8cf6825f414ca3d864b0cc2198c23040ff80e200b412e83af023e04e4089802d0692009400f83af08563ddc08f86f7024203fc9578651269e414c845823b075e04bc0ea8d08825f0a4c77340ff803e3ddc99e802d065e29bc11f8ee70ebe0f6407f8a7329122a6a090c42b005a007c461861114de08fc77383610232387a07fc149214a29fa07ec01f0dee1a9422c8710805b007c07e8923005903f600f8025028d031637980fc8177004c7f140a7928212cc4f483b32112442a03fc1d903c2078c0ae892d203d007e2f881810dee06c410280c500fe1a8400f8167049a34aa00fc07f0d42007c2f881b10dee031436f80a70c1e10247758909040a17bc0c080bb284a0cea05dc60f0c2202ec77e8e85093a03e408983111dea052400185b32686301453f8401039902ee049831101fe40ec57c80bb071e1244041884b238d02ee1d780ba81ff024c0af874900ee0e3c05dd1811e5501fe00f85f103621bdc06286df014e184430784091dd6242410285ef03021aac197807f012602ec0af874900ee0e3c8c083851d1502ee04980f920762be409080bb286a0b9442840bb81760b945ac8b5716c229aa05dc989172208ac39d87ef20fe052203fc1b1018a029c37b86ab065e060400f85f10dbe18443078eeb121208142f785dd1cde02ec03f80f920762be409080ff171e2d14858834916cd03fe2f881b1018a3bac37b86df0c1e060410289090c22007c05386ab1cde02ec03f85ef20762be4090832f01fe4d0c0014121892e07fc01e901e81ff060410281b10dee031477586df0c22007c05386ab1cde04840018349025d01fe0c0820503621bdc06289091dd61b7c308801f014e1aac73780bb081217c407f807e82432f645eb84a3153101fe0af86110c1e39c4090801100fe00fc5a188f9242d04860af8749242e101c90288f881ff060410281b10dee03144848eeb0dbe184400f80a70d5639bc05d83df02be17bc88284971dca062c09940bb865e044c2f582952a1237ac3d080ff05aa1e64513877f27420d2420d401f8362031405386f70dbe18447758909040a17c40c08121003e1aac9e984e50436)) (q (ReplayFast.packedGroup 6 0x4c5c9a68c311bfe0b0475b4087829200945978b271632154c2348293086100863538657245205240439203123e38ec0104097800e025c16a8b7309fd021e6af8d9f02921a9c3c68657054e008652f896f165203045904001805a1be40008021299a44dc448852900af10842844021800e138c000919102b604a48d684b3005a009437c883d0d4e487432b802080033c640168007004a138c37c883d0002015c8b58097051e08ec0b0838d0252415202bc02d004a22445b98057209a51748ab4057800e009437c802d11221a9c32b921d0966138c41e847b0043052406b85a706ae432c71d8b2f15de2bc452f896f164e2ca437581f5017e048c0b48236800300b400384b309c620f485e815b204a1c1c08d80210a062244afc8e3b14be25bc59480d7016207d40b480008043001c271815b024e46b4812815f004a1be441e916b02de025c0c483ab20724ce457f8d9f005a001c24e883d014a032a003c025000e1be43558021005a1ab433085f90a520b1488b908325e5008600380250d5a00b437c86ab0cc217e4294911304fe09940508838800f097c02b822f000e007ca3d86630cc2118413b4007907a015c003825d0df2410c2108bf7026a0b8c197830309ca07640ed802120a61a949588f7705c2199c33080f504e6136c1f2868f23220f1c043842d2c4500865fb821b101e134c294883907ce0fac0c380211d3d001e82380570df20c0c003827309ca076c466825d1f3e5334565905325620054265941c80af411c090886500ae20f4070842101fa00e41338a6f0481099e14f8f770a7d0386197840d01c217ac0f9835f0f36205c0898deb0b96033c06b808da8c20b4a02bc05701fa1be4821842104de099c04689dd053d023637c90430a520f1c04689dd07e1099e37c826f062a015c07e86f9208620f4089821d052e044c197851d04ce4b0a02bc1410466015a0a0c83d0172044a02bc26f00ae1be435286670cc20b2c1528549051a050414b8b2f065e2c3437788ed02922ad4196896a8597489c1bf4057a99a09bc00f8f2f059a1be43458547107a0b2c16e805700c6240c2e5820b20890b7613786f90d162032169ca1f165d0b3637c868b0a8e20f457c822c859709bc00f905484df1be49fe826e854b1be4295848e84df0874197883d04de0b7410d9047234e052406b85a700ca219496485ea853f44dc7818fff026509be309821d107a09bc14f806503e614d4126c1f1017e169c419876d0e520934069429f826a082ca23426f865e04d4309883d04625704032840d0bd60d7406b41ab850a100c98741a38c2a38e2043c087032f100c75c40879afe374c6738dcf1ac636f428983f7278a03746e289e71f660f9c043802112ca0b342b78d87260a3612006c00d1ce906260f4829e82c32464633415987a22ab401c81590a1e3c1414a840104ba0b7a0acc3810c4902ee6fd82a51d9100e603381ff017637ac01c8aad075e39d428d837b0f461e943808809010608c411f8e2b1ce614c46ee8621079a39a4641844707e104ae1bc80af071a0ff49218e708177019c0ff8083017610046b783fd114239c205dcaad1ce902660ff8379015d01fe6f58dff031218b4712401b8602082c37d8ea31776065c00d807f106e1fac188933902be09bc0d58b3080ff082c04c807f02b1026610586fb032e008405d87eb00fa0c449e98ea300ba2eec095815d106210bc11f865120563bc40d187e10132408a095c05d1a4d02ee1f0812b0175006e008801b00ee112a092c2ff290a04a430981612276015c01e91f481ef049443040bb9de61c7204bc0bb012e12cc163883d09c6002c34a86a1068a08ec80791f908420a4c29040bb81ee025c25982c7107a1a8434e8322812f0b2c05d86a10d3a12dc95d809704c90b2e18482d3084e104416a84410d42007c165903881770c2421384110856002c350869d04760f5c8fc80bb02124452184c6a1061219ec1ce430985a61a8418480f70d121a742ab8322861303dc350869d0f260c2419185890142095488a432384ca3b9408e43098f260b4c2138415085603dc8ce811d0106020403d820d15410b2e165827b1a450b4e16986a103b2078434f869d04c90b4e95981e1084e10548378109ab86109a07bc6950d420c8c0848309003e0b54344849d05a6029412a92031fd63b943a3891f045e0cec5978ba1161a0ca44b780f714ee4322194ca4928322ac2169c30908561a5400f82d5226e4acc34485471dd2110435083b50aae0b4c916432386121a8434e809711b90c2600f91370d421a7425982c70c990b5620982d520090b960f1850685ab12cc21342cf82922f4c36c8c7f13510b0e19e8194857f0f5c6e3900085672cec2cb8b388443088450c4299882a4d5214ac4491d9507b61a881ed0585092e8628157049509de00f867683df0d34016406d80da057a0c3c829226e061a04dc01b0042026c16781ee84e718dc357404f809e336a134cd631c3a389a0c0c01f0301093e00f934e806704fc019424d86e64f82125c23b1c1508ae0a282391315089604d9592840b10446d686af079641943ea845e83ff07fc733400d9ce639dc734800d1cd907fe8c88cfe83bb45e406b417f81722ab41c392ef03ba07fc05c820507f641ec0bf920d044a0f1c74c4225842a0fec017813918623ab2102c1ff03ba02e40bf8aad241a) (q (ReplayFast.packedGroup 6 0x29e4b78b2b0406052406b85a7014e3fe459840a78292035c2d38b0d1656080c0538b2f1e464aac58c80830182297c3ff81c111360b8c43640c181ae05244018b2a814f2c34595802d03de0cbc52f909d095a2caa04dd02b0016552204bc39728c9017e197802d167a0d0422a805f14c901e612e8078810f169c10086f306ca0a0466187950a260d6c122407fa9f2020c094847b01e21dd436486d5048215342b48cc3065e13d2037c001252a2d7a010c96f00420cbc5868aad04021814586800113e20dd457d82eb00d331fc0324021961a1bcc00085a7004202fca2d9463237e1e742cb83fb0f8e4264032c421164900864a0897703fa165c1404015961a1bcc010842b0036165c01282010b4e0052010c0bf0b4e008401a8065163a21cc1594065961a07ec032946316360cbc7fc802d177500d601081fb017e169c0008025161a00d40328015163d01966b28f9d281500d658686f30002008431080bf163a01c46b291a30e460b8c8048251203a165c0348b348043278c2d38b0d019e080401289f1091a00560109462800f10ac00080250b4e2cbc3758015157620743cf8b0d110a4f0ca2d80070a2e00861978604802b12349cc8b1c800f1444100805d1281000600090a1002a000400384b30172108400cc17f09e6377c1ea40158002001c271883d002a512c02284210222001c0008015210213dc8c88a6f0482512c2719295064100560008007096620f40a08d2708421eec1f4828e8027085476340018042004c0008deb10ca024c00f954e8027000400a80210026108441e91272586006403f91a70c26024a00cd1272586219403f40138016004a00ac001107a556c8938007004a127401a8019258603fc169814b1b5e005201ac01314de08fc41e80012ab6008409e912701fe2192010c23d0025005650789e5138207cc16140138002001c01284b30df220f401080652ab600d48c8837f03aa2b2ca6684f909f60044009801507da110c037850b04c20eea037d55b26e600941c483a505a6154c2b88f92806b0004010883d00ca556c0038025006a0064037955b004a08ec0e6406f800e08ec14940658002001c0128021006a0064032806f119a021c6af842322b20c0a043c00709660dfc0ea8acb09f213ec009801507da110c70d8d6107f6388a037c63b04d207542998e2080cb00040038025004200d400c84b309c61be400f88c3063a019431d81d51c41019600f88c300020194067899f08d6251a032c02d065e001c0108001093a20f450d8b1910822dfc0cd8a8a806b000401080351bd603bc4324035800e03bc24e883d25864dcc169955b0aa6449c49e814b10ca227448e879d0d7e27944e08ffd054e041a010c001000e12cc24e883d08420084077803500ca021c6f682d3258601fc04b806f04320fe2043c001107a019421080070966021c59782d31bd601bc1fc833d0e4e2e72043c001107a019421080070966021c6f5806f07f21c9c04b8b0d05ea284204bc2f305ee27a2043c83d00ca108400392c300fe01bc1fc82f305ee029c29a407fa6e600e47378cff18fe04fc5114035800e008407784210002138c24e86f9107a0cbc3508065069200d45978b0d00fe1bbc9b9945b0f3a3ff40378c7f14b900d63508e93052d00860438007107a138c00080350136009404b80c104760f5c909842109661be4181830b0d5e4e9444884cf0041030617180251abe4dcc89383452586090c0ee409b810e00d42108001000e12cc271883d0d42097406082d509fe377c1f4809b0c3a0c0a060c0251a9e1e346af82270c520b4a043c007010e097419783c7006a108400084b309c6127441e830322b2030416a84ff1bbe026c1f440c185c60094060937301c1030606081f305c6009407092c3032a31fc54a40e187ca09a2060c0252aea449c1344087878e001c01a82e30842000401284b3093a20f404b830322b208bc0508ded018203849e3808712aa2582070c0250e661434294812c81830094586957112ea47e413440a1a6e6449c9618087818a035a01ac007005a09740438035078e464425986f9049e007c461908b09c6108400080732a6a184c171849d09ae00941a4843d01824bdc1be80a1019704fc0824087800e12cc37c802d04ba138c210800100e60a3a000c0870106021c6a48007084a021c11f80010196387c35084e30df220f4070815d01de04a464c938324620a5c5978a5f12de02c428a40e1800e00043508087019608fc2718fc502a2097421291911c3e0a3c80985010a0a0bec30f40878002001c0658e1f09c6057c8d6815b02520384043864124ba2d4a043c007096600040658e1f09c6056c070842519321a4481291ad0df23d3c0af825d1f4204a485e892903ce1a8409c84d7060206c400980a11596021a070c00701c229bc271815b0002032c70f842110ce057c12e8fa1235a12cc85e89290df2079c17186a10272135c0a480a112de147c58640e1800e138c0ad80010196387c21088672c2a057a065c0010196001c16a825d051d032e00384e3232246b40ad81270196105c9e740cb800e4644188815f0002138c0ad8129069210f412e8fa1235a12cc85e892905c629bc2cf86a1065e04e426b80a1165e2bc45868b2f000e12cc24e883d02922c0459486eb018206f432f842103d903060a489610a3e059a050d2f706fa) (ReplayFast.packedGroup 6 0x3a720d0c34f204a4d341be819b262212e40d58e5c8197042c2fb80012659004ea7589470376108406580130402068450b8a19141a543450841d789323a146808ded05ae36ea0e8c4991d0e10046b841cd829225640628a7a82cf277c98440d381ae251c11a80d31006510450a40d3928e26f48bc89c48197251c05f80d31f921e6c0b38a190c0a2852027c3b5048600042108223009e35ec66d8d711b02032c2a0894722f20882027c1bf0232032c0278d10815b251c4e38a43148e285c0568a24837b104497740b1836206f2011c947016226f44e48023138506f628c8e331d763af47698e9b1cb63afc723821106d617142b9914883631464963813f036206f46f48dff1be2084c2b985c506d614ba06dc0db1a1e342c3148d1281b714640e58e331d763af46fb8e9b1cb63afc723836b0b8a036c2b98089098d072e963813f145d06fe4a380b1137a271463f89be837b391c7268de7182a38f20d8cebd061e09f46fe41ab9d723b1460a8df88347130c00084bc833f033c937419d85060ff453c410f8642043a0cdc00103a2410a0cac42121cd061e9a7802b003a0e920bfc0f5029105ce21084e11ee105c6145929b051905ae1699373224e4b0c31c955a82d30d3c8d484b882cf13bc1b3415b82b628d20b0c279110e181451a415b818a4e520abc35d172904968bd802d2205046e4ef8838821b0944504410b8ede007c89440e393d61bc41b8832d272900f611f815302ae038c01280ef205604943288713021a0994085815302ae023c01e8077056e11949fd80e702e22802086c08f0e5e077c1a7410b8ea610d203cc95707ad017e0ec81e322da4092004c0d70b4e020c1ab805d011e081c3ff89350012001c8be89890de6017c4db89af12fa3f6c30587990f2a1dfc0f293a122a6195c173898480bf020c103808f126a25ec0418207011e24d48be87ff00ba268c003808f00f2017c4d882ab0672260203ccfdb0f321dfc887837722a604341a689a88013020c06b8009000e017c085819f040602fc2d383af06ae0c9c03c811b093a41fc26a92b719f654fc3f6802f2012085c419901d009615cc03a871b0eb63f4c0b58dcb206223f415588f680bf0d34085400981ae2ab402f82e300120d34062400981ae017c17191790486081c047805d001205cc1a381bf0fa612ea004c0d70b4e1bcc02f82e3110a1e54804883322f2080405f8aad018a017c2fb8007047a020c103808f126a2ab41d7825d001242f452740099f42458c1be934d009601d445f871b0112002202fc083040e023c49a81c1080a3d6c2fb8325149e017a0a8c61305fa4b3c3c584ec829724941204147801629bc014806904ba0674287840105bd05061688e6e827b00b437b8349127104de5d284ef114a2e8a09ace9503463b1a096c285035609b2093c25b13d5048e13284cd0b3a3b3a088c0b90855042621381092025037602e800101ba00841e08007118257942a98aab150a0d0c5d44107a53a072a07ec3af017203f207fcaab17362a142548ba881fb0ebc81a808f008a44f407e81550626001c8b68419049503f61d78045227a19b403740f58b2e0b3a00dca85151229f4540801b1ab503c64bc92a681c315941d640dd847a002c01440cf800210aa060c0dd0e0502f62fb8e3a814f0df49a683c325ed01be7d6800680d30a5473a40658676001a02fc297000d00d620e82248053382c0034021800217da00dc029103500565238001147d001e586802102921bcc4b7801b002a001c0538001113a516c9c382eb06ea22a2010c79d0e5225bc00a8007014e00040108a6707660192010c007014e1e6c40b8149002a00846ad80bc80430524413896e8037001c053800100422cbc00d880113e1006e01a8021165e00544b7801b000e20040534035814e0084597801512de000459e89ed14ca017c25890b680430054003896f014e00040108b3d14ca108485b8b230f3a1ca41d940218c42001c4b780a7000200844f8806f00d100860108015000e25bc0538827006a02f62108a5c806b0054003896f014e31fc176929514a9008600a896f0037209c4dd4015800e029c21080a700ba000400a89f100362c9200acb21002a25bc7988148802b029c02e8007000200545918b250b2e00d40108ab6806b25bc591820107f2509c2d38ab6802b029c02e8001002a27c400dc0a700022cf44b7937718fe2cbc17182eb048e2bea00ac33512de0cbc053805d000e000400a889f160a4ddc63f8b2f05d600841ba8aae802b1ba44b780a70412001c00a86fb266a00d4171801b166e4dc455e403582e6450c0eb93ed230e1ebc2d789091eaa4d542eb401b98fe25ba00ac96f029231fc4b78b2f014e0174100938726b6051c33f80a5227227a2003c0a7000e2cbc0a48001002a006c01a8abe802b001c5978149014e00044b780bd002a25bc4138a48817b001c5978149014e017406b803592de00d405340078c4225bc0a480a70002001c5dd814b0aa627c402e8a67017a04dc15640bd814e0004003814912de2eec2a9820119862afa003c1490de625bc003945b0f36205c21b8b18800f18844b781490402029c0008341000e296c02e8d1d163a580455a4007868218844b781490402029c000814b0aa6001c02e82ad0b4e02f47f7891d102a019c171882b106e29849cb883e800f25bc0a480071395)))) (q (q (ReplayFast.packedGroup 6 0xc644b2850307aa40a41e283d717fa038200cc34f04a64c4400e8019097e010a00cc00f084200640cd809f25dd0076180800f0bee0d3c129931102aa04e41e3801d097212fc7608d7d1d8a343475c90951d3900760228194801f08bc00382e3003a008c0528047000200b40078303006a0004016830305c6095405080511bed00d6965880f110e28d49ca86f30c45003e0238023003a3e9c85e9025001e09548ce803506d20a2c96f86ac801f011c011801d001e00b47d380071c7601d400083d7084e1a5434492130092105c77482be80eb38ec01683d7226e1cc497940478046007400382e304aa011c05090eb1bd90146afa932c808f3e9c5a690bd204a02f401a820b0bee131487591691d06292c2c7403596d2423a015cd01020638b2011c01d001e08bc011802b000200d4106802d00020f5c003834501ae090c02385d103120c1c0278bfd2b25013e15d8ff2808f011c96540359f4e0074015802d0002008c00783d70712001c171834501ae090c86180350ba247ac71786670c8e4efc02786952002025c0a48b8b018a2672027d16928620a1201ad02520720cdc0e8402b803a003c01582e301ae013c2628034808f0b8c181880f110e28d48bc9394806b0b8c050819d1bf900ae0158023801e0074117800701b638ec0e880d521d6000401686ad16e6008c1068303056a0b2409a83450d3e0fec6f9402392ea38ec7d38e2f205231ea00ec25d001e0f5c11780070046007400f821b006a0c0c407801f000228cc75e8d7b08023a3a01ac253003e1a5c7d39137204a000410d86a10bba011c197838905c6421c06b93bf035e3ba48ee857508a60e7c04b80d902920a1435e9435062e059454a401d8046003c1a78051003a014401a834f0046003c8e285f70c8a47f4271842100af01cc97740518056008a01ac34f0046003c0158035003b0c6c00e82fd0bed00762e88303279255f4775801d1b8d00d6011802b069e47142fb800f05c618fc322805108423ecc979402b969a17da011c22f01b6008c01a8001001e001c1718349005636ac02b849d053a37f42008dee80af00040c08303265a065c75e4035804608bc06d800f07ae001c7d380350d360d24015828d127214149df4035801e04b2011c22f01b6003c0038253069e00ac0118057098a0d3c1eb84e109c610843a68303236600d41474057800e08bc0078253069e008c06d802b05c604ec106804b236645a4028c4b9037d012e5fe84268047036c0158fa71c5e008c06080de8047011c8b48023008712e4142402ba6ce10048b1402387ae03ac1058421291e1adc1cd400f804647e40158031004614a4007822f000e0d1402181252596012c00f80cb0605012e294812514ae17dca8993fb238a191402b84708087035c08585290086007c18183c70d5e4d8488b854b0096191c2868432809700046058a330231010e018810b05c6295c8d483c70096013c25c402b8046003c11782530a5200ac3509103299500ae1e380d7065e042c0f9804b0056000400f8349060609cc0d58887272a28d405f8281080646fa015c10b0a5200ac02181688097343471a8eb91bf23ac40288e9c808714a421086fb186900ae18681e102e5008e00380231c7600ac12a877b008600c41e38445016e05f40d181ba8057008c1a2824301ae001c01895e512ea38ec28c800f045e0ebc17183c704f6013c069802b0c420bf471781a08057056c2964023801e08bc003825d04a6012c015820d01b60cbc28c83af078e109c03a80b10c420bf49a78e2f027a130420a88b50b82008c05681a11d7a38cc7238eaf1da615cc108836f229106860978d1319f233c468284af1a1104be09f8df508f237c206dc12f1af502c61e38075093a0b8c7c484c506921a448e782d5053a041203acfa1075e0df445f80db034100ae1e384e10842138c03a862105fa4d3c058802b26aa3dc2058c3af06fa02c40d0407589c6108427083c700020d3c19783af05c60c0c03a81b1236645049d193ab1fcd06c67d0837d117e036e06d80b080970974129800f045e001c025813b05c60f1c13d81b105fa06047178169037f0a746fc41b1946606aa09dc001075e0b8c21081ab025e06fc056813b056a45a42e1839883573af475c84031af504ee28c812f0e1204fc0e5835b1bc902b69638eba80eb02b40df88f280973e8428c83af22c64bdc1be88bf1c260764182834f000206ac0e583c70361003e003800f0a5240945a6804b0062041c8bd9039066d012e007810b0a5240945a68139045e0ebc12e82531052446c02581730d2e3e8408583af078e076c20580750276342a0edc529215504ee67c8d0519fa222c68440759c6201d438d870102763a8474e84031ae905ce813834e801f40947d3822f000e003c0b98e3b03b60954901866b0515076e71d803112ea2d3409781db078e09ec63d41db800243aa0b9c13904ba094c0d080c1072610f2060d0bd041605ca025cfa11a1e37ec71b8e491afe3acc108804b01120dbc06041a19f4214649a6916306fa22fc70981d9060a0d3c00081a083b302241be92f7269a3c343b1875d078e1ecc38f880908da4c5a007cfa7000e003c01881bb8d5a43aa007c13904ba094c0078001069210f40d5cfa1269a0df40d0c3af078e109c98b840b0915003e0d08e2f22d2170c1e38d0d1d7237e46be8eb1001e) (q (ReplayFast.packedGroup 6 0x108490c8e05106e1abc1a3811312924bbc09683ef00290036001832f04ba094c12080d7078e004400d907b04920e0400681f102ae4f82006c00d1cdd006e001800704ba094c120801109ae25242fb8015870201a452185970029004621094f9092240cc11c820b09364a5408780a3069e4484a83400f912a3ef4307814a800b13146868d7d1d824a4474e40038476006c00e8011001e000c00383a7218a008c08f8041003e14a4002402380360e9c00e8011001e000c003802302da17dc51b801f09ce576a011c3a7000217dca25801e8037006c001800f023e2eec0a4801d000e165c743833f16fd006e0018011003628dc0cf8ebc8037000400d401d8046003c001801d074e431401a842a8083350c91a8383008a09245a184f708de0eaa01ac209234a4ee41bf81a70aed008e011800f0412007400891a5037241dca52800f003a46940dc86fb266a000c08f800705c6010401a82d925dd00d637d88c30069010637d9335023e53349dc80359e222e0a00ec0030856000c0078011003a0e9c1178303068e09cc98d944b01ee07541ee8eae803b0044003822f0606003c00182e3003a0d341a38bbb13160ad41398a1d1a163aec75e8e3305de144c1ad91010bc650045c0401d800200441178303001e000c1a382730bee345c4668ebe8023000c3dc800f801e0044016801d21d60f0200ec00f002200b400e800306d9004600180cf000e000c00e800f045e004401a83c1074e44f449085df2bb20f0caf7403580220f041d3801f0a52041c0f0830c803f0f0406a95e5078625d2008c2e302920964abc87f70002035c0e6833d130e237c4718b85282616da007c01d0226000c0038041008e004417e800f0dee007c021400f869e094c01a9311160e12e40074011800e0104023800300020d3c12986fb00020e9c862804921de544c9fd8f63021614a400883910ba24ef4b07918080931bec0214047803a000c1718047000228dc0b58df6808f001c00e8041065e0b8c2fb80d703e6029c138804906be4b0c0238dfa80931e643cd8779102e0aa40469372808f030c6784043a18a061c053404180060074aad819f1bf9007600e8043008203f41d34043803a000c020842b06020372020c0030856007400180012aee00ae5dd81490b2e3a1a00ec00302220c0400e83a7003a0bec00180070056431402080430a5243bc34b868b112244dc23b95b48087029c1a48170808317dc0538035898a10a4007402b803a0bec0018007000203ac10585f7204a43140538f290a0657e200ec00308560074001800104ba0c042fb8d171d963a5c2008d82803b0074011c0030855007600180010622006e2fb8d1724de3b2a00cc34f282a1282007ceb91a1a0f0c76040099d5a0fec76540038476008c117800f000601041d7800705c6097400c83d71dde034400e802d003617749fd86450c7e1cc4015842717fa0e5c20b82fd006a09c49c18275001241bc045403583064b2c0eb8b7d245e4bca015c25d005a544c3108041075e135c1048421234a03dc0d280e1005617442ed806a8057111c12e92cb1c523a3200dc25d005a01040688eef000e546400d887716f900761718303056a0074213825702ce3af200cc25d000e47e401882550a3225d471d80192bca0354afa81490b2e1d1413d802b0c4200b40978a30805728cc00083f48047003c0018041040e03ca004d33725e240443799511067e451a001c003001200ac0118003001e082437d8421234a4cd402b402b845e008c00182e306060ad4004801d800210840bf801c8047000c007805d0013109c4ef92ee800b440c01881c916f9000e1e38009045e003c015803500060114124907b1a86420408a951909f2039400281ad20ee07ac0168184800b09dc96e83a907da008a001c035001e0024117802b000611f4a39810b03d24b5c9a7853300f1000e2138005000e262c171814900061bc4021849d107613749788989141e1fc43f682fd18ea35ec75d8ebd1c663a6c6fb9407015203ec3bf8b450b2216c40488da08087000c0e18277065e010c75e91010db1010e978840f202100d60078009045e00ac104842100860b8c0008209234a12d437d8073057204140bf8d111d7a3aac4d0813f235d00ae1d78303056a57ec01a84271466102c0154035860657ec1718001084200d2021c045074500d60a483e501ea3af2004c00f062204e40048148805738cc7258e9a80373a14015849880331324765400f801e0e1c0078113006a006c00c800f029e05541a2869f25dd00d60078113006a003c0748965003600640a7815505f657e4717915b0a060d14814831f02de012c04e4035803600641a2811b24da4bba00dc019001e011412480310036044c08b814f02aa039c02180010069010e022866d14ae534c261401b801e01143368019001e001c08981550622006c3568d2722da44dc0f1821e803700c4171895f14ae23042fb834501ae534c47994ed048612e40c880ff22f2108400d4019801e0064089401d826a344200cc01d001e00640008669029e010c08492ee808704b400ec00f0226003c1248019000219a40a7801d00be00d608491c6803b08bc00c800f008a09241e3801d000219a408b88fb0032000414c9431004735f476183fb1d4d007645d817920ce0b9200cc00f02260d3c007815505f6006407485fd1c5e) (ReplayFast.packedGroup 6 0x497400180070026380cad7932b0d81004e011808f000a003c0a286ed01ae05242d3854d065e16f4661881b170a1fd4a6284de801f008c0018005001e0e9c862824921220902007c023000a0094001800f00020d64009400f800a052406b85a70006090410e80070046407c04780f9002e0074abc87f70e6e0f8c81782710702090c2ee826b0ed21de41578edf001e0bcca62401780460014003800301ae1bb41978017070244f4414825d0482023c2fb889115f2086c11687ad02661b040074027800a10aa007c1491dbe003c12d8998801f052476f82f3001d008e001815e804305242d38cc321be2e1200fccff02ea399a00ec6ed1d0a3994740862f002d006e10588371fc9004ea258012802f05245c3832d1331005600e8e648027090490c933920aa00469378e74801f096c4c340099ce61ed40ff4003924608f40014005801208fc00240098026003c0048005155a002c00a806f046603a4008825502464dea008c00700260014004856b155a29bc007800b002a00444fa806f01d215a42b182651a86071a00ac0050016003c0048028802700240078005203e057c5378aad001601bc07485690466004400980c922861202009c0050ad64152007c015000a004c12e8a6f155a003a00acaad000a29bc004825d046602bc2b580d7029241541ac822b00fe063a009c005001215ac5378aad04ba02bca7c89491b5d002611e800580122ab40018013002a00e40408231000a009c0494005802a2ab400180390012001c1188005005a004c032801d054237f400d801f1bde10046ac80170125007e328802d1049006e0038aad0006005401c8005001208c400e82a11bfa194403285d100f6026c016801b14ae37bc01d84011ab100767408ded1d0a12641d08e2c80372ab400180090ca2001401694be802b00245568005005a000c0098241002a194400d8d432a2648d4116861302c6011405a81d2803700540098112802f05445be4015800e2ab40028003005201942e8824101ae002401680130c42026c4a48947002e00545029187297e0f5c8328353194a486200bc949075e39946808e85093200c441a83d70f561e9490c878710120ad417c80870ab500569a4833f067a2722009c00900262ab400180ef0ca206a404d8005010612440c5811d24324184940832b04aa43ac0e84013955a000ca7c4009802a004c06b8aad000600241ce8005002e029405a80b3000e27d49f181f1012a10e405f801b003a262c6cb81610389007610484210365006e114807b0481005e00a801301ae2ab40018009073a00141328243002e262c09b800727c607c46cb85a7203a03c43b690090fea1ca4408872d0e3216f42dd81430c5e074433e8a46802f2ab400282650486005400980d7000600241ce84212272001c9f181f107f24074a21900907b620441078517173d004e55680030072004c1158e6f000a39940038009002a0e7406b8aad084e05841cb827b07ae3eb483d829a80272ab40018e6f0072002400a839d000a108400b80a50482035c02d857b1292004a00bcaad00060054002826522720b1c2424015955a0024001801510ca00e200acaad000e00240f980030482035c10e8015049a4f8a00acaad000600140048113014237aa006c00711820ba44544009802a0014001867b001a53e477c80070106090482a83d7092253e433d83b503a20a8c00d80091a4e06d400b8fd680131ab46c182050011006e00d88c0802b001400194f920f60ffc003400d8006003401c815f002339d40958e66801b000c01c815f0492000c7398e750a2600e41e3801f20f60e02002c003000a00e400680d7010608c4328825d00ce0f4400880150ee221ec076924d068e03bc262812c802b4bec4ff885f017e406424e812c80230014001800d00723ef40418092801b097400280030072019c197808313ba035c00a800100220f4400681b702590036118887f0019004619780670072020c0088015a7c202fc07181f0802300840ac400d869e216416d86cf0e5d001600280030382094c12e8001065e03bc00a8241043a035c00881f127c227ac00685a7017e0af49ca4011875e39d471f8d6f042602242008e67078e044c67f8e69009a0dac6b7802f1cde25246f580110066086c7274015800600141a481c104ba090400a83d7037a0a2200ac24102be03bc00a821b0d2e1b6c80b401582be09241e3946501de001c00081f9006e31ec066400fa0ee04b2002c003000a0974007824107ae04340de8426801f000c002825d000e003c06b865120f60f1c2e486510a520c44310832f1292251c00e9103002a501c080401d9292251c7d083c7065e005475d8d0b108e3a6a00ad2f106ba4cda007c6510a52003a006c1f1024e4f82002c00d04ba001c1978003000a035c00e85f7048208741c08015015e07c49f089eb05e24e5412d401d8006001412083d72432018c00686fd02be08e480f834f02524ca4397834b039e371a002c3c7001a0974003832f00060014120821d01ae00742fb82490a320e0400a801f03e227d49f089eb05e2096c8ac8262803f33fc7398e6f1cd211e4736401d865e252400a801b8bee0e0200ac947017e28fc5219599142d001609c815f047217dc12485190702001424e8168802333fc7398e6f1ade39dc84a8e68801b000c003825d0482135c00683d71412))) (q (ReplayFast.packedGroup 4 0x10440308147002a3094977400b80160014012802700061bec123825101364f5c2b394e902ee13c4208825303ed004e0128067047e0024745805900264f744fa81bd0e79005690992ee80271bec438400f84824864862400d80060014007806d001e0014009800d000e00943f38015005a55e40154015801e000c11580d7002600340028025065e005407781210a9a1274010401584a60cbc007800d169a03e4001822b203e1f9c04d80d70026001c002872f04e200547e2854d04660084a42849d003100560a485a70bba0474158821d0eee1de48048799106642944c3400f802600340038003000a08c411f807d001e5214013800104164f4c02e815d0136194441895790fc20052009c00d0006001401386fb041609440cc83111d1608fc8e0400f801a00146f1803c801b00340028007004e000402e9579001e08c411f8003002e399400a801320a9005e007807d00ee009c02e820b0002019c0028025000609741a7817b017220c438390550131004e02e8c8d20ad0036007823f00ce000c06b8013004e0004105805d07be20c40048707001a4c848be8b5f0b4e02fc372832d27ce07d47e38b9480270014007808f029a054c03e823f289602ac745400f801e29bc00991c1000a000c80f801b0855004e002800300da003c00282330016) (q (ReplayFast.packedGroup 3 0x2468e80108013001401280270002001c0068003048e27dc0084007804e035c0068003000a002c5378007001e002486282412122092408581410f4e11cc1e180131ce50026002800b2896000c00680270002002c002800f046229bc0338009002e005401440178a52031a00ac00d000a4944118800b262a000c0138007001e29bc033800913ea04c401f8f73050e0a4402a80530792009412e911b068e013c1c081410176021427183b709a235d40c68df0801f29bc123865123ae003a009c47303e24f8c05d855306ba01c450b400b804e00340018005000e009400983a72382007c0c9800b13ea129439e83ab0832) (ReplayFast.packedGroup 0 0x68003000a009c0008007004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34779 : (runProg 6 (evenMask 217) (s34779,get4 s34779 0) p34779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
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
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h38 h42 h82 h84 h86 h88 h90 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3771,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),Z4989,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1943 38),Z5865,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z3024 63),Z7095,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u84 Z183 84),Z4116,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1261,(R Z5143 u96 96),Z1261,Z1261⟩,⟨Z2318,(R (R Z6223 u18 18) u82 82),Z2318,Z2318⟩,⟨Z3199,(R (R (R Z7243 u18 18) u82 82) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4562 u42 42) u106 106),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u84 Z1440 84),(R (R (R Z5525 u42 42) u90 90) u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2530 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z7643,Z3318,Z3318⟩⟩,⟨⟨Z669,(R Z4843 u72 72),Z669,Z669⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5711 u96 96),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2738 113),(R (R Z6915 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3577,Z7806,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3843,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z5019,Z935,Z935⟩,⟨(R u104 Z2061 104),(R Z6011 u108 108),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3071,(R Z7158 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z239 65),Z4186,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1300,(R (R Z5176 u42 42) u106 106),Z1300,Z1300⟩,⟨Z2351,Z6463,Z2351,Z2351⟩,⟨Z3222,(R (R Z7263 u18 18) u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4668 u42 42) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1491,(R (R (R Z5559 u42 42) u90 90) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2569 113),(R Z6824 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,Z7688,Z3359,Z3359⟩⟩,⟨⟨Z703,(R (R (R Z4884 u42 42) u72 72) u106 106),Z703,Z703⟩,⟨Z1808,(R (R Z5747 u96 96) u120 120),Z1808,Z1808⟩,⟨(R u63 Z2808 63),Z6986,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5053,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z2133 u106 106),Z6131,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3106,(R (R Z7191 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z309 15),Z4422,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1361,(R (R Z5432 u87 87) u96 96),Z1361,Z1361⟩,⟨(R Z2398 u102 102),Z6619,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3242 63),(R (R Z7287 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z581,(R (R Z4737 u72 72) u90 90),Z581,Z581⟩,⟨Z1516,Z5593,Z1516,Z1516⟩,⟨(R u113 Z2632 113),(R Z6858 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3456,(R Z7724 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z721,(R (R Z4914 u42 42) u106 106),Z721,Z721⟩,⟨Z1834,Z5777,Z1834,Z1834⟩,⟨Z2912,Z7007,Z2912,Z2912⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4022 u42 42) u72 72) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5109 u90 90),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2241,(R (R Z6191 u18 18) u82 82),Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R (R Z7225 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4514 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1393,(R Z5495 u87 87),Z1393,Z1393⟩,⟨(R u104 Z2494 104),Z6722,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3264,Z7588,Z3264,Z3264⟩⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4799 u72 72) u87 87) u90 90),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1628 u24 24),Z5648,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2682 84),Z6895,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3522,Z7747,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4968 u90 90) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,(R (R Z5843 u42 42) u106 106),Z1911,Z1911⟩,⟨Z2972,Z7035,Z2972,Z2972⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3794,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z788 79),Z5001,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5872 u120 120),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u63 Z3035 63),Z7107,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4144,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1280,(R Z5147 u96 96),Z1280,Z1280⟩,⟨Z2328,(R (R Z6227 u18 18) u82 82),Z2328,Z2328⟩,⟨Z3209,(R (R Z7247 u18 18) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R Z485 u42 42),Z4630,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1455,(R (R Z5532 u90 90) u96 96),Z1455,Z1455⟩,⟨(R u113 Z2536 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,Z7649,Z3323,Z3323⟩⟩,⟨⟨Z682,(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),Z682,Z682⟩,⟨Z1765,(R Z5716 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2745 113),Z6967,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3589,Z7812,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z951 84),(R (R Z5037 u42 42) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z6023,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨Z3085,(R (R Z7173 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u38 Z251 38),(R (R (R Z4344 u42 42) u87 87) u106 106),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1309 u18 18),Z5188,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2358,Z6559,Z2358,Z2358⟩,⟨Z3226,(R (R Z7269 u18 18) u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z544 79),Z4694,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1496,(R (R (R Z5567 u42 42) u90 90) u106 106),Z1496,Z1496⟩,⟨(R u113 Z2575 113),(R Z6834 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3397,Z7693,Z3397,Z3397⟩⟩,⟨⟨Z708,(R (R (R Z4888 u42 42) u72 72) u106 106),Z708,Z708⟩,⟨Z1814,(R (R Z5751 u96 96) u120 120),Z1814,Z1814⟩,⟨(R u63 Z2826 63),Z6992,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3639⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨(R Z1048 u22 22),(R (R Z5088 u87 87) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2191,(R Z6151 u108 108),Z2191,Z2191⟩,⟨Z3115,(R (R Z7199 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z344 79),(R Z4458 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,(R (R (R Z5447 u42 42) u87 87) u106 106),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6663,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z588,(R Z4745 u72 72),Z588,Z588⟩,⟨(R u86 Z1535 86),(R Z5604 u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2636 113),(R Z6869 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3463,Z7729,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z728 15),Z4920,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1848,(R (R Z5817 u42 42) u106 106),Z1848,Z1848⟩,⟨(R u49 Z2932 49),Z7013,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3688⟩⟩,⟨⟨⟨Z146,(R Z4034 u72 72),Z146,Z146⟩,⟨Z1142,(R Z5116 u96 96),Z1142,Z1142⟩,⟨Z2250,(R (R Z6198 u18 18) u82 82),Z2250,Z2250⟩,⟨(R u127 Z3162 127),(R (R Z7229 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4526 u42 42) u96 96) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,(R Z5509 u90 90),Z1398,Z1398⟩,⟨(R u49 Z2510 49),Z6727,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),Z7609,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4815 u72 72) u90 90) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5659 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2689 84),(R (R Z6901 u18 18) u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3539,(R Z7761 u108 108),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z751 79),(R Z4974 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1919 u102 102),(R (R (R Z5847 u42 42) u106 106) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2986 u42 42),(R (R Z7040 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5007 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2004 104),(R (R Z5963 u18 18) u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3050 127),Z7127,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4162 u42 42) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1286 u90 90),Z5155,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2339,Z6255,Z2339,Z2339⟩,⟨Z3213,(R (R Z7253 u18 18) u82 82),Z3213,Z3213⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4652 u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1469,(R (R Z5538 u90 90) u96 96),Z1469,Z1469⟩,⟨Z2541,(R (R Z6762 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3327,Z7657,Z3327,Z3327⟩⟩,⟨⟨Z691,(R (R Z4858 u72 72) u96 96),Z691,Z691⟩,⟨Z1788,(R (R (R Z5734 u42 42) u96 96) u106 106),Z1788,Z1788⟩,⟨(R u38 Z2756 38),(R Z6977 u108 108),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3602,(R Z7834 u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5041 u42 42) u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2105 u42 42),Z6066,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3092,(R (R Z7179 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4378 u90 90) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1313 u18 18),(R (R Z5419 u87 87) u90 90),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u38 Z2368 38),(R Z6583 u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3232 63),(R (R Z7279 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4706,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1501,(R (R (R Z5571 u42 42) u90 90) u106 106),Z1501,Z1501⟩,⟨(R u49 Z2598 49),(R Z6843 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,Z7697,Z3418,Z3418⟩⟩,⟨⟨Z713,(R Z4893 u72 72),Z713,Z713⟩,⟨Z1820,(R (R Z5768 u42 42) u106 106),Z1820,Z1820⟩,⟨Z2860,Z6997,Z2860,Z2860⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3955,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1075 u87 87),(R (R (R Z5095 u42 42) u87 87) u106 106),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2215,(R (R Z6170 u18 18) u82 82),Z2215,Z2215⟩,⟨(R Z3121 u108 108),(R (R Z7216 u18 18) u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4470 u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1381,(R (R (R Z5466 u42 42) u87 87) u106 106),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6683 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7365 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z599,(R Z4750 u72 72),Z599,Z599⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5610 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,Z6879,Z2658,Z2658⟩,⟨Z3498,Z7737,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z735 15),(R Z4956 u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1857 104),(R (R Z5821 u42 42) u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2947 113),Z7025,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3703⟩⟩,⟨⟨⟨Z159,Z4072,Z159,Z159⟩,⟨Z1235,Z5128,Z1235,Z1235⟩,⟨Z2260,(R (R Z6210 u18 18) u82 82),Z2260,Z2260⟩,⟨(R u127 Z3166 127),(R (R Z7234 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4538 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1406,(R Z5515 u90 90),Z1406,Z1406⟩,⟨(R u49 Z2519 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3272 63),Z7627,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4820 u72 72) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5671,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R (R Z6906 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3555,Z7766,Z3555,Z3555⟩⟩,⟨⟨Z758,(R Z4978 u90 90),Z758,Z758⟩,⟨(R u38 Z1929 38),(R (R (R Z5851 u42 42) u106 106) u120 120),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z3002,(R (R Z7044 u18 18) u82 82),Z3002,Z3002⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5011 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2010 104),Z5991,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3061 127),Z7135,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4173,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1292,(R (R Z5172 u42 42) u106 106),Z1292,Z1292⟩,⟨Z2345,(R Z6330 u108 108),Z2345,Z2345⟩,⟨Z3217,(R (R Z7257 u18 18) u82 82),Z3217,Z3217⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4660 u42 42) u106 106),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1479,(R (R (R Z5544 u42 42) u90 90) u106 106),Z1479,Z1479⟩,⟨(R u49 Z2546 49),(R Z6813 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3341,(R Z7679 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z695,(R Z4866 u72 72),Z695,Z695⟩,⟨Z1797,(R Z5741 u96 96),Z1797,Z1797⟩,⟨(R u86 Z2788 86),Z6981,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3616,(R Z7847 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1006 84),Z5046,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2122,(R Z6082 u108 108),Z2122,Z2122⟩,⟨Z3096,(R (R Z7186 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨Z300,(R (R (R Z4396 u42 42) u90 90) u106 106),Z300,Z300⟩,⟨Z1349,(R (R (R (R Z5424 u42 42) u87 87) u90 90) u106 106),Z1349,Z1349⟩,⟨Z2390,Z6607,Z2390,Z2390⟩,⟨(R u63 Z3237 63),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z565,(R Z4726 u120 120),Z565,Z565⟩,⟨Z1507,(R (R Z5581 u90 90) u120 120),Z1507,Z1507⟩,⟨(R u113 Z2621 113),Z6850,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,(R Z7707 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z717,(R Z4900 u72 72),Z717,Z717⟩,⟨Z1827,(R (R Z5772 u42 42) u106 106),Z1827,Z1827⟩,⟨(R (R Z2882 u24 24) u40 40),Z7001,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3998 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1111 86),(R (R Z5104 u90 90) u96 96),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2236 u108 108),(R (R Z6182 u18 18) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z7221 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,(R Z4502 u120 120),Z406,Z406⟩,⟨Z1388,(R (R (R Z5490 u42 42) u87 87) u106 106),Z1388,Z1388⟩,⟨(R Z2475 u40 40),Z6713,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3259 127),Z7567,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z612,(R Z4758 u72 72),Z612,Z612⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5634 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2671 u20 20),(R (R Z6884 u18 18) u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3506,(R Z7743 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4963 u87 87) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R (R Z5839 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2956 113),(R Z7030 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3719⟩⟩,⟨⟨⟨Z176,Z4102,Z176,Z176⟩,⟨Z1241,Z5137,Z1241,Z1241⟩,⟨(R Z2264 u42 42),(R (R (R Z6215 u18 18) u82 82) u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3194,(R (R Z7238 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z459,(R Z4548 u96 96),Z459,Z459⟩,⟨(R Z1419 u20 20),(R Z5519 u90 90),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u113 Z2526 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),(R Z7638 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4827 u72 72) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,(R (R (R Z5690 u42 42) u106 106) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2727 113),(R (R Z6911 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3566,Z7784,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4984 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1933 38),Z5858,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7049 u18 18) u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),Z4990,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1944 38),Z5868,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z3025 63),Z7096,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u84 Z187 84),Z4118,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1273,(R Z5144 u96 96),Z1273,Z1273⟩,⟨Z2319,(R (R Z6224 u18 18) u82 82),Z2319,Z2319⟩,⟨Z3200,(R (R Z7244 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4564 u42 42) u106 106),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5528 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,Z7644,Z3319,Z3319⟩⟩,⟨⟨Z671,(R Z4845 u72 72),Z671,Z671⟩,⟨(R Z1761 u102 102),(R Z5712 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2739 113),(R (R Z6916 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3578,(R Z7808 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R (R Z5029 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),Z6015,(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨Z3073,Z7161,Z3073,Z3073⟩⟩,⟨⟨Z244,(R Z4320 u87 87),Z244,Z244⟩,⟨Z1301,(R (R Z5177 u42 42) u106 106),Z1301,Z1301⟩,⟨Z2352,Z6503,Z2352,Z2352⟩,⟨Z3223,(R (R Z7264 u18 18) u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4672 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R (R Z5563 u90 90) u120 120),Z1492,Z1492⟩,⟨(R u113 Z2570 113),Z6826,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,Z7689,Z3392,Z3392⟩⟩,⟨⟨Z704,(R (R (R Z4885 u42 42) u72 72) u106 106),Z704,Z704⟩,⟨Z1809,(R Z5748 u96 96),Z1809,Z1809⟩,⟨(R u63 Z2811 63),(R Z6987 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5054 u120 120),Z1023,Z1023⟩,⟨(R Z2134 u106 106),Z6135,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3108,(R (R Z7192 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z317 15),(R Z4426 u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1364,(R (R (R Z5436 u42 42) u87 87) u106 106),Z1364,Z1364⟩,⟨(R (R Z2399 u102 102) u106 106),Z6622,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3244 63),(R (R Z7288 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z585,(R (R Z4740 u72 72) u96 96),Z585,Z585⟩,⟨Z1519,(R Z5598 u96 96),Z1519,Z1519⟩,⟨(R u113 Z2633 113),Z6859,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3458,(R Z7725 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z722,Z4917,Z722,Z722⟩,⟨Z1838,Z5779,Z1838,Z1838⟩,⟨(R u49 Z2920 49),Z7010,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4024 u42 42) u72 72) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1122 86),(R Z5111 u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2247,(R (R Z6194 u18 18) u82 82),Z2247,Z2247⟩,⟨(R u127 Z3152 127),(R (R Z7226 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4515 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R Z5497 u87 87),Z1394,Z1394⟩,⟨(R u104 Z2495 104),Z6723,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3265 63),(R Z7592 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z617 u108 108),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1629,(R Z5650 u120 120),Z1629,Z1629⟩,⟨(R u84 Z2683 84),(R Z6896 u108 108),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3524,Z7757,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z748 79),(R Z4969 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1912,(R (R (R Z5844 u42 42) u106 106) u120 120),Z1912,Z1912⟩,⟨Z2978,Z7036,Z2978,Z2978⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z791 79),(R Z5002 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1977,Z5954,Z1977,Z1977⟩,⟨(R u63 Z3037 63),(R Z7113 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4146 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1282 u90 90),(R (R Z5150 u42 42) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2329,(R (R Z6228 u18 18) u82 82),Z2329,Z2329⟩,⟨Z3210,(R (R Z7248 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨Z486,(R Z4638 u120 120),Z486,Z486⟩,⟨Z1464,(R (R Z5534 u90 90) u96 96),Z1464,Z1464⟩,⟨(R u113 Z2537 113),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,Z7650,Z3324,Z3324⟩⟩,⟨⟨Z688,(R (R Z4855 u72 72) u96 96),Z688,Z688⟩,⟨Z1770,(R (R (R Z5725 u42 42) u96 96) u106 106),Z1770,Z1770⟩,⟨Z2750,Z6971,Z2750,Z2750⟩,⟨Z3591,Z7813,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z952 84),(R (R Z5038 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),Z6030,(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨Z3086,(R (R Z7176 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u38 Z256 38),(R Z4364 u87 87),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1310 u18 18),(R Z5191 u120 120),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u38 Z2362 38),Z6563,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3227,(R (R Z7270 u18 18) u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z545 79),(R Z4698 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1497,(R (R (R Z5568 u42 42) u90 90) u106 106),Z1497,Z1497⟩,⟨(R Z2593 u82 82),Z6836,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3399,Z7694,Z3399,Z3399⟩⟩,⟨⟨Z709,(R Z4889 u72 72),Z709,Z709⟩,⟨Z1815,(R Z5752 u96 96),Z1815,Z1815⟩,⟨(R u127 Z2846 127),Z6993,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1057 86),(R (R Z5091 u87 87) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2211,Z6155,Z2211,Z2211⟩,⟨(R Z3118 u108 108),(R (R Z7200 u18 18) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4462,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1371,(R (R Z5454 u87 87) u96 96),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6667,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7292 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z590,(R Z4747 u72 72),Z590,Z590⟩,⟨Z1536,(R (R Z5605 u96 96) u120 120),Z1536,Z1536⟩,⟨Z2645,Z6871,Z2645,Z2645⟩,⟨Z3464,Z7731,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4952 u87 87) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1850 104),(R (R Z5818 u42 42) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2940 113),Z7014,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3697⟩⟩,⟨⟨⟨Z150,(R (R Z4038 u72 72) u120 120),Z150,Z150⟩,⟨(R Z1151 u24 24),(R (R Z5120 u42 42) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2251,(R (R Z6199 u18 18) u82 82),Z2251,Z2251⟩,⟨(R u127 Z3163 127),(R (R Z7230 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4527 u42 42) u96 96) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,(R (R Z5510 u90 90) u96 96),Z1400,Z1400⟩,⟨(R u49 Z2511 49),Z6728,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),Z7619,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4816 u72 72) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5660 u96 96) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2693 84),(R (R Z6902 u18 18) u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3540,(R Z7762 u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z752 79),(R Z4975 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1920 u102 102),(R (R Z5848 u42 42) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2989 u42 42),(R (R Z7041 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5008 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2006 104),Z5967,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3051 127),Z7129,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4163 u42 42) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1287,Z5156,Z1287,Z1287⟩,⟨Z2342,(R Z6275 u108 108),Z2342,Z2342⟩,⟨Z3214,(R (R Z7254 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4656 u42 42) u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1470,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1470,Z1470⟩,⟨(R u49 Z2542 49),(R (R Z6763 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,Z7663,Z3328,Z3328⟩⟩,⟨⟨Z692,(R (R (R Z4861 u42 42) u72 72) u106 106),Z692,Z692⟩,⟨Z1789,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),Z1789,Z1789⟩,⟨Z2764,Z6978,Z2764,Z2764⟩,⟨Z3613,Z7840,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5043,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2107 u42 42),Z6069,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3093,(R (R (R Z7183 u18 18) u82 82) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z4393 u42 42) u90 90) u106 106),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1314 u18 18),(R (R (R Z5420 u87 87) u90 90) u96 96),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2377,Z6587,Z2377,Z2377⟩,⟨(R u63 Z3233 63),(R (R Z7280 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4710 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1503,(R Z5573 u90 90),Z1503,Z1503⟩,⟨(R u49 Z2606 49),Z6844,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3420,(R Z7700 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z714,(R Z4894 u72 72),Z714,Z714⟩,⟨Z1821,(R (R Z5769 u42 42) u106 106),Z1821,Z1821⟩,⟨Z2870,Z6998,Z2870,Z2870⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3974 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5101 u87 87),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2229,(R (R Z6174 u18 18) u82 82),Z2229,Z2229⟩,⟨(R Z3122 u108 108),(R (R Z7217 u18 18) u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4482,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1382,(R (R (R Z5481 u42 42) u87 87) u106 106),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6691,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7389 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z602,(R (R Z4754 u72 72) u90 90),Z602,Z602⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5615,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2664,Z6881,Z2664,Z2664⟩,⟨Z3500,Z7738,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4959 u42 42) u87 87) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1860,(R (R Z5822 u42 42) u106 106),Z1860,Z1860⟩,⟨(R u113 Z2952 113),(R Z7027 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3704⟩⟩,⟨⟨⟨Z163,(R Z4078 u96 96),Z163,Z163⟩,⟨Z1236,(R (R Z5131 u42 42) u106 106),Z1236,Z1236⟩,⟨Z2261,(R (R Z6211 u18 18) u82 82),Z2261,Z2261⟩,⟨Z3175,(R (R Z7235 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4542 u96 96) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1407,(R Z5516 u90 90),Z1407,Z1407⟩,⟨(R u49 Z2522 49),Z6737,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3273 63),Z7629,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4821 u72 72) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5687 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z6907 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3557,Z7768,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z759 15),Z4979,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1930 38),(R (R Z5852 u42 42) u106 106),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z3012 u106 106),(R (R Z7045 u18 18) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5014 u42 42) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2013 104),Z5995,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3062 127),Z7146,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4174,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1294,(R (R Z5173 u42 42) u106 106),Z1294,Z1294⟩,⟨Z2347,Z6419,Z2347,Z2347⟩,⟨Z3219,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3219,Z3219⟩⟩,⟨⟨Z512,(R (R (R Z4662 u42 42) u106 106) u120 120),Z512,Z512⟩,⟨Z1480,(R Z5547 u90 90),Z1480,Z1480⟩,⟨(R u49 Z2547 49),Z6818,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R Z7680 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z696,(R Z4867 u72 72),Z696,Z696⟩,⟨Z1798,(R (R Z5744 u96 96) u120 120),Z1798,Z1798⟩,⟨(R u86 Z2797 86),Z6982,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3617,Z7849,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5050,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2128,Z6094,Z2128,Z2128⟩,⟨Z3097,(R (R Z7187 u18 18) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z302 15),(R Z4398 u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1350,(R (R Z5427 u87 87) u90 90),Z1350,Z1350⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6611 u108 108),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3238 63),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z567,Z4730,Z567,Z567⟩,⟨Z1510,(R Z5583 u90 90),Z1510,Z1510⟩,⟨(R u113 Z2622 113),(R Z6851 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,Z7710,Z3452,Z3452⟩⟩,⟨⟨Z718,(R Z4907 u90 90),Z718,Z718⟩,⟨Z1828,(R (R Z5773 u42 42) u106 106),Z1828,Z1828⟩,⟨(R (R Z2883 u24 24) u40 40),Z7003,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4002 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1112 86),(R Z5105 u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2237 u108 108),(R (R Z6186 u18 18) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4506,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),Z1389,Z1389⟩,⟨Z2477,(R (R Z6714 u18 18) u82 82),Z2477,Z2477⟩,⟨(R u127 Z3260 127),(R Z7573 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z613 u108 108),(R (R (R Z4761 u42 42) u72 72) u106 106),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5635 u42 42) u106 106) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2672 u20 20),Z6889,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3517,Z7744,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z743 79),(R Z4964 u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1873 38),(R (R (R Z5840 u42 42) u106 106) u120 120),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2958 113),Z7031,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4108,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1245,(R Z5138 u96 96),Z1245,Z1245⟩,⟨(R Z2265 u42 42),(R (R Z6218 u18 18) u82 82),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3195,(R (R Z7239 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨Z462,(R Z4550 u96 96),Z462,Z462⟩,⟨(R u84 Z1428 84),(R Z5520 u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2527 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),Z7640,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1736 u42 42),(R (R Z5691 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2731 113),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3572,(R Z7788 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z763 15),Z4985,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1934 38),Z5859,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7050 u18 18) u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R Z4991 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5869 u120 120),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u63 Z3030 63),Z7098,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4134 u90 90),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1274,(R (R Z5145 u96 96) u120 120),Z1274,Z1274⟩,⟨Z2326,(R (R Z6225 u18 18) u82 82),Z2326,Z2326⟩,⟨Z3201,(R (R Z7245 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R Z483 u42 42),(R Z4578 u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1447,(R (R Z5529 u90 90) u120 120),Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R Z7647 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z676,(R Z4847 u72 72),Z676,Z676⟩,⟨(R Z1762 u106 106),(R Z5713 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2743 113),(R Z6927 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,(R Z7810 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),Z5034,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),Z6018,(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨Z3079,(R Z7164 u108 108),Z3079,Z3079⟩⟩,⟨⟨Z247,(R Z4330 u87 87),Z247,Z247⟩,⟨Z1304,Z5178,Z1304,Z1304⟩,⟨(R u38 Z2356 38),Z6531,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3224,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z539 79),Z4674,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1494,(R Z5565 u90 90),Z1494,Z1494⟩,⟨(R u113 Z2572 113),Z6829,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3394,Z7691,Z3394,Z3394⟩⟩,⟨⟨Z706,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z706,Z706⟩,⟨Z1812,(R Z5749 u96 96),Z1812,Z1812⟩,⟨(R u63 Z2814 63),Z6988,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1044 u22 22),(R Z5055 u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2135,Z6139,Z2135,Z2135⟩,⟨Z3110,(R (R Z7193 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z320 15),(R Z4428 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R Z5441 u87 87),Z1366,Z1366⟩,⟨(R (R Z2400 u102 102) u106 106),Z6623,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3247 63),(R (R Z7289 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z586,(R Z4741 u72 72),Z586,Z586⟩,⟨(R Z1525 u22 22),(R (R (R Z5601 u42 42) u96 96) u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2634 113),Z6860,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,(R Z7726 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z723,(R Z4918 u120 120),Z723,Z723⟩,⟨(R Z1841 u40 40),Z5784,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u49 Z2921 49),(R Z7011 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3684⟩⟩,⟨⟨⟨Z139,(R Z4026 u72 72),Z139,Z139⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5112 u90 90) u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2248,(R (R Z6195 u18 18) u82 82),Z2248,Z2248⟩,⟨(R u127 Z3153 127),(R (R Z7227 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4522 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,(R Z5504 u87 87),Z1395,Z1395⟩,⟨(R Z2503 u108 108),Z6725,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3266 63),(R Z7600 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,(R (R Z4813 u72 72) u90 90),Z618,Z618⟩,⟨(R Z1630 u24 24),(R Z5653 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2687,Z6897,Z2687,Z2687⟩,⟨Z3525,(R Z7759 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4972 u42 42) u90 90) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1913,(R (R Z5845 u42 42) u106 106),Z1913,Z1913⟩,⟨Z2980,(R (R Z7037 u18 18) u82 82),Z2980,Z2980⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z5004 u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R Z2001 u40 40),Z5959,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3045 127),Z7117,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4158,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1283 u90 90),Z5152,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2330,(R (R Z6230 u18 18) u82 82),Z2330,Z2330⟩,⟨Z3211,(R (R Z7249 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z496,Z4644,Z496,Z496⟩,⟨Z1465,(R (R (R (R Z5535 u42 42) u90 90) u96 96) u106 106),Z1465,Z1465⟩,⟨(R u113 Z2538 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,Z7651,Z3325,Z3325⟩⟩,⟨⟨Z689,(R (R (R Z4856 u72 72) u96 96) u120 120),Z689,Z689⟩,⟨Z1786,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1786,Z1786⟩,⟨Z2753,Z6972,Z2753,Z2753⟩,⟨Z3593,Z7815,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R Z969 u87 87),(R (R (R Z5039 u42 42) u106 106) u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2083,(R (R Z6034 u18 18) u82 82),Z2083,Z2083⟩,⟨Z3087,(R (R Z7177 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨Z258,(R Z4370 u90 90),Z258,Z258⟩,⟨Z1311,Z5192,Z1311,Z1311⟩,⟨(R u38 Z2363 38),Z6571,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3228,(R (R Z7271 u18 18) u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z550 79),Z4702,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,(R (R (R (R Z5569 u42 42) u90 90) u106 106) u120 120),Z1499,Z1499⟩,⟨(R u49 Z2595 49),Z6839,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3412,Z7695,Z3412,Z3412⟩⟩,⟨⟨Z710,(R Z4890 u72 72),Z710,Z710⟩,⟨Z1817,(R (R Z5761 u42 42) u106 106),Z1817,Z1817⟩,⟨(R u127 Z2849 127),Z6995,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3931 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1058 86),(R Z5092 u87 87),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2212,Z6159,Z2212,Z2212⟩,⟨Z3119,(R (R Z7201 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨(R Z374 u24 24),Z4464,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1376,(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6675 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z7332,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z593,(R (R Z4748 u72 72) u120 120),Z593,Z593⟩,⟨(R u86 Z1546 86),(R Z5606 u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2647,(R Z6875 u108 108),Z2647,Z2647⟩,⟨Z3465,Z7733,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z732 15),(R Z4953 u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1851 104),(R (R Z5819 u42 42) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2943 113),Z7015,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3699⟩⟩,⟨⟨⟨Z152,(R Z4042 u72 72),Z152,Z152⟩,⟨(R Z1153 u24 24),Z5126,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2252,(R (R Z6202 u18 18) u82 82),Z2252,Z2252⟩,⟨(R u127 Z3164 127),(R (R Z7232 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4528 u42 42) u96 96) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R Z5511 u90 90),Z1401,Z1401⟩,⟨(R u49 Z2514 49),Z6729,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),Z7620,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4818 u72 72) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5665 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2694 u120 120),(R (R Z6904 u18 18) u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3542,Z7763,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4976 u90 90) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1922 u102 102),(R (R Z5849 u42 42) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2990 u42 42),(R (R Z7042 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5009 u96 96) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2007 104),Z5970,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3056 127),(R Z7132 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4164 u42 42) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1289,(R (R Z5165 u42 42) u106 106),Z1289,Z1289⟩,⟨Z2343,Z6319,Z2343,Z2343⟩,⟨Z3215,(R (R Z7255 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4657 u42 42) u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1471,(R (R Z5540 u90 90) u96 96),Z1471,Z1471⟩,⟨(R u49 Z2543 49),Z6808,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3331,Z7665,Z3331,Z3331⟩⟩,⟨⟨Z693,(R Z4863 u72 72),Z693,Z693⟩,⟨Z1791,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1791,Z1791⟩,⟨(R u38 Z2765 38),Z6979,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3614,(R Z7844 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1004 84),(R Z5044 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2108 u42 42),Z6070,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3094,(R (R Z7184 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4394 u42 42) u90 90) u106 106),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1341,(R (R Z5421 u87 87) u90 90),Z1341,Z1341⟩,⟨Z2378,Z6591,Z2378,Z2378⟩,⟨(R u63 Z3234 63),(R (R Z7281 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4718,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1504,(R Z5576 u90 90),Z1504,Z1504⟩,⟨(R u49 Z2609 49),Z6845,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3434,Z7702,Z3434,Z3434⟩⟩,⟨⟨Z715,(R Z4897 u72 72),Z715,Z715⟩,⟨Z1822,(R (R Z5770 u42 42) u106 106),Z1822,Z1822⟩,⟨(R Z2880 u40 40),Z6999,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3978 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5102 u90 90),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2230,(R (R Z6175 u18 18) u82 82),Z2230,Z2230⟩,⟨(R Z3123 u108 108),(R (R Z7218 u18 18) u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4486 u42 42) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1383,(R (R (R Z5488 u42 42) u87 87) u106 106),Z1383,Z1383⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6695,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),Z7423,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z603,(R Z4756 u72 72),Z603,Z603⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5632 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2668,Z6882,Z2668,Z2668⟩,⟨Z3501,Z7739,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z738 15),(R Z4960 u87 87),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 Z1863 104),Z5823,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2953 113),(R Z7028 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3706⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4080 u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1238,Z5134,Z1238,Z1238⟩,⟨Z2262,(R (R (R Z6213 u18 18) u82 82) u108 108),Z2262,Z2262⟩,⟨Z3177,(R (R Z7236 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z452 65),(R Z4546 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,(R Z5517 u90 90),Z1410,Z1410⟩,⟨(R u49 Z2524 49),Z6738,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),Z7633,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4822 u72 72) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5688 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2713 49),(R (R Z6908 u18 18) u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3560,Z7774,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z760 15),(R Z4980 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1931 38),Z5853,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z3013 u90 90),(R (R Z7047 u18 18) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z5015,Z917,Z917⟩,⟨Z2016,Z5999,Z2016,Z2016⟩,⟨(R u127 Z3063 127),(R Z7147 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4178 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1295,(R (R Z5174 u42 42) u106 106),Z1295,Z1295⟩,⟨Z2348,(R Z6431 u108 108),Z2348,Z2348⟩,⟨Z3220,(R (R Z7261 u18 18) u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1482,(R (R Z5548 u90 90) u120 120),Z1482,Z1482⟩,⟨(R u49 Z2549 49),Z6819,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R Z7681 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z697,(R (R (R Z4876 u42 42) u72 72) u106 106),Z697,Z697⟩,⟨Z1799,(R Z5745 u96 96),Z1799,Z1799⟩,⟨(R (R Z2800 u102 102) u120 120),Z6983,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5051 u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2130 u106 106),(R (R Z6102 u18 18) u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3099,(R (R Z7189 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4410 u90 90) u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1355,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1355,Z1355⟩,⟨(R (R Z2396 u102 102) u106 106),Z6614,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3239 63),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z579,(R Z4733 u72 72),Z579,Z579⟩,⟨Z1512,(R (R Z5585 u90 90) u120 120),Z1512,Z1512⟩,⟨(R u113 Z2623 113),Z6853,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3454,Z7711,Z3454,Z3454⟩⟩,⟨⟨Z719,(R Z4910 u96 96),Z719,Z719⟩,⟨Z1832,Z5774,Z1832,Z1832⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7004 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4006 u72 72) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5107 u90 90),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2238 u108 108),(R (R Z6187 u18 18) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3139 63),(R (R Z7223 u18 18) u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4510,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,(R (R (R Z5492 u42 42) u87 87) u106 106),Z1390,Z1390⟩,⟨(R Z2478 u40 40),Z6719,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3261 127),Z7577,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4764 u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1619,(R (R Z5636 u42 42) u106 106),Z1619,Z1619⟩,⟨(R Z2673 u20 20),Z6891,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3519,Z7745,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z744 79),(R Z4966 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1875 38),(R (R Z5841 u42 42) u106 106),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2965,Z7032,Z2965,Z2965⟩,Z3725⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4110 u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1259,(R Z5140 u96 96),Z1259,Z1259⟩,⟨(R Z2268 u42 42),(R (R Z6219 u18 18) u82 82),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3197,(R (R Z7240 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨Z465,(R Z4551 u96 96),Z465,Z465⟩,⟨(R u84 Z1429 84),(R (R Z5521 u90 90) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2528 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7641,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4836 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1754,(R (R Z5692 u42 42) u106 106),Z1754,Z1754⟩,⟨(R u113 Z2732 113),(R (R Z6913 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3574,(R Z7789 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z764 15),Z4987,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1941 38),(R Z5860 u120 120),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7051 u18 18) u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z785 79),(R (R Z4995 u42 42) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u38 Z1947 38) u40 40),Z5871,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u63 Z3031 63),Z7099,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z194,Z4138,Z194,Z194⟩,⟨Z1277,(R Z5146 u96 96),Z1277,Z1277⟩,⟨Z2327,(R (R Z6226 u18 18) u82 82),Z2327,Z2327⟩,⟨Z3208,(R (R Z7246 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4624 u42 42) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1452,(R Z5531 u90 90),Z1452,Z1452⟩,⟨(R u113 Z2535 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3322,Z7648,Z3322,Z3322⟩⟩,⟨⟨Z677,(R (R Z4849 u72 72) u96 96),Z677,Z677⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5715 u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2744 113),(R Z6966 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3587,(R Z7811 u108 108),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3849,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R (R Z5036 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),Z6019,(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨Z3083,(R Z7165 u108 108),Z3083,Z3083⟩⟩,⟨⟨Z249,(R (R (R Z4342 u42 42) u87 87) u106 106),Z249,Z249⟩,⟨Z1307,Z5179,Z1307,Z1307⟩,⟨(R u38 Z2357 38),(R Z6551 u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3225,(R (R Z7268 u18 18) u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z543 79),(R Z4682 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1495,(R (R (R Z5566 u42 42) u90 90) u106 106),Z1495,Z1495⟩,⟨(R u113 Z2573 113),Z6830,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3395,(R Z7692 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z707,(R (R (R Z4887 u42 42) u72 72) u106 106),Z707,Z707⟩,⟨Z1813,(R (R Z5750 u96 96) u120 120),Z1813,Z1813⟩,⟨(R u63 Z2815 63),Z6990,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3637⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3883,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1046 u22 22),Z5056,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2189,Z6147,Z2189,Z2189⟩,⟨Z3112,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4444 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,(R (R Z5443 u87 87) u96 96),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6655 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z7290 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z587,(R (R (R Z4744 u42 42) u72 72) u106 106),Z587,Z587⟩,⟨(R u86 Z1534 86),(R Z5602 u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2635 113),Z6861,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3462,Z7728,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z726 15),Z4919,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1845 104),Z5785,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2930 49),Z7012,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3686⟩⟩,⟨⟨⟨Z141,(R Z4030 u72 72),Z141,Z141⟩,⟨Z1141,(R Z5114 u90 90),Z1141,Z1141⟩,⟨Z2249,(R (R Z6196 u18 18) u82 82),Z2249,Z2249⟩,⟨(R u127 Z3154 127),(R (R Z7228 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4525 u42 42) u96 96) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1397,(R Z5508 u87 87),Z1397,Z1397⟩,⟨(R u49 Z2509 49),(R Z6726 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),Z7602,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4814 u72 72) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5656 u42 42) u96 96) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2688 84),Z6899,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3536,(R Z7760 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z750 79),(R Z4973 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1918 u102 102),(R (R Z5846 u42 42) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2983,(R (R Z7038 u18 18) u82 82),Z2983,Z2983⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R (R Z5005 u42 42) u96 96) u106 106),Z811,Z811⟩,⟨(R Z2002 u40 40),(R (R Z5962 u18 18) u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3049 127),(R Z7123 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4161 u42 42) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1285 u90 90),Z5153,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2338,(R (R Z6231 u18 18) u82 82),Z2338,Z2338⟩,⟨Z3212,(R (R (R Z7252 u18 18) u82 82) u108 108),Z3212,Z3212⟩⟩,⟨⟨(R Z506 u90 90),Z4646,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1468,(R (R Z5537 u90 90) u96 96),Z1468,Z1468⟩,⟨(R u113 Z2540 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,(R Z7655 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z690,(R (R Z4857 u72 72) u96 96),Z690,Z690⟩,⟨Z1787,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1787,Z1787⟩,⟨Z2755,Z6974,Z2755,Z2755⟩,⟨Z3595,Z7817,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5040 u42 42) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2104 u42 42),(R (R Z6035 u18 18) u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3091,(R (R Z7178 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u38 Z260 38),(R Z4374 u90 90),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R Z1312 u18 18),(R (R Z5418 u87 87) u90 90),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2364,Z6579,Z2364,Z2364⟩,⟨Z3229,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z551 79),Z4704,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1500,(R (R (R Z5570 u42 42) u90 90) u106 106),Z1500,Z1500⟩,⟨(R u49 Z2597 49),Z6840,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3413,Z7696,Z3413,Z3413⟩⟩,⟨⟨Z712,(R Z4892 u72 72),Z712,Z712⟩,⟨Z1818,Z5762,Z1818,Z1818⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6996 u108 108),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3935,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1059 86),(R Z5094 u87 87),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2214,Z6163,Z2214,Z2214⟩,⟨(R Z3120 u108 108),(R (R Z7215 u18 18) u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z375 u40 40),Z4466,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1377,(R (R Z5462 u87 87) u96 96),Z1377,Z1377⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6679 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z7352,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z594,(R Z4749 u72 72),Z594,Z594⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5607 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2652,(R Z6876 u108 108),Z2652,Z2652⟩,⟨Z3467,(R Z7736 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4955 u87 87) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 Z1856 104),(R (R (R Z5820 u42 42) u106 106) u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2946 113),(R Z7022 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3701⟩⟩,⟨⟨⟨Z154,(R Z4046 u72 72),Z154,Z154⟩,⟨(R Z1154 u24 24),(R Z5127 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2259,(R (R Z6203 u18 18) u82 82),Z2259,Z2259⟩,⟨(R u127 Z3165 127),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4534 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R (R (R Z5514 u42 42) u90 90) u106 106),Z1404,Z1404⟩,⟨(R u49 Z2515 49),Z6730,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),(R Z7623 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R (R Z4819 u42 42) u72 72) u90 90) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5666,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R (R Z6905 u18 18) u82 82),Z2700,Z2700⟩,⟨Z3553,Z7764,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z757 79),(R Z4977 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1923,(R (R (R Z5850 u42 42) u106 106) u120 120),Z1923,Z1923⟩,⟨Z2992,(R (R Z7043 u18 18) u82 82),Z2992,Z2992⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5010 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2009 104),Z5983,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3057 127),Z7133,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4170,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1291,Z5168,Z1291,Z1291⟩,⟨Z2344,Z6326,Z2344,Z2344⟩,⟨Z3216,(R (R Z7256 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4659 u42 42) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1478,(R (R Z5541 u90 90) u96 96),Z1478,Z1478⟩,⟨(R u49 Z2544 49),Z6809,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3335,Z7666,Z3335,Z3335⟩⟩,⟨⟨Z694,(R Z4864 u72 72),Z694,Z694⟩,⟨Z1796,(R (R (R Z5737 u42 42) u96 96) u106 106),Z1796,Z1796⟩,⟨(R u38 Z2767 38),Z6980,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3615,(R Z7846 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1005 84),Z5045,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2109,Z6078,Z2109,Z2109⟩,⟨Z3095,(R (R Z7185 u18 18) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z4395 u42 42) u90 90) u106 106),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1343,(R (R Z5423 u87 87) u90 90),Z1343,Z1343⟩,⟨Z2384,Z6595,Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R (R Z7282 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z562,(R Z4722 u120 120),Z562,Z562⟩,⟨Z1506,(R (R Z5578 u90 90) u120 120),Z1506,Z1506⟩,⟨(R u49 Z2610 49),Z6846,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,Z7706,Z3437,Z3437⟩⟩,⟨⟨Z716,(R Z4899 u72 72),Z716,Z716⟩,⟨Z1826,(R (R (R Z5771 u42 42) u106 106) u120 120),Z1826,Z1826⟩,⟨(R Z2881 u24 24),Z7000,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3994 u72 72) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5103 u90 90),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2235,(R (R Z6176 u18 18) u82 82),Z2235,Z2235⟩,⟨Z3124,(R (R Z7219 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4488 u42 42) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1387,(R (R (R Z5489 u42 42) u87 87) u106 106),Z1387,Z1387⟩,⟨Z2454,Z6703,Z2454,Z2454⟩,⟨(R u127 Z3258 127),Z7443,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z605,(R (R Z4757 u72 72) u96 96),Z605,Z605⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5633 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2670 u20 20),Z6883,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3505,Z7742,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z741 15),(R Z4962 u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1868 u108 108),(R (R Z5838 u42 42) u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2955 113),(R Z7029 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4096 u42 42) u106 106),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1239,(R Z5135 u120 120),Z1239,Z1239⟩,⟨(R Z2263 u42 42),(R (R (R Z6214 u18 18) u82 82) u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3182,(R (R Z7237 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨Z455,(R Z4547 u96 96),Z455,Z455⟩,⟨Z1413,(R (R Z5518 u90 90) u120 120),Z1413,Z1413⟩,⟨(R u113 Z2525 113),(R Z6743 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),Z7635,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4825 u72 72) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5689 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z6909 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3563,(R Z7782 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z761 15),Z4981,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1932 38),(R Z5857 u120 120),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R (R Z7048 u18 18) u82 82) u108 108),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,Z5017,Z934,Z934⟩,⟨Z2029,Z6007,Z2029,Z2029⟩,⟨Z3068,Z7150,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z238 65),Z4182,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1298,(R (R (R Z5175 u42 42) u106 106) u120 120),Z1298,Z1298⟩,⟨(R u38 Z2350 38),Z6443,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3221,(R (R Z7262 u18 18) u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4666 u42 42) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R Z5550 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2568 113),Z6820,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3357,Z7683,Z3357,Z3357⟩⟩,⟨⟨Z702,(R (R (R Z4883 u42 42) u72 72) u106 106),Z702,Z702⟩,⟨Z1800,(R Z5746 u96 96),Z1800,Z1800⟩,⟨Z2806,Z6984,Z2806,Z2806⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5052,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2131 u106 106),(R (R Z6103 u18 18) u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3101,(R (R Z7190 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z308 15),(R Z4418 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1356,(R (R Z5430 u87 87) u90 90),Z1356,Z1356⟩,⟨(R Z2397 u106 106),Z6615,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3241 63),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z580,(R (R Z4736 u72 72) u87 87),Z580,Z580⟩,⟨Z1513,(R (R Z5591 u42 42) u106 106),Z1513,Z1513⟩,⟨(R u113 Z2624 113),Z6854,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3455,(R Z7723 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z720,Z4913,Z720,Z720⟩,⟨Z1833,Z5775,Z1833,Z1833⟩,⟨(R (R Z2885 u24 24) u40 40),Z7006,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4018 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R (R Z5108 u42 42) u90 90) u106 106),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2240 u108 108),(R (R Z6190 u18 18) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z7224 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4513 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1392,(R (R (R Z5493 u42 42) u87 87) u106 106),Z1392,Z1392⟩,⟨(R Z2479 u40 40),Z6721,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3263 127),Z7587,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4767 u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1627 u24 24),(R (R Z5637 u42 42) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2681,Z6893,Z2681,Z2681⟩,⟨Z3521,Z7746,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z745 79),(R Z4967 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1897,(R (R Z5842 u42 42) u106 106),Z1897,Z1897⟩,⟨Z2969,Z7034,Z2969,Z2969⟩,Z3726⟩⟩,⟨⟨⟨Z182,Z4114,Z182,Z182⟩,⟨Z1260,(R (R (R Z5141 u42 42) u96 96) u106 106),Z1260,Z1260⟩,⟨Z2295,(R (R Z6222 u18 18) u82 82),Z2295,Z2295⟩,⟨Z3198,(R (R Z7242 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨Z471,(R (R Z4561 u42 42) u106 106),Z471,Z471⟩,⟨Z1430,(R Z5522 u90 90),Z1430,Z1430⟩,⟨(R u113 Z2529 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,Z7642,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4842 u42 42) u72 72) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z5710 u42 42) u96 96) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2733 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3575,Z7794,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z765 15),(R Z4988 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1942 38),Z5862,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3018,(R (R Z7052 u18 18) u82 82),Z3018,Z3018⟩,Z3769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34779 ok34779)
