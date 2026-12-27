import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s41469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153060609606975708) (lf 6272631652368769122316) (lf 57349)) (node (lf 86441664369572614215221262) (lf 123155772080156) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570860085) (lf 9298167929425630068808) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258181) (lf 909820589593149482) (lf 7047258181) (lf 7047258181))) (node (node (lf 109960827576454) (lf 3244301) (lf 747678906030800916) (lf 109960827576454)) (node (lf 58827831894059) (lf 100067235512366) (lf 58827831894059) (lf 58827831894059)) (node (lf 40136939708425) (lf 105012487749640) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 115455096930364) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892706439) (lf 3326269) (lf 801730897652367396) (lf 13892706439)) (node (lf 131953073684624) (lf 7084360466799689891884) (lf 131953073684624) (lf 131953073684624)) (node (lf 1843407) (lf 1044912086343999500) (lf 1843407) (lf 1843407)) (node (lf 16175177961) (lf 1098989367538212938) (lf 16175177961) (lf 16175177961))) (node (node (lf 14429905047) (lf 3309929) (lf 8707854092572713254962) (lf 14429905047)) (node (lf 1499191) (lf 131953475846196) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 122606552842276) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577650871) (lf 9002749773083725561864) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409359877) (lf 2105535) (lf 6789203536828359393292) (lf 1409359877)) (node (lf 270365) (lf 6862999529118679597084) (lf 270365) (lf 270365)) (node (lf 95509714816837451367415836) (lf 138552827412566) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16443547813) (lf 97862910705714) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3375389) (lf 7453286327881157722132) (lf 11476787339)) (node (lf 1053944578930204810) (lf 102266795671606) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 128106595131529) (lf 1004423672310235144) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788193594314408036) (lf 1004411581708681284) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187981) (lf 3211591) (lf 8560181053094384680996) (lf 1187981)) (node (lf 102816619602099) (lf 9298023798844391161900) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728595) (lf 860285395295158292) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 1062970465587028060) (lf 8255332435) (lf 8255332435))) (node (node (lf 85232590957988797898440714) (lf 3228021) (lf 8707908139066776682552) (lf 85232590957988797898440714)) (node (lf 9076653869361651925158) (lf 138550679928886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 1044940127917113380) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956185273) (lf 8707664918298619166728) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 11074183301) (lf 8658067521) (lf 882782497342455820) (lf 11074183301)) (node (lf 1008911880453062800) (lf 7600923335263932383260) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 11806492703664705601568) (lf 9298276025712291807322) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781927) (lf 1062972119552196658) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743115) (lf 3326245) (lf 909808493555843092) (lf 95117487743115)) (node (lf 95119232770189) (lf 1572928) (lf 95119232770189) (lf 95119232770189)) (node (lf 1810635) (lf 860278797688422412) (lf 1810635) (lf 1810635)) (node (lf 15906676909) (lf 1098986074036666436) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 3195219) (lf 9002812842170206535722) (lf 12013707411)) (node (lf 64325255864371) (lf 9298167914032467279916) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839151175) (lf 1004411578487455764) (lf 5839151175) (lf 5839151175)) (node (lf 68727329300533) (lf 6272523563778688778248) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 33537319477269) (lf 3506559) (lf 1062970465587003452) (lf 33537319477269)) (node (lf 136901614297269) (lf 8265105217603160948794) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980353181) (lf 122606687060006) (lf 16980353181) (lf 16980353181)) (node (lf 16980598971) (lf 1044909887320457224) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355786375) (lf 3162371) (lf 8707854071681992327180) (lf 13355786375)) (node (lf 56628540203047) (lf 136349911810076) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664488512367419398) (lf 666607518017028104) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 136904835899593) (lf 1044940129259290680) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171471) (lf 3522863) (lf 9002902902068126203924) (lf 1171471)) (node (lf 16040452267) (lf 1835104) (lf 16040452267) (lf 16040452267)) (node (lf 15906414733) (lf 882810539720867852) (lf 15906414733) (lf 15906414733)) (node (lf 16040911023) (lf 1062972120894373958) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339626117) (lf 3318163) (lf 828760191998033970) (lf 99516339626117)) (node (lf 64324987297813) (lf 8264979113515059462196) (lf 64324987297813) (lf 64324987297813)) (node (lf 991319) (lf 1098959680724000788) (lf 991319) (lf 991319)) (node (lf 1135043461982863540) (lf 7231790284410349322248) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 88521223348365) (lf 105562780467216) (lf 9003074065242245660740) (lf 88521223348365)) (node (lf 94905178124558541550600218) (lf 9298167925027583557696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 1062972118746890278) (lf 876645) (lf 876645)) (node (lf 68727329366109) (lf 9003001974662858768392) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 155655) (lf 1056891) (lf 8117306059743079727116) (lf 155655)) (node (lf 1564833) (lf 6641602571436743295004) (lf 1564833) (lf 1564833)) (node (lf 35738221977645) (lf 123159127523406) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315693605) (lf 990885382885965866) (lf 7315693605) (lf 7315693605))) (node (node (lf 1812045835) (lf 3375377) (lf 6567806583544469602324) (lf 1812045835)) (node (lf 10994736881380184383498) (lf 1425454) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 7047028805) (lf 882780300131205128) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 127550328660028) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 3440961) (lf 9002812838871671652388) (lf 9346855575561)) (node (lf 1466419) (lf 7084369473998944649260) (lf 1466419) (lf 1466419)) (node (lf 13893181585) (lf 1062972117002059788) (lf 13893181585) (lf 13893181585)) (node (lf 1974509) (lf 1044950575089516626) (lf 1974509) (lf 1974509))) (node (node (lf 2214764553) (lf 3244397) (lf 9003074055346641010738) (lf 2214764553)) (node (lf 65424767508519) (lf 9298167918430513791028) (lf 65424767508519) (lf 65424767508519)) (node (lf 120410684874907) (lf 891817740586237988) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926621122665) (lf 6789167505832317108232) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 2483134469) (lf 2056383) (lf 8117369110137863028748) (lf 2483134469)) (node (lf 270353) (lf 9297969746852769595420) (lf 270353) (lf 270353)) (node (lf 516155) (lf 138553095848026) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 1004410480989077554) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3522845) (lf 8707664924895688933396) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 1490998) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979639883) (lf 1062954524547579912) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788191944845590572) (lf 945863686705791044) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1204243) (lf 3342663) (lf 9003056033251550101540) (lf 1204243)) (node (lf 133603213615283) (lf 8043708252224643252268) (lf 133603213615283) (lf 133603213615283)) (node (lf 1522279352254513235) (lf 860288693830090772) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 16577896691) (lf 1099000919389798492) (lf 16577896691) (lf 16577896691))) (node (node (lf 14698127515) (lf 3252619) (lf 990899676335603772) (lf 14698127515)) (node (lf 1515577) (lf 105565599039546) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 1062939679261450276) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1121531563521933496) (lf 7305739390291907379208) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1105927) (lf 8657969217) (lf 1062926485121630220) (lf 1105927)) (node (lf 1315106069726666756) (lf 9298023790048298139676) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1153027620231119008) (lf 122606687084582) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642343) (lf 101161445589048) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11610988683) (lf 3260711) (lf 1062930883168141332) (lf 11610988683)) (node (lf 15906218149) (lf 138551351017536) (lf 15906218149) (lf 15906218149)) (node (lf 13624713357) (lf 765688908842614796) (lf 13624713357) (lf 13624713357)) (node (lf 7584211051) (lf 909835982755938374) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013756563) (lf 3211609) (lf 990885382684377130) (lf 12013756563)) (node (lf 29140480991253) (lf 9297978763947629002798) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 945860935041040404) (lf 65426781003799) (lf 65426781003799)) (node (lf 13724918087124272316468) (lf 7231754255613330292744) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 33537050976269) (lf 94567664025616) (lf 1099008059235991612) (lf 33537050976269)) (node (lf 1116998273120780468) (lf 9298276008120105762874) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778331) (lf 1004411579695415334) (lf 778331) (lf 778331)) (node (lf 16846250171) (lf 7453367386077380771848) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13355901063) (lf 3227907) (lf 9003074034455920082956) (lf 13355901063)) (node (lf 1324114368627269638) (lf 95669054717996) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 118211393167559) (lf 1004392885984198664) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080992019110461640) (lf 1062972119954849848) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3154239499) (lf 3309875) (lf 9002956945263654748180) (lf 3154239499)) (node (lf 131403384971407) (lf 123159664394326) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556295) (lf 891789698409218060) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946281) (lf 945866978798223434) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 98966046916740) (lf 3490145) (lf 990889780730888242) (lf 98966046916740)) (node (lf 99517816152213) (lf 8265006135112823734324) (lf 99517816152213) (lf 99517816152213)) (node (lf 991305) (lf 860278799299035172) (lf 991305) (lf 991305)) (node (lf 8121147447) (lf 8117233999950018412552) (lf 8121147447) (lf 8121147447))) (node (node (lf 720662262378037388) (lf 117657408552976) (lf 9003074066341757288518) (lf 720662262378037388)) (node (lf 138001260044443) (lf 8265069196502723313736) (lf 138001260044443) (lf 138001260044443)) (node (lf 942187) (lf 860285396771553322) (lf 942187) (lf 942187)) (node (lf 114852675792889672658419772) (lf 6051198665889813790732) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1138821) (lf 1007727) (lf 7231871351402665394188) (lf 1138821)) (node (lf 1564827) (lf 7379472334386467536924) (lf 1564827) (lf 1564827)) (node (lf 68723839311917) (lf 8043744299713359953998) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906709733) (lf 1062954526829281322) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033287691) (lf 3522833) (lf 7305676346494193844244) (lf 5033287691)) (node (lf 129204361732267) (lf 105565196386356) (lf 129204361732267) (lf 129204361732267)) (node (lf 13490512069) (lf 1004411577682149384) (lf 13490512069) (lf 13490512069)) (node (lf 15772246187) (lf 129755190755388) (lf 15772246187) (lf 15772246187))) (node (node (lf 1224996691971784712) (lf 3547567) (lf 882795691481989156) (lf 1224996691971784712)) (node (lf 32439284424723) (lf 7379535393577343860780) (lf 32439284424723) (lf 32439284424723)) (node (lf 1974473) (lf 860277698713649172) (lf 1974473) (lf 1974473)) (node (lf 2105585) (lf 1062964968028889170) (lf 2105585) (lf 2105585))) (node (node (lf 466965) (lf 3285391) (lf 990893079265771576) (lf 466965)) (node (lf 93696104730989123407855638) (lf 105565330604086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 909817291058266148) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034793) (lf 8560054936911655288840) (lf 8658034793) (lf 8658034793)))) (node (node (node (lf 4630814725) (lf 1958111) (lf 828739301277106188) (lf 4630814725)) (node (lf 6509830161) (lf 7084387479601361141788) (lf 6509830161) (lf 6509830161)) (node (lf 1564859) (lf 136355548954736) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 909832140035276850) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944059559941) (lf 3473695) (lf 7305739396888977145876) (lf 15944059559941)) (node (lf 59926403964941) (lf 105565599039546) (lf 59926403964941) (lf 59926403964941)) (node (lf 1486246157188947978) (lf 1098953083654496264) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 139104127639725) (lf 990899676537126980) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5570207763) (lf 3260747) (lf 882796790993616934) (lf 5570207763)) (node (lf 1089973376620331187) (lf 123156845821996) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12470512453668972421138) (lf 105013293056020) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16577880275) (lf 1099005865245966440) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698111115) (lf 3375485) (lf 1044943972181000252) (lf 14698111115)) (node (lf 4362543159) (lf 109963645616186) (lf 4362543159) (lf 4362543159)) (node (lf 139103322218715) (lf 1099000915631702052) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615731) (lf 8560117987306438590472) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 2617368583) (lf 17249050849) (lf 8117450174931155845132) (lf 2617368583)) (node (lf 125906229502117) (lf 8265042150715703230492) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459221259681832964) (lf 122609103093823) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 13282196226605860044900) (lf 891813887665029176) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 95118293082253) (lf 3244331) (lf 7748515297854340235284) (lf 95118293082253)) (node (lf 1433647) (lf 131954818023496) (lf 1433647) (lf 1433647)) (node (lf 1810629) (lf 1004400582834143244) (lf 1810629) (lf 1810629)) (node (lf 7449731119) (lf 990900782491205702) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 3473755) (lf 7453367404769078444074) (lf 1220629)) (node (lf 33538930286613) (lf 6863008549512073887796) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917328870719638) (lf 990873288258060308) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641320629) (lf 8707493781512778776584) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 85837127537679366701088780) (lf 109960827043856) (lf 8117477227315245695044) (lf 85837127537679366701088780)) (node (lf 136352328261812) (lf 8043708263219759530048) (lf 136352328261812) (lf 136352328261812)) (node (lf 1827035) (lf 945860936248999974) (lf 1827035) (lf 1827035)) (node (lf 68727732084845) (lf 9002893888271801679880) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1140924423) (lf 3326211) (lf 7231862348601457147924) (lf 1140924423)) (node (lf 127005875298439) (lf 105564659515436) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035945575865450695) (lf 860285394489851912) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1925227) (lf 107758515421244) (lf 1925227) (lf 1925227))) (node (node (lf 5301985295) (lf 3506487) (lf 9003056024455457079316) (lf 5301985295)) (node (lf 16174669997) (lf 136354475212896) (lf 16174669997) (lf 16174669997)) (node (lf 12322920488879339913230) (lf 1004413776973873164) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723052) (lf 1004423676739420234) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 712727) (lf 3228003) (lf 7453367409167124955186) (lf 712727)) (node (lf 134702591025317) (lf 7896107282434980642868) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133398278171) (lf 1004396186398179364) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130803) (lf 6272631650169745866760) (lf 16712130803) (lf 16712130803))) (node (node (lf 990878240020267148) (lf 94568469331996) (lf 9003074072938827055186) (lf 990878240020267148)) (node (lf 1126004372998013082) (lf 123158724870216) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990885) (lf 122606955495466) (lf 1990885) (lf 1990885)) (node (lf 139105067245789) (lf 6789068428839538032652) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 1204363) (lf 2105595) (lf 7231889365801174908940) (lf 1204363)) (node (lf 1826967) (lf 8264916049926136627228) (lf 1826967) (lf 1826967)) (node (lf 68723570810909) (lf 119861129461846) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443613413) (lf 1099000916034355242) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 3277077) (lf 8707628896098669903892) (lf 9597722763)) (node (lf 129205167055019) (lf 123157382692916) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490512009) (lf 945830694914506760) (lf 13490512009) (lf 13490512009)) (node (lf 62129722712109) (lf 134148203995196) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1187983) (lf 3260741) (lf 1098968476816998436) (lf 1187983)) (node (lf 11289668611578937106450) (lf 7600923344060025405484) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1974417) (lf 747678908379611156) (lf 1974417) (lf 1974417)) (node (lf 7852679251) (lf 1044956072647655516) (lf 7852679251) (lf 7852679251))) (node (node (lf 3959660571) (lf 3506545) (lf 7305793459875714990136) (lf 3959660571)) (node (lf 135802102669491) (lf 8265069186607118663734) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 1004418176631062564) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 801715504489578504) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13221568645) (lf 2105473) (lf 8117396131735627300876) (lf 13221568645)) (node (lf 15100813469) (lf 8264979100320919928860) (lf 15100813469) (lf 15100813469)) (node (lf 35738222010401) (lf 8855446079352376918102) (lf 35738222010401) (lf 35738222010401)) (node (lf 15638257831) (lf 1004423675128807474) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652990688889487364) (lf 3195173) (lf 8707691946493453205524) (lf 9887652990688889487364)) (node (lf 59927477723149) (lf 131953878499386) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698504331) (lf 1004384090159480844) (lf 14698504331) (lf 14698504331)) (node (lf 139104396091565) (lf 1044957722250641476) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5570453523) (lf 3457359) (lf 9003001991155533185062) (lf 5570453523)) (node (lf 1482805) (lf 9150548925446248644652) (lf 1482805) (lf 1482805)) (node (lf 133055269986450) (lf 882786897200971796) (lf 133055269986450) (lf 133055269986450)) (node (lf 16309182643) (lf 1099008059235991647) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944730714125) (lf 3539325) (lf 1062960569982206012) (lf 15944730714125)) (node (lf 8120639541) (lf 9298086856935755857978) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766813) (lf 1004400584578973734) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255135803) (lf 891787497708158984) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4765048839) (lf 17249018049) (lf 8560181039900245147660) (lf 4765048839)) (node (lf 125356406513796) (lf 9298086840443081441308) (lf 125356406513796) (lf 125356406513796)) (node (lf 1630279) (lf 860264503768612872) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028488) (lf 945860937456959544) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 10537246853) (lf 3359023) (lf 9002893894868871446548) (lf 10537246853)) (node (lf 11142328850567594852366) (lf 123159127523406) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810573) (lf 1004403881369075724) (lf 1810573) (lf 1810573)) (node (lf 16175194287) (lf 1044943972181205062) (lf 16175194287) (lf 16175194287))) (node (node (lf 3557007381) (lf 3244381) (lf 8560181056392919564330) (lf 3557007381)) (node (lf 64325255864341) (lf 9297978767246163886132) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510272585) (lf 1044957719029415956) (lf 6510272585) (lf 6510272585)) (node (lf 136905641205941) (lf 6272559592575707807752) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 85837127663781805736230924) (lf 138548129792016) (lf 8707854102468317904964) (lf 85837127663781805736230924)) (node (lf 33539064422427) (lf 123158187999296) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321697) (lf 1004423674323501094) (lf 6510321697) (lf 6510321697)) (node (lf 70926889558077) (lf 8560199052099731406856) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 79174032212100) (lf 3227913) (lf 9002749779680795328532) (lf 79174032212100)) (node (lf 126456052375686) (lf 123156845821996) (lf 126456052375686) (lf 126456052375686)) (node (lf 1035945575865442438) (lf 860288693024784392) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7449960491) (lf 122608834625596) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892722831) (lf 3440955) (lf 8117333094534983532580) (lf 13892722831)) (node (lf 16174817453) (lf 6715398563727063498796) (lf 16174817453) (lf 16174817453)) (node (lf 13893165199) (lf 990896930777956364) (lf 13893165199) (lf 13893165199)) (node (lf 16175194349) (lf 1062960575552520266) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282159251) (lf 3178857) (lf 9002893911361545863218) (lf 12282159251)) (node (lf 1098979476296319140) (lf 8265069185507607035956) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 50033349713947) (lf 828752497765449764) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577880279) (lf 7231862342004387381256) (lf 16577880279) (lf 16577880279))) (node (node (lf 778273) (lf 105563585773596) (lf 9003074085033454960744) (lf 778273)) (node (lf 35738222026781) (lf 8265105225299742343240) (lf 35738222026781) (lf 35738222026781)) (node (lf 133056612319460) (lf 891817740988891178) (lf 133056612319460) (lf 133056612319460)) (node (lf 141304224653533) (lf 8117234002149041668108) (lf 141304224653533) (lf 141304224653533)))))) (node (node (node (node (node (lf 90117) (lf 1153060609606910172) (lf 6789140486433576091660) (lf 90117)) (node (lf 1319067) (lf 131951865233436) (lf 1319067) (lf 1319067)) (node (lf 33539064438813) (lf 9298276015816687157320) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258149) (lf 1004413778987139114) (lf 7047258149) (lf 7047258149))) (node (node (lf 109960827576452) (lf 3260685) (lf 7231871355800711905300) (lf 109960827576452)) (node (lf 10994520702001000833034) (lf 102266258800686) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7047028807) (lf 74773166522376) (lf 7047028807) (lf 7047028807)) (node (lf 16846266603) (lf 122609640030268) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892968591) (lf 3350935) (lf 7231925407792333471780) (lf 13892968591)) (node (lf 1080969475363537040) (lf 98967589650476) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1974479) (lf 1044957718492545036) (lf 1974479) (lf 1974479)) (node (lf 16175177961) (lf 1099000918181838922) (lf 16175177961) (lf 16175177961))) (node (node (lf 963870385950048390) (lf 3342697) (lf 9003001997752602951730) (lf 963870385950048390)) (node (lf 31339772796967) (lf 138550545711156) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 882810541331480612) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 6789149491433807593480) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483101701) (lf 2056439) (lf 801717703512834060) (lf 2483101701)) (node (lf 2214830097) (lf 7084360458003596869660) (lf 2214830097) (lf 2214830097)) (node (lf 95509714830349899516968988) (lf 123159932829786) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15369543845) (lf 122607492366386) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476885643) (lf 3391773) (lf 7748434233061047418900) (lf 11476885643)) (node (lf 1053944579064422538) (lf 105565330604086) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 15638012041) (lf 1044940126038065160) (lf 15638012041) (lf 15638012041)) (node (lf 110016824881924623630630956) (lf 909834889686761540) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10805715081) (lf 3227975) (lf 8707854084876131860516) (lf 10805715081)) (node (lf 100617462112403) (lf 109962706092076) (lf 100617462112403) (lf 100617462112403)) (node (lf 50033618214931) (lf 801722103908155412) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332403) (lf 1062972122370768988) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537361555) (lf 3277173) (lf 9003074058645175894072) (lf 10537361555)) (node (lf 9076653869361651925142) (lf 9298276005921082507318) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846489067610) (lf 1044925280483532836) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1153058410315284712) (lf 9002812823478508863496) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 13221666949) (lf 8658034801) (lf 909804095509331980) (lf 13221666949)) (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705568800) (lf 9150666047623862812768) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 1098983324385181746) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731940491) (lf 3162407) (lf 945837291111677972) (lf 9731940491)) (node (lf 130303739125925) (lf 117660629778496) (lf 130303739125925) (lf 130303739125925)) (node (lf 1941707) (lf 747674510333100044) (lf 1941707) (lf 1941707)) (node (lf 16980484269) (lf 1098986069003329604) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 3227987) (lf 828755793951522858) (lf 14161191059)) (node (lf 33538661834789) (lf 9298276000423524368428) (lf 33538661834789) (lf 33538661834789)) (node (lf 7986667603) (lf 909832138022010900) (lf 7986667603) (lf 7986667603)) (node (lf 13724936103172250681444) (lf 6567671468958578475016) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 51129505521685) (lf 3539327) (lf 1098999263142838332) (lf 51129505521685)) (node (lf 136902151184567) (lf 8265123232001670463546) (lf 136902151184567) (lf 136902151184567)) (node (lf 1135030266232520860) (lf 882810541465698342) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846315739) (lf 1062924286098374664) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 9003001976861882023948) (lf 11208351879)) (node (lf 56628540137479) (lf 138548935098396) (lf 56628540137479) (lf 56628540137479)) (node (lf 12027736546106405347334) (lf 1004384089891045384) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136905372803273) (lf 1044936275599810616) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1140973575) (lf 3162419) (lf 8560199058696801173524) (lf 1140973575)) (node (lf 11745419407) (lf 1966192) (lf 11745419407) (lf 11745419407)) (node (lf 15906611341) (lf 882782499154460684) (lf 15906611341) (lf 15906611341)) (node (lf 16040714415) (lf 1098987173548294214) (lf 16040714415) (lf 16040714415))) (node (node (lf 810733704834072708) (lf 3375457) (lf 9002839868166017318962) (lf 810733704834072708)) (node (lf 101716973740197) (lf 9297996781644673400884) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120967241) (lf 1098983322371915796) (lf 8120967241) (lf 8120967241)) (node (lf 1117027414004498612) (lf 7305577260705321746440) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 121506840682645) (lf 8265006115321614434320) (lf 8560280150977884684358) (lf 121506840682645)) (node (lf 102816351084699) (lf 113263120072776) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 1098983323579875366) (lf 942181) (lf 942181)) (node (lf 68727329366077) (lf 8707908112678497615880) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 155659) (lf 1056879) (lf 8560027917512914272268) (lf 155659)) (node (lf 1826977) (lf 6715389547731715719196) (lf 1826977) (lf 1826977)) (node (lf 35738221977629) (lf 131955220676686) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564549) (lf 1004423674591936554) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 3408145) (lf 6789167512429386874900) (lf 2885787659)) (node (lf 10994736881380318601226) (lf 123156980039726) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 4899512329) (lf 1004410478170505224) (lf 4899512329) (lf 4899512329)) (node (lf 16040943787) (lf 127556167467068) (lf 16040943787) (lf 16040943787))) (node (node (lf 18143082815497) (lf 3473729) (lf 828752495416639524) (lf 18143082815497)) (node (lf 32439284441139) (lf 9150404810258172526636) (lf 32439284441139) (lf 32439284441139)) (node (lf 16175079631) (lf 1098983321835044876) (lf 16175079631) (lf 16175079631)) (node (lf 17248952553) (lf 1044950569250971730) (lf 17248952553) (lf 17248952553))) (node (node (lf 270357) (lf 3260781) (lf 882806686598266936) (lf 270357)) (node (lf 30239992635415) (lf 7084387493895012302902) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855771) (lf 891802892548751396) (lf 138003407855771) (lf 138003407855771)) (node (lf 8121131113) (lf 765686707470549000) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 4630618117) (lf 2023663) (lf 8560090967907697573900) (lf 4630618117)) (node (lf 532513) (lf 6863008536317934354460) (lf 532513) (lf 532513)) (node (lf 516151) (lf 131956428636256) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 891817741525762098) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3359007) (lf 9002812830075578630164) (lf 1155085)) (node (lf 59926403964965) (lf 123157516910646) (lf 59926403964965) (lf 59926403964965)) (node (lf 1486246157188972619) (lf 1062924286098661384) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13429788193594314358828) (lf 945863680263340100) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1543675923) (lf 3162443) (lf 9003074047650059616292) (lf 1543675923)) (node (lf 102816619585683) (lf 8265069181109560524844) (lf 102816619585683) (lf 102816619585683)) (node (lf 1522266157846519826) (lf 828743701672427540) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16846332147) (lf 1062977068226936936) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550627475) (lf 3449251) (lf 1044942872669356092) (lf 12550627475)) (node (lf 35737953558581) (lf 8265006138411358617658) (lf 35737953558581) (lf 35737953558581)) (node (lf 1567320846287716380) (lf 1062972118612672548) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153058410315186360) (lf 7453313342881852227592) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1543577607) (lf 8657838145) (lf 1098955282677465100) (lf 1543577607)) (node (lf 1315106070263537668) (lf 7600959364060951412764) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1613893) (lf 105014501302310) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 122607895019576) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 86321394720901) (lf 3309863) (lf 1098959680723976212) (lf 86321394720901)) (node (lf 15906218125) (lf 113263120072776) (lf 15906218125) (lf 15906218125)) (node (lf 15906611403) (lf 1004396184787566604) (lf 15906611403) (lf 15906611403)) (node (lf 7584211047) (lf 1004413780866187334) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 3277145) (lf 1044928579018129450) (lf 14161240211)) (node (lf 64324987412517) (lf 105564793733166) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 945837291984273428) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936101522781798452) (lf 7305541231908302716936) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 51129237020685) (lf 98965710602256) (lf 8117459212916736180292) (lf 51129237020685)) (node (lf 1116998273120780468) (lf 109964048269376) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778327) (lf 909832139229970470) (lf 778327) (lf 778327)) (node (lf 16846119099) (lf 8117450172732132589576) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 6567779561946705330196) (lf 13356032135)) (node (lf 1324114369164140550) (lf 98967589650476) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 127008023060679) (lf 860278797419986952) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425608) (lf 1098983324787834936) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5301723147) (lf 3326259) (lf 8707854076080038838292) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 138552827412566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 43435743043599) (lf 1004411577950584844) (lf 43435743043599) (lf 43435743043599)) (node (lf 70926084186217) (lf 1004418179181199434) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 810733704834072708) (lf 3514795) (lf 1044932977064640562) (lf 810733704834072708)) (node (lf 134702322573477) (lf 9150449850652492824628) (lf 134702322573477) (lf 134702322573477)) (node (lf 1549304248956272712) (lf 1004393987374891044) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 7986896983) (lf 8559955857719852957704) (lf 7986896983) (lf 7986896983))) (node (node (lf 8117288054694580748428) (lf 119856431841296) (lf 8707854105766852788298) (lf 8117288054694580748428)) (node (lf 855786745484361882) (lf 9298086864632337252424) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1594336947366314084) (lf 1004400584847409194) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 114852675792889672658288700) (lf 6124985642184786214924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1204357) (lf 1007711) (lf 9002758782482003574796) (lf 1204357)) (node (lf 1826971) (lf 7600833263271384809500) (lf 1826971) (lf 1826971)) (node (lf 68723839311901) (lf 8265105228598277226574) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443580645) (lf 1062972119015325738) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885902347) (lf 3391763) (lf 7453250299084138692628) (lf 2885902347)) (node (lf 102815948431499) (lf 109963242962996) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147973) (lf 909832137216704520) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 129749620613180) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1224996691971768328) (lf 3178821) (lf 990882084149493796) (lf 1224996691971768328)) (node (lf 63225878470707) (lf 7600896322462261133356) (lf 63225878470707) (lf 63225878470707)) (node (lf 1646737) (lf 738671709124853780) (lf 1646737) (lf 1646737)) (node (lf 1990771) (lf 1062972121699680338) (lf 1990771) (lf 1990771))) (node (node (lf 466953) (lf 3375473) (lf 1044936275599523896) (lf 466953)) (node (lf 93696104730989123407757334) (lf 9150449851752004452406) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 1004413778584485924) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121032761) (lf 8707628889501600137224) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 9463472261) (lf 1958079) (lf 7231952416195958210572) (lf 9463472261)) (node (lf 6510092321) (lf 7379535384781250838556) (lf 6510092321) (lf 6510092321)) (node (lf 1564855) (lf 138554572243056) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 1004413779524010034) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957921293) (lf 3490079) (lf 7453313349478921994260) (lf 24740957921293)) (node (lf 33538124849165) (lf 109963645616186) (lf 33538124849165) (lf 33538124849165)) (node (lf 12175328519692063694858) (lf 1099000913752653832) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 15906726061) (lf 1004423676336767044) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422740499) (lf 3293515) (lf 1044926379994873894) (lf 3422740499)) (node (lf 1089971177462849682) (lf 131952938975276) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 133605361377491) (lf 81370236289044) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 1099005860212703327) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698373275) (lf 3391869) (lf 1098987168514752572) (lf 14698373275)) (node (lf 66524816023607) (lf 9298059835337991585850) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890977949) (lf 860280998456541222) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615707) (lf 8707691939896383438856) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4764852231) (lf 17249050817) (lf 8560172032700990390284) (lf 4764852231)) (node (lf 98967590576260) (lf 9298059818845317169180) (lf 98967590576260) (lf 98967590576260)) (node (lf 1459221259681832964) (lf 122610311200831) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 13282160193960349040712) (lf 1004411580903374904) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10537279629) (lf 3260715) (lf 8117450179329202356244) (lf 10537279629)) (node (lf 25841409253391) (lf 136352864600136) (lf 25841409253391) (lf 25841409253391)) (node (lf 1941701) (lf 828739301478432780) (lf 1941701) (lf 1941701)) (node (lf 16175194347) (lf 990900776048754758) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946329107) (lf 3490139) (lf 8117450191423830261802) (lf 1946329107)) (node (lf 64325524332597) (lf 7084369478396991160372) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 1004423673115541524) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664576181) (lf 9002641686692668473352) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127663781805736280084) (lf 1179664) (lf 8707773037675025088580) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 9298086860234290741312) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 1004418176765280294) (lf 1827031) (lf 1827031)) (node (lf 68727732084829) (lf 8117459179931387346952) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 4899086345) (lf 3350935) (lf 7453223277486374420500) (lf 4899086345)) (node (lf 100067236438150) (lf 109962706092076) (lf 100067236438150) (lf 100067236438150)) (node (lf 963883583378350214) (lf 801715506838388744) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7315742795) (lf 122608700391484) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956875) (lf 3277113) (lf 9003074038853966594068) (lf 9731956875)) (node (lf 12953444497) (lf 138553498501216) (lf 12953444497) (lf 12953444497)) (node (lf 100949364644899552838074382) (lf 945860934504169484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657395039200723048) (lf 1044946177043005514) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3691175955) (lf 3260771) (lf 7748515314347014651954) (lf 3691175955)) (node (lf 134702591025301) (lf 8265042163909842763828) (lf 134702591025301) (lf 134702591025301)) (node (lf 67626206978123) (lf 860285396368900132) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130791) (lf 6567779555349635563528) (lf 16712130791) (lf 16712130791))) (node (node (lf 990879889489035404) (lf 98966515908636) (lf 8707908158857985982556) (lf 990879889489035404)) (node (lf 9224227823600260169882) (lf 136352864600136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 882810541734133802) (lf 1925351) (lf 1925351)) (node (lf 139105067180253) (lf 666609714691473420) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 80273610948740) (lf 2105591) (lf 8560054939110678544396) (lf 80273610948740)) (node (lf 1564815) (lf 9150359765465805717532) (lf 1564815) (lf 1564815)) (node (lf 68723570745373) (lf 123159664394326) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906676933) (lf 860288695843356722) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403029131) (lf 3293461) (lf 9002776801278559600660) (lf 10403029131)) (node (lf 837765199746654346) (lf 131953475846196) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128106595147913) (lf 1004418174752014344) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478765) (lf 134155384815676) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731940489) (lf 3293509) (lf 7305793448880598712356) (lf 9731940489)) (node (lf 11289920815357227335731) (lf 105564659515436) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16175079625) (lf 1004393986301149204) (lf 16175079625) (lf 16175079625)) (node (lf 7852679219) (lf 1044956066809110620) (lf 7852679219) (lf 7852679219))) (node (node (lf 6107144219) (lf 3539313) (lf 8560172056890246201400) (lf 6107144219)) (node (lf 101717107859607) (lf 117659958689846) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 990896932388569124) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283625) (lf 7231925392399170682888) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 10000375941) (lf 8658067577) (lf 8560117989505461846028) (lf 10000375941)) (node (lf 12953329809) (lf 9150422815860589019164) (lf 12953329809) (lf 12953329809)) (node (lf 70922862567481) (lf 9150593984532266614870) (lf 70922862567481) (lf 70922862567481)) (node (lf 16040911047) (lf 1044940128856637490) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887652997285959254020) (lf 3227941) (lf 9002839851673342902292) (lf 9887652997285959254020)) (node (lf 11611234469) (lf 138550948364346) (lf 11611234469) (lf 11611234469)) (node (lf 129207314800843) (lf 860277698176778252) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177901) (lf 1062957277017636932) (lf 16175177901) (lf 16175177901))) (node (node (lf 82814444134824463330082835) (lf 3490127) (lf 9003074048749571244070) (lf 82814444134824463330082835)) (node (lf 33538930286643) (lf 8265123224305089069100) (lf 33538930286643) (lf 33538930286643)) (node (lf 133055538421906) (lf 1004410478975811604) (lf 133055538421906) (lf 133055538421906)) (node (lf 9224480056519836713138) (lf 1099008066416705644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 33537051025429) (lf 3359103) (lf 1098989367538040892) (lf 33537051025429)) (node (lf 8120705081) (lf 117660227125306) (lf 8120705081) (lf 8120705081)) (node (lf 16980386013) (lf 860288695038050342) (lf 16980386013) (lf 16980386013)) (node (lf 16980599027) (lf 909801896486076424) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 9597689991) (lf 17248952513) (lf 8560199054298754662412) (lf 9597689991)) (node (lf 1026919682631049348) (lf 117658213859356) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 47834058006599) (lf 630578720997998600) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803303) (lf 1004418177973239864) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11610988677) (lf 3408175) (lf 7453376399873705295892) (lf 11610988677)) (node (lf 11142328850567594819598) (lf 138552290541646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1941645) (lf 105012756185100) (lf 1941645) (lf 1941645)) (node (lf 16040943823) (lf 1044957722384859206) (lf 16040943823) (lf 16040943823))) (node (node (lf 29139004465157) (lf 3277149) (lf 9002920928561263624234) (lf 29139004465157)) (node (lf 33538661720085) (lf 7084387492795500675124) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120967255) (lf 1062954525352886292) (lf 8120967255) (lf 8120967255)) (node (lf 139104664461493) (lf 6567707497755597504520) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86322065875085) (lf 9297933711458680799248) (lf 9003002007648207601732) (lf 86322065875085)) (node (lf 32439015923739) (lf 136352327729216) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695200) (lf 1044940128051331110) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889492573) (lf 9002920909869565952008) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 900799099506311300) (lf 3293449) (lf 6272640663966070390804) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 131952938975276) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1646665) (lf 828737104602660872) (lf 1646665) (lf 1646665)) (node (lf 8255266891) (lf 111057050353724) (lf 8255266891) (lf 8255266891))) (node (node (lf 11745222795) (lf 3506491) (lf 8560054952304818077732) (lf 11745222795)) (node (lf 16174653585) (lf 6862972516317008347180) (lf 16174653585) (lf 16174653585)) (node (lf 16040714383) (lf 990868890211549196) (lf 16040714383) (lf 16040714383)) (node (lf 16175194349) (lf 1062960569982378058) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429642899) (lf 3211625) (lf 9002902918560800620594) (lf 14429642899)) (node (lf 1098979476296319124) (lf 117659824472116) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608357357961242) (lf 1004403882979688484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880247) (lf 7305649318299359805448) (lf 16577880247) (lf 16577880247))) (node (node (lf 221199) (lf 109961632350236) (lf 221199) (lf 221199)) (node (lf 68723839311931) (lf 9150548940839411433544) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 891806191083634730) (lf 1876069) (lf 1876069)) (node (lf 139104664527069) (lf 8559955859918876213260) (lf 139104664527069) (lf 139104664527069)))))) (node (node (node (node (node (lf 155653) (lf 1139548161054703836) (lf 738667308729532428) (lf 155653)) (node (lf 1319063) (lf 136349911810076) (lf 1319063) (lf 1319063)) (node (lf 68723570860077) (lf 117661569302606) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852630117) (lf 1004418177033715754) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3293453) (lf 8707610881700160389140) (lf 1138699)) (node (lf 10994736881380318609451) (lf 105564793733166) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 4899528713) (lf 122604673794056) (lf 4899528713) (lf 4899528713)) (node (lf 15906726091) (lf 120952655151164) (lf 15906726091) (lf 15906726091))) (node (node (lf 7600842263877932630150) (lf 3375425) (lf 8117369123332002562084) (lf 7600842263877932630150)) (node (lf 131954281660560) (lf 9297969755648862617644) (lf 131954281660560) (lf 131954281660560)) (node (lf 1695889) (lf 1062954524816015372) (lf 1695889) (lf 1695889)) (node (lf 17248952557) (lf 990907373118521426) (lf 17248952557) (lf 17248952557))) (node (node (lf 1543675913) (lf 3178861) (lf 8707908135768241799218) (lf 1543675913)) (node (lf 65424767508531) (lf 8265105214304626065460) (lf 65424767508531) (lf 65424767508531)) (node (lf 138003542139035) (lf 882795693293994020) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528440393833) (lf 747672308961034248) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4630585349) (lf 2056431) (lf 7231925394598193938444) (lf 4630585349)) (node (lf 4362346525) (lf 7379508363183486566428) (lf 4362346525) (lf 4362346525)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 882810542271004722) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3473693) (lf 8117369114535909539860) (lf 13624369291)) (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 1044909887320743944) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429734148749317144620) (lf 909834883244310596) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1187977) (lf 3260743) (lf 9003001990056021557284) (lf 1187977)) (node (lf 133602945179827) (lf 9298059827641410191404) (lf 133602945179827) (lf 133602945179827)) (node (lf 63227757748243) (lf 1004400583371014164) (lf 63227757748243) (lf 63227757748243)) (node (lf 7718199347) (lf 1098999268176199772) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537361547) (lf 3309941) (lf 891820483057057852) (lf 10537361547)) (node (lf 9076653869361651826838) (lf 7379562422871689527354) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567305453124927516) (lf 1044957720103157796) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445854497302812360888) (lf 828737102253850632) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 13221798021) (lf 8658034753) (lf 990868890009960460) (lf 13221798021)) (node (lf 1315079681447600132) (lf 8265006121918684200988) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12953526433) (lf 9298276029010826690656) (lf 12953526433) (lf 12953526433)) (node (lf 9076870068535266164902) (lf 1099000916571226162) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049483) (lf 3211559) (lf 990873288056471572) (lf 95118293049483)) (node (lf 130303739125901) (lf 123158187999296) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663117) (lf 1004393985764278284) (lf 1663117) (lf 1663117)) (node (lf 9298240007368016167084) (lf 1099000917779185732) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013723795) (lf 3277139) (lf 8707691958588081111082) (lf 12013723795)) (node (lf 33538661834773) (lf 6715425586424339398702) (lf 33538661834773) (lf 33538661834773)) (node (lf 5839151127) (lf 909808494965243924) (lf 5839151127) (lf 5839151127)) (node (lf 112434676557187077582389300) (lf 6789032397843495747592) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 33537319477261) (lf 7084252365015470014480) (lf 1062977062656868412) (lf 33537319477261)) (node (lf 136902151184565) (lf 9298140900131284402234) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826911) (lf 882796792805621798) (lf 1826911) (lf 1826911)) (node (lf 16846315707) (lf 1098953083654209544) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13355835527) (lf 3195139) (lf 8707908114877520871436) (lf 13355835527)) (node (lf 1324087980348203014) (lf 9298167905236374257692) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12027736550504451858438) (lf 860277697908342792) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9150666052579048063176) (lf 1044957721445335096) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3154255887) (lf 3227955) (lf 8707773011286746021908) (lf 3154255887)) (node (lf 16040452263) (lf 2031736) (lf 16040452263) (lf 16040452263)) (node (lf 1062970471896088716) (lf 1004410478438940684) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8855513644349823500462) (lf 1098987168514957382) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85771907383428) (lf 3408225) (lf 882803388063383602) (lf 85771907383428)) (node (lf 101716973740181) (lf 7379562419573154644020) (lf 101716973740181) (lf 101716973740181)) (node (lf 794697) (lf 1098959680724262932) (lf 794697) (lf 794697)) (node (lf 1135041812513980596) (lf 7453151213295266594824) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 121506840682637) (lf 109960827043856) (lf 8707854103567829532742) (lf 121506840682637)) (node (lf 138001260109995) (lf 7896134315027861192776) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 1098969576328912934) (lf 876647) (lf 876647)) (node (lf 68727329235005) (lf 9003056017858387312648) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 1161938600137375748) (lf 1056863) (lf 8707601870102859120652) (lf 1161938600137375748)) (node (lf 1269911) (lf 6862963500321660567580) (lf 1269911) (lf 1269911)) (node (lf 68723839311925) (lf 136353267253326) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852564517) (lf 1044940128319766570) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033271307) (lf 3457297) (lf 765693304540315668) (lf 5033271307)) (node (lf 102816082665643) (lf 100067638165556) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 891817738707189768) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 127558314950716) (lf 16846250187) (lf 16846250187))) (node (node (lf 1224988445433233416) (lf 3506497) (lf 8560118002699601379364) (lf 1224988445433233416)) (node (lf 63225610018867) (lf 9297978762848117375020) (lf 63225610018867) (lf 63225610018867)) (node (lf 15101190289) (lf 1098955282677751820) (lf 15101190289) (lf 15101190289)) (node (lf 17248952553) (lf 1044957723190165586) (lf 17248952553) (lf 17248952553))) (node (node (lf 3825377289) (lf 3309933) (lf 891813885987225656) (lf 3825377289)) (node (lf 65424633258023) (lf 102266795671606) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407790235) (lf 1004411579561197604) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528306077753) (lf 7231889363602151653384) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2483200005) (lf 2023647) (lf 8707664920497642422284) (lf 2483200005)) (node (lf 794657) (lf 100066027552796) (lf 794657) (lf 794657)) (node (lf 516143) (lf 136354475212896) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 891810589130145842) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559947) (lf 3408159) (lf 828743699323617300) (lf 15944059559947)) (node (lf 33538124898317) (lf 136351656640566) (lf 33538124898317) (lf 33538124898317)) (node (lf 1486237360290619402) (lf 1062972116733624328) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 139104396091627) (lf 1004418178778546244) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1812111379) (lf 3195211) (lf 801731997163995174) (lf 1812111379)) (node (lf 133603213598867) (lf 117659287601196) (lf 133603213598867) (lf 133603213598867)) (node (lf 1522279351986053138) (lf 1004403881905946644) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 16443662547) (lf 1062977062656868447) (lf 16443662547) (lf 16443662547))) (node (node (lf 14698111123) (lf 3187075) (lf 1062957271447273532) (lf 14698111123)) (node (lf 3825655861) (lf 9150449853951027707962) (lf 3825655861) (lf 3825655861)) (node (lf 1567320846489067548) (lf 1098983323445657636) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1153058410180968632) (lf 7748461248061741924360) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 2617319431) (lf 17249050873) (lf 7305793435686459179020) (lf 2617319431)) (node (lf 10773348927599370608644) (lf 109961632350236) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 178127595176005) (lf 107764958093380) (lf 178127595176005) (lf 178127595176005)) (node (lf 66528037642313) (lf 882810542673657912) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95117487743109) (lf 3326247) (lf 7305793440084505690132) (lf 95117487743109)) (node (lf 130303739076749) (lf 1638472) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832722061) (lf 860285394758287372) (lf 14832722061) (lf 14832722061)) (node (lf 7584211023) (lf 945864779774967878) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161436819) (lf 3359067) (lf 1062942977796046890) (lf 14161436819)) (node (lf 64324987412501) (lf 9298023799943902789678) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 1004418175557320724) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936103172250566708) (lf 8117197971152999383048) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 51131384569877) (lf 100065222246416) (lf 8560181070686570725444) (lf 51131384569877)) (node (lf 136351858475188) (lf 9298059838636526469184) (lf 136351858475188) (lf 136351858475188)) (node (lf 778319) (lf 909818390569893926) (lf 778319) (lf 778319)) (node (lf 9298289549712696230074) (lf 8560172030501967134728) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 7305658333200028598407) (lf 3293443) (lf 6789140490831622602772) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 100067101294636) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023109831) (lf 1004393985495842824) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465800) (lf 1099000916973879352) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3154239495) (lf 3424567) (lf 9003001981259928535060) (lf 3154239495)) (node (lf 12953444525) (lf 138553095848026) (lf 12953444525) (lf 12953444525)) (node (lf 12322848423038629232654) (lf 909832137485139980) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13577380161132323242088) (lf 990902981514461258) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 98966516703364) (lf 3162467) (lf 1062947375842558002) (lf 98966516703364)) (node (lf 134702322573461) (lf 9298023803242437673012) (lf 134702322573461) (lf 134702322573461)) (node (lf 1794139) (lf 860280998322323492) (lf 1794139) (lf 1794139)) (node (lf 7986896951) (lf 8707529810309797806088) (lf 7986896951) (lf 7986896951))) (node (node (lf 990879889489084564) (lf 123154966773776) (lf 9003056054142271029322) (lf 990879889489084564)) (node (lf 1126004372998078634) (lf 117661166649416) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892581) (lf 860288695306485802) (lf 1892581) (lf 1892581)) (node (lf 114852675792889672121417788) (lf 6272559594774731063308) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1138823) (lf 909407) (lf 6789167508031340363788) (lf 1138823)) (node (lf 1237135) (lf 94568469331996) (lf 1237135) (lf 1237135)) (node (lf 33538661785629) (lf 8265123242996786741326) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638241477) (lf 1098983323848310826) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033385995) (lf 3178773) (lf 8117333085738890510356) (lf 5033385995)) (node (lf 129205167038635) (lf 1474612) (lf 129205167038635) (lf 129205167038635)) (node (lf 110514274869385) (lf 909801897895477256) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 129757338239036) (lf 1941613) (lf 1941613))) (node (node (lf 9731956877) (lf 3195205) (lf 1044925280483246116) (lf 9731956877)) (node (lf 63225610002451) (lf 102266124582956) (lf 63225610002451) (lf 63225610002451)) (node (lf 1974497) (lf 1004392886789505044) (lf 1974497) (lf 1974497)) (node (lf 7986913395) (lf 1098993770618060882) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269787) (lf 3457393) (lf 1062950674377441336) (lf 1269787)) (node (lf 101717107957927) (lf 109963377180726) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 945860936114782244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554793) (lf 9002776794681489833992) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10000343173) (lf 1827007) (lf 7453313345080875483148) (lf 10000343173)) (node (lf 10805813393) (lf 7600896313666168111132) (lf 10805813393) (lf 10805813393)) (node (lf 1564847) (lf 138555109113976) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 1004418177570586674) (lf 16577798375) (lf 16577798375))) (node (node (lf 80999653353768227677749252) (lf 3522847) (lf 8117396136133673811988) (lf 80999653353768227677749252)) (node (lf 59927477723173) (lf 1523770) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698537163) (lf 860268902083624972) (lf 14698537163) (lf 14698537163)) (node (lf 139104396091621) (lf 1044942878508122180) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3422773267) (lf 3342667) (lf 1098969576328626214) (lf 3422773267)) (node (lf 1089973376486105234) (lf 136350985551916) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 133055538446547) (lf 122605479100436) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846315731) (lf 1099005867393450088) (lf 16846315731) (lf 16846315731))) (node (node (lf 8043618171440365453450) (lf 3416479) (lf 990902974870536252) (lf 8043618171440365453450)) (node (lf 8120639543) (lf 113262180548666) (lf 8120639543) (lf 8120639543)) (node (lf 16980353243) (lf 1004396186532397094) (lf 16980353243) (lf 16980353243)) (node (lf 8389615675) (lf 9002839845076273135624) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2617434119) (lf 17249018097) (lf 8707745985290935238668) (lf 2617434119)) (node (lf 125356406571173) (lf 113260167282716) (lf 125356406571173) (lf 125356406571173)) (node (lf 178127595151364) (lf 127558314950719) (lf 178127595151364) (lf 178127595151364)) (node (lf 13282196222757368004680) (lf 909828286174543928) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11611021453) (lf 3309867) (lf 8560172037099036901396) (lf 11611021453)) (node (lf 61026049810471) (lf 138551887888456) (lf 61026049810471) (lf 61026049810471)) (node (lf 1613965) (lf 860288693293219852) (lf 1613965) (lf 1613965)) (node (lf 16175194343) (lf 1004423676470984774) (lf 16175194343) (lf 16175194343))) (node (node (lf 3556941843) (lf 3539291) (lf 8560172049193664806954) (lf 3556941843)) (node (lf 31339638464533) (lf 100067638165556) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 1044940126843371540) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104933028069) (lf 6051198663690790535176) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127663781805736280076) (lf 123154966773776) (lf 9002920942854914785348) (lf 85837127663781805736280076)) (node (lf 33539064487979) (lf 117660629778496) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 990896932522786854) (lf 1827023) (lf 1827023)) (node (lf 68727732019261) (lf 8560181037701221892104) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 9740205138888510980100) (lf 3178761) (lf 8117306064141126238228) (lf 9740205138888510980100)) (node (lf 126456052433063) (lf 1409068) (lf 126456052433063) (lf 126456052433063)) (node (lf 1035941177416278150) (lf 1004400582565707784) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742763) (lf 108864469516348) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 3359035) (lf 6789167521225479897124) (lf 9731956871)) (node (lf 16174817455) (lf 138555109113976) (lf 16174817455) (lf 16174817455)) (node (lf 13893198023) (lf 945832893937762316) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200706664) (lf 1044946171204460618) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5838659603) (lf 3309923) (lf 8117450195821876772914) (lf 5838659603)) (node (lf 134702322458773) (lf 9298059832039456702516) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133398212635) (lf 1004400584444756004) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130775) (lf 6789140484234552836104) (lf 16712130775) (lf 16712130775))) (node (node (lf 270363) (lf 100066027552796) (lf 9003056064037875679324) (lf 270363)) (node (lf 35738222026805) (lf 138551887888456) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990887) (lf 882798991828877354) (lf 1990887) (lf 1990887)) (node (lf 141304224719085) (lf 7231790286609372577804) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1089541) (lf 2105583) (lf 8707628891700623392780) (lf 1089541)) (node (lf 1826959) (lf 9297933718055750565916) (lf 1826959) (lf 1826959)) (node (lf 95507501207548606221221916) (lf 131955757547606) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15906676901) (lf 1004403883919212594) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3326229) (lf 801722101559345172) (lf 11476770955)) (node (lf 1053944579064430763) (lf 136351522422836) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15638012101) (lf 990896930509520904) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930661) (lf 891820491177246788) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731940489) (lf 3342661) (lf 8560172045895129923620) (lf 9731940489)) (node (lf 11289920813158069854226) (lf 8265006130714777223212) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 15101141137) (lf 860280997248581652) (lf 15101141137) (lf 15101141137)) (node (lf 7986896979) (lf 1044957723861254236) (lf 7986896979) (lf 7986896979))) (node (node (lf 3959644179) (lf 3539315) (lf 8707854095871248138296) (lf 3959644179)) (node (lf 135802102669479) (lf 123157516910646) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555816989) (lf 990882084351082532) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956283577) (lf 8117369107938839773192) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 11074117765) (lf 8658067569) (lf 8707691942095406694412) (lf 11074117765)) (node (lf 15100813457) (lf 9297996768450533867548) (lf 15100813457) (lf 15100813457)) (node (lf 11806492703664705601592) (lf 9150666042126304673878) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 1044957721042681906) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652997286160605188) (lf 3260709) (lf 882786895388966932) (lf 9887652997286160605188)) (node (lf 11611234445) (lf 109964048269376) (lf 11611234445) (lf 11611234445)) (node (lf 1053962173398212746) (lf 738667311078342668) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16980484325) (lf 1062957271447494724) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 3539279) (lf 801734196187250730) (lf 10134659219)) (node (lf 31339638579237) (lf 9298140892434703007788) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089990970954113170) (lf 891817739512496148) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2007157) (lf 5460866824533992112136) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069845) (lf 3383707) (lf 1044950569250865212) (lf 51129237069845)) (node (lf 11511308769138242404404) (lf 123157785346106) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 15101304989) (lf 1004403883113906214) (lf 15101304989) (lf 15101304989)) (node (lf 16980599019) (lf 945830694041911304) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10134560903) (lf 17248821441) (lf 9002920912068589207564) (lf 10134560903)) (node (lf 1368103) (lf 119857237147676) (lf 1368103) (lf 1368103)) (node (lf 47834057990151) (lf 1004379691844468744) (lf 47834057990151) (lf 47834057990151)) (node (lf 136904835915977) (lf 990893079467360312) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11611119757) (lf 3457327) (lf 8560181044298291658772) (lf 11611119757)) (node (lf 11745452199) (lf 1753174) (lf 11745452199) (lf 11745452199)) (node (lf 15906611397) (lf 76972189777932) (lf 15906611397) (lf 15906611397)) (node (lf 16040943791) (lf 1062958376529264710) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182836931262867980292) (lf 3293533) (lf 8707854088174666743850) (lf 10182836931262867980292)) (node (lf 64325524299813) (lf 7379535397975390371892) (lf 64325524299813) (lf 64325524299813)) (node (lf 794711) (lf 1062930883168428052) (lf 794711) (lf 794711)) (node (lf 1135043461982863588) (lf 6789068426640514777096) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 121506572230805) (lf 98965710602256) (lf 8707908145663846449220) (lf 121506572230805)) (node (lf 67623924949035) (lf 138551351017536) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564941984) (lf 1044926379995160614) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889492541) (lf 8560280116893024223240) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 900799099506311300) (lf 3326217) (lf 6567788569145960087572) (lf 900799099506311300)) (node (lf 1400875) (lf 136350985551916) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 1004403881100640264) (lf 4899528773) (lf 4899528773)) (node (lf 8255266859) (lf 122609103093820) (lf 8255266859) (lf 8255266859))) (node (node (lf 13892706443) (lf 3522875) (lf 8707628904894762926116) (lf 13892706443)) (node (lf 105564794618000) (lf 7084333445201925619756) (lf 105564794618000) (lf 105564794618000)) (node (lf 8781650092016033906830) (lf 1004423672578670604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 1062972121162809418) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282159239) (lf 3228009) (lf 9002920932959310135346) (lf 12282159239)) (node (lf 1098977826827436180) (lf 119858847760436) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584825608357357895706) (lf 105014366797860) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781975) (lf 8560027915313891016712) (lf 16577781975) (lf 16577781975))) (node (node (lf 778267) (lf 113260167282716) (lf 778267) (lf 778267)) (node (lf 33539064504365) (lf 8265123239698251857992) (lf 33539064504365) (lf 33539064504365)) (node (lf 7315726437) (lf 1004411579963850794) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513900345131228) (lf 8707529812508821061644) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 90119) (lf 1153060609204256988) (lf 7231862344203410636812) (lf 90119)) (node (lf 1319055) (lf 138548935098396) (lf 1319055) (lf 1319055)) (node (lf 68723570860061) (lf 119860592590926) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 990896932791222314) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3326221) (lf 9002758786880050085908) (lf 1006739467)) (node (lf 10994736874783114616842) (lf 109962840309806) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 57729259986953) (lf 882810539452432392) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 122610311200828) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 3408193) (lf 8560090981101837107236) (lf 1187857)) (node (lf 131954281644176) (lf 6863008545114027376684) (lf 131954281644176) (lf 131954281644176)) (node (lf 16174932169) (lf 1062926485121916940) (lf 16174932169) (lf 16174932169)) (node (lf 17248952557) (lf 1004423677276291154) (lf 17248952557) (lf 17248952557))) (node (node (lf 188425) (lf 3195245) (lf 9003056040948131495986) (lf 188425)) (node (lf 31339772698647) (lf 8265123228703135580212) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003407855819) (lf 1004410480049553444) (lf 138003407855819) (lf 138003407855819)) (node (lf 8121147497) (lf 7231871349203642138632) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1409392645) (lf 2056415) (lf 7453286323483111211020) (lf 1409392645)) (node (lf 6509830173) (lf 98966515908636) (lf 6509830173) (lf 6509830173)) (node (lf 532543) (lf 136354072559706) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 882803389875388466) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3490077) (lf 8560090972305744085012) (lf 13624500363)) (node (lf 33538124898341) (lf 113261912113206) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 1044957718224109576) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314407980) (lf 1004413780731969604) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1319057) (lf 3293511) (lf 8707908128071660404772) (lf 1319057)) (node (lf 102816485367955) (lf 113261241024556) (lf 102816485367955) (lf 102816485367955)) (node (lf 63228026183699) (lf 828743699524943892) (lf 63228026183699) (lf 63228026183699)) (node (lf 111830139851395719213236274) (lf 1098999263142862940) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12550643867) (lf 3342709) (lf 909834881834975292) (lf 12550643867)) (node (lf 9076653868811560468630) (lf 7600923351756606799930) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861148) (lf 1062954526426628132) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153058410315284664) (lf 7231952413996934955016) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 7231862348606289805445) (lf 8657969249) (lf 1044912086343712780) (lf 7231862348606289805445)) (node (lf 1315106070263595045) (lf 9150449837458353291292) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 17248559289) (lf 105012756471820) (lf 17248559289) (lf 17248559289)) (node (lf 1908841) (lf 105015708975160) (lf 1908841) (lf 1908841))) (node (node (lf 10537246859) (lf 3227943) (lf 1044916484390223892) (lf 10537246859)) (node (lf 11611185293) (lf 136352327729216) (lf 11611185293) (lf 11611185293)) (node (lf 14832722117) (lf 860280996711710732) (lf 14832722117) (lf 14832722117)) (node (lf 1957999) (lf 909835989198389318) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 3178841) (lf 882798990016872490) (lf 14161207443)) (node (lf 64325524299827) (lf 98967723868206) (lf 64325524299827) (lf 64325524299827)) (node (lf 5839052823) (lf 1004413777510744084) (lf 5839052823) (lf 5839052823)) (node (lf 13724936103172250681396) (lf 630578718649188360) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 51129505521677) (lf 85771570872336) (lf 1099005860212703292) (lf 51129505521677)) (node (lf 105565532897460) (lf 9298167921729048674362) (lf 105565532897460) (lf 105565532897460)) (node (lf 794719) (lf 1004410480183771174) (lf 794719) (lf 794719)) (node (lf 16846250203) (lf 7305793433487435923464) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 9003056020057410568204) (lf 11208417415)) (node (lf 1324114369164197927) (lf 9298275991627431346204) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 12027736550504854511622) (lf 738665112055087112) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1117024664621465828) (lf 1062954527768805432) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5301739535) (lf 3277107) (lf 9002920916466635718676) (lf 5301739535)) (node (lf 16040452239) (lf 2064508) (lf 16040452239) (lf 16040452239)) (node (lf 1695823) (lf 891817738975625228) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 1099000917913403462) (lf 1974385) (lf 1974385))) (node (node (lf 98966516703378) (lf 3473761) (lf 909824986230259762) (lf 98966516703378)) (node (lf 134702591025331) (lf 105565196386356) (lf 134702591025331) (lf 134702591025331)) (node (lf 991329) (lf 1099000914557960212) (lf 991329) (lf 991329)) (node (lf 1135043461982748852) (lf 7748299118475156291592) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 121506572181645) (lf 8265069165716397735952) (lf 9003056051943247773766) (lf 121506572181645)) (node (lf 138001260109979) (lf 8043708267617806041160) (lf 138001260109979) (lf 138001260109979)) (node (lf 942183) (lf 1099000915765919782) (lf 942183) (lf 942183)) (node (lf 68726792364093) (lf 9003074032256896827400) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1106053) (lf 1007735) (lf 9002749775282748817420) (lf 1106053)) (node (lf 1269903) (lf 7084324429206577840156) (lf 1269903) (lf 1269903)) (node (lf 35738221912093) (lf 138552290541646) (lf 35738221912093) (lf 35738221912093)) (node (lf 6778560549) (lf 1044957720505810986) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885804043) (lf 3490065) (lf 7231889370199221420052) (lf 2885804043)) (node (lf 96218878664843) (lf 102266661453876) (lf 96218878664843) (lf 96218878664843)) (node (lf 7047028745) (lf 891787499385962504) (lf 7047028745) (lf 7047028745)) (node (lf 16846250155) (lf 129749620351036) (lf 16846250155) (lf 16846250155))) (node (node (lf 1224996691971784716) (lf 3522881) (lf 9002839860469435924516) (lf 1224996691971784716)) (node (lf 63225878454323) (lf 7084387488397454164012) (lf 63225878454323) (lf 63225878454323)) (node (lf 1843401) (lf 1099000914021089292) (lf 1843401) (lf 1843401)) (node (lf 1974505) (lf 1062964973599031378) (lf 1974505) (lf 1974505))) (node (node (lf 172041) (lf 3342701) (lf 945857082320977976) (lf 172041)) (node (lf 93694038668630720082395158) (lf 9297996782744185028662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675210) (lf 909832139095752740) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121131065) (lf 7305676339897124077576) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 4630683653) (lf 2023615) (lf 9002812825677532119052) (lf 4630683653)) (node (lf 4362346513) (lf 9297978754052024352796) (lf 4362346513) (lf 4362346513)) (node (lf 1581247) (lf 138553498501216) (lf 1581247) (lf 1581247)) (node (lf 7986798631) (lf 1004411580500721714) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957888523) (lf 3440927) (lf 7231952420594004721684) (lf 24740957888523)) (node (lf 59927477723179) (lf 138550679928886) (lf 59927477723179) (lf 59927477723179)) (node (lf 1486246156383641610) (lf 1098983321566609416) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16980484331) (lf 990899682979577924) (lf 16980484331) (lf 16980484331))) (node (node (lf 3422724115) (lf 3244363) (lf 9002812839971183280166) (lf 3422724115)) (node (lf 837769598330101906) (lf 119858310889516) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1522279352254488594) (lf 81368088805396) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16443662515) (lf 1062977070374420584) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627467) (lf 3219847) (lf 1098986069003108412) (lf 12550627467)) (node (lf 66524279136309) (lf 9298023806540972556346) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305051) (lf 1098968476817285156) (lf 15101305051) (lf 15101305051)) (node (lf 2056315) (lf 8117396129536604045320) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764803079) (lf 17249050865) (lf 7453367388276404027404) (lf 4764803079)) (node (lf 99517413499013) (lf 8043681221830785957916) (lf 99517413499013) (lf 99517413499013)) (node (lf 178125716103172) (lf 122608834625599) (lf 178125716103172) (lf 178125716103172)) (node (lf 108807751488355205487820872) (lf 1004410481391730744) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9731940485) (lf 3162411) (lf 7453367392674450538516) (lf 9731940485)) (node (lf 1062944631225090188) (lf 123158724870216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906463885) (lf 801717705861644300) (lf 15906463885) (lf 15906463885)) (node (lf 7584210991) (lf 1004418178912763974) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 3440987) (lf 7305793452179133595690) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 123156980039726) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951430) (lf 990896931314827284) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028083) (lf 8559919828922833928200) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 51131384569869) (lf 105562780467216) (lf 9002902928456405270596) (lf 51131384569869)) (node (lf 136352328261814) (lf 113262583201856) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843423) (lf 1004413778718703654) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 8707745983091911983112) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1122313) (lf 3318163) (lf 738671706776043540) (lf 1122313)) (node (lf 127005875364007) (lf 102266124582956) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044231) (lf 860280996443275272) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117024664621449416) (lf 107764957872188) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5301723143) (lf 3473719) (lf 8707908119275567382548) (lf 5301723143)) (node (lf 11745468561) (lf 131956428636256) (lf 11745468561) (lf 11745468561)) (node (lf 12322920488879339945998) (lf 909804096918732812) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792662171752) (lf 990902975072010314) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 450583) (lf 3195235) (lf 1098976173398392882) (lf 450583)) (node (lf 101716973625493) (lf 109963242962996) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133398278219) (lf 765702102982148132) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986667575) (lf 9002677715489687502856) (lf 7986667575) (lf 7986667575))) (node (node (lf 990879889489084556) (lf 138548129792016) (lf 9003074068540780544074) (lf 990879889489084556)) (node (lf 1126004372998078618) (lf 119860189937736) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925349) (lf 105014769451050) (lf 1925349) (lf 1925349)) (node (lf 139105067245805) (lf 6567707499954620760076) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1204359) (lf 115457138689183988937637950) (lf 765688906493804556) (lf 1204359)) (node (lf 1564823) (lf 8043555121041219354652) (lf 1564823) (lf 1564823)) (node (lf 68723570810925) (lf 8855419053356566134862) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638241445) (lf 1098971775352168490) (lf 15638241445) (lf 15638241445))) (node (node (lf 5033517067) (lf 3227925) (lf 8560054943508725055508) (lf 5033517067)) (node (lf 102816082649227) (lf 117659824472116) (lf 102816082649227) (lf 102816082649227)) (node (lf 15638012103) (lf 1004413776705437704) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930667) (lf 134153237332028) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731956873) (lf 3227973) (lf 1062939679261163556) (lf 9731956873)) (node (lf 63225878437907) (lf 9150422824656682041388) (lf 63225878437907) (lf 63225878437907)) (node (lf 1843345) (lf 860278798225293332) (lf 1843345) (lf 1843345)) (node (lf 8255348851) (lf 1099000918718709842) (lf 8255348851) (lf 8255348851))) (node (node (lf 1946378259) (lf 3482023) (lf 1098979471933276216) (lf 1946378259)) (node (lf 101717107957911) (lf 113261912113206) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 945846088077295652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775554745) (lf 6789203534629336137736) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11074084997) (lf 9445859000902036996286) (lf 7748461250260765179916) (lf 11074084997)) (node (lf 12953329821) (lf 102265050841116) (lf 12953329821) (lf 12953329821)) (node (lf 1581121) (lf 8265123247394833252438) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 990896933328093234) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887580933094851559428) (lf 3178789) (lf 8560117993903508357140) (lf 9887580933094851559428)) (node (lf 59926403915789) (lf 123157785346106) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772377291) (lf 666609717040283660) (lf 15772377291) (lf 15772377291)) (node (lf 16980517101) (lf 1044942872669577284) (lf 16980517101) (lf 16980517101))) (node (node (lf 5570256915) (lf 3359055) (lf 9002893904764476096550) (lf 5570256915)) (node (lf 1089973376620322962) (lf 8265105209906579554348) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 119861130453138) (lf 882810540257738772) (lf 119861130453138) (lf 119861130453138)) (node (lf 16846315699) (lf 1099008064269221996) (lf 16846315699) (lf 16846315699))) (node (node (lf 1286173) (lf 3506557) (lf 1044946171204288572) (lf 1286173)) (node (lf 4362543157) (lf 8265069188806141919290) (lf 4362543157) (lf 4362543157)) (node (lf 14832853149) (lf 860285396503117862) (lf 14832853149) (lf 14832853149)) (node (lf 8255332411) (lf 882780298319200264) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 4764917767) (lf 17249018081) (lf 9002893890470824935436) (lf 4764917767)) (node (lf 125355869642884) (lf 8265069172313467502620) (lf 125355869642884) (lf 125355869642884)) (node (lf 125357748953220) (lf 134155384815679) (lf 125357748953220) (lf 125357748953220)) (node (lf 13282196226605860044872) (lf 1004413779926663224) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 95118293049477) (lf 3326251) (lf 8707745989688981749780) (lf 95118293049477)) (node (lf 11142328850567594852390) (lf 1687630) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1941725) (lf 828739303625916428) (lf 1941725) (lf 1941725)) (node (lf 16175194319) (lf 1044943978019749958) (lf 16175194319) (lf 16175194319))) (node (node (lf 29139004465171) (lf 3178845) (lf 9002893906963499352106) (lf 29139004465171)) (node (lf 64325255864357) (lf 9150404814656219037748) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 1044916484390510612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028021) (lf 6124985639985762959368) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85837127663780156267462668) (lf 136349106503696) (lf 8560280149878373056580) (lf 85837127663780156267462668)) (node (lf 67624059232307) (lf 119859653066816) (lf 67624059232307) (lf 67624059232307)) (node (lf 1843297) (lf 990883183862710310) (lf 1843297) (lf 1843297)) (node (lf 70926889558125) (lf 9002902895471056437256) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 110510650499207) (lf 3211529) (lf 8560027921910960783380) (lf 110510650499207)) (node (lf 126455515504774) (lf 117659287601196) (lf 126455515504774) (lf 126455515504774)) (node (lf 1035945575462789254) (lf 828737102455177224) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449960523) (lf 108858027065404) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745239183) (lf 3391803) (lf 765702100633337892) (lf 11745239183)) (node (lf 12953428113) (lf 6641611587432091074604) (lf 12953428113) (lf 12953428113)) (node (lf 16040714439) (lf 1004418175020449804) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107241) (lf 1044957722653294666) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838921751) (lf 3342691) (lf 8707746006181656166450) (lf 5838921751)) (node (lf 828761849185206420) (lf 113261777895476) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 67626072694859) (lf 860288694903832612) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130743) (lf 738665109706276872) (lf 16712130743) (lf 16712130743))) (node (node (lf 270351) (lf 102265050841116) (lf 9003074078436385194076) (lf 270351)) (node (lf 35738222026797) (lf 8043744296414825070664) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 1004410480452206634) (lf 1990891) (lf 1990891)) (node (lf 141304224719069) (lf 7453151215494289850380) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 872488965) (lf 2105567) (lf 9002776796880513089548) (lf 872488965)) (node (lf 8191210140627507527822) (lf 6715425576528734748700) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 95509714830349899919687724) (lf 136353804124246) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16443547845) (lf 105015306321970) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3277083) (lf 7231925398996240449556) (lf 13624254603)) (node (lf 1053937981860438154) (lf 138550545711156) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13490495625) (lf 990866691188293640) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930605) (lf 891820484734795844) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10805715085) (lf 3162439) (lf 9002893903664964468772) (lf 10805715085)) (node (lf 11289920815357093109778) (lf 9150449846254446313516) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1080987069697294480) (lf 1004396185324437524) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7986896947) (lf 1062970471157170268) (lf 7986896947) (lf 7986896947))) (node (node (lf 6107389979) (lf 3178869) (lf 9003002001051137835064) (lf 6107389979)) (node (lf 7010591510958326464662) (lf 136351656640566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 1004423674189283364) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641238713) (lf 8560090965708674318344) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13221601413) (lf 8658067553) (lf 9002839847275296391180) (lf 13221601413)) (node (lf 15101075617) (lf 7379562406379015110684) (lf 15101075617) (lf 15101075617)) (node (lf 96718788228421268288241696) (lf 9298167939321234718810) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 1062954527366152242) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720907) (lf 3309861) (lf 891794094777925652) (lf 86321394720907)) (node (lf 15906218155) (lf 113262583201856) (lf 15906218155) (lf 15906218155)) (node (lf 1663173) (lf 1004392886252634124) (lf 1663173) (lf 1663173)) (node (lf 139104127590573) (lf 1062972120760156228) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403094675) (lf 3162451) (lf 7231925411090868355114) (lf 10403094675)) (node (lf 31339638579221) (lf 9150593961442522431532) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 891794096455729172) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 6051162634893771505672) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 18143888187405) (lf 3473791) (lf 1044956066809086012) (lf 18143888187405)) (node (lf 106115288719541) (lf 138550948364346) (lf 106115288719541) (lf 106115288719541)) (node (lf 139103322218653) (lf 105014501015590) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 990866690986704904) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11208302727) (lf 9482761497348356702400) (lf 8560280119092047478796) (lf 11208302727)) (node (lf 30239724199943) (lf 123155772080156) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736550504854519879) (lf 860268901815189512) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136905372803301) (lf 1004423675531460664) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 6346382602072256233604) (lf 3506479) (lf 8707754996888236507156) (lf 6346382602072256233604)) (node (lf 11745452175) (lf 1785946) (lf 11745452175) (lf 11745452175)) (node (lf 14832672909) (lf 122604942229516) (lf 14832672909) (lf 14832672909)) (node (lf 16040911055) (lf 1062958370959122502) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516339626131) (lf 3342685) (lf 9003001993354556440618) (lf 99516339626131)) (node (lf 64325524299797) (lf 102266661453876) (lf 64325524299797) (lf 64325524299797)) (node (lf 712777) (lf 1062972117538930708) (lf 712777) (lf 712777)) (node (lf 9298276040563618513076) (lf 666607515668217864) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 121506572230797) (lf 8264952072126085890064) (lf 9003056050843736145988) (lf 121506572230797)) (node (lf 94905178124558541550665754) (lf 8265123235300205346880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 1062954526560845862) (lf 843877) (lf 843877)) (node (lf 70926889361469) (lf 8707854069482969071624) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 109960357789828) (lf 3178765) (lf 6789149498030877360148) (lf 109960357789828)) (node (lf 32438747504683) (lf 138550008840236) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259987013) (lf 74771019038728) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 115461539381308) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222791) (lf 3277117) (lf 6789203550022498926628) (lf 11745222791)) (node (lf 131954281660588) (lf 6715425585324827770924) (lf 131954281660588) (lf 131954281660588)) (node (lf 1695945) (lf 1044940126306500620) (lf 1695945) (lf 1695945)) (node (lf 1974511) (lf 1098989372571549770) (lf 1974511) (lf 1974511))) (node (node (lf 14429642887) (lf 3260777) (lf 8560280139982768406578) (lf 14429642887)) (node (lf 1098979476296204436) (lf 123157382692916) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510733439179) (lf 90166329311268) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781943) (lf 8707601867903835865096) (lf 16577781943) (lf 16577781943))) (node (node (lf 778255) (lf 1277980) (lf 778255) (lf 778255)) (node (lf 33539064504349) (lf 9150593976835685220424) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852597349) (lf 909832139498405930) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609606975724) (lf 9002677717688710758412) (lf 1153060609606975724) (lf 1153060609606975724)))))))
set_option maxRecDepth 524288 in
private def p41469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d7c7a381cb1f7d4dd602f9321806a01e25d6c61d0592095a523c623264128ee39c8bac94372c5c5238a3b07ee286a9b9c1a5018a07a29b8c84f0d721ffa5d6c14d0a712c5e5d68b1f07f22c5a9b7c03d059a095a9b6c03b26d70af404143ef88620fba9b4c03700be01e246bc90311ad2ab656383b115594d9e0a1853aa6cb00d40b29363802e01e29b0c05f04f14d7e2e885d30a694d76320863d106d2eb6201840f17594d6e0a18538a6b31f041f753578cea0abc95952d1909e4b42224c85308914d564c0887b92c221ea9a9c03500fd4d4631c8274a4b31bcc46cd25911b14d3e07282da8c5f18bc38f838d0bd609ac439897687e310c41f8534d88621f041f8534b834e07ba9a4c691014e0a829a3c62106d6096a9a2c6010ca94d0e37086dd0bf14d060458288a65b0ac4996520da41a129299fc56917f14cf62b0855d0abe2ffa99dc48d172718042294b6ba49e21fa5abcb9316d62d4c1dd8b5696d70ec41da8b6aa67301040b15337904620643d543f388621cac39783f2a46f19fc91b9330a66b00ac997533388621cac39783eca663025c144532f8c0e1152996c6070cea022c0158289119e115248dc96112354cae311804504b1226e4b0889aa6531c3437e8836a64f00f41295325807a096a991c91d113b240c44e5321808a095a98fc5f30bea1f32909c64324254c76308863925d54c6e4148825104609bc1d3821505d52346217885d047e1122446c85310051db611888470b8e1b3c21680e507a6258c4b389bd132e22ac46c89bb111a265498c82db021e044437886f304fa18b4026808b003e19d42fe828911aa23444b089a910da25c4463800d0bd609ac0b9876d0402205c0ca87af07e14c66367842d01ca0b6298bc841087d4c562e388470bb54c4e1ba9302a48718149215311a49e22da987c8e311294c36975884d106d4c2e2ea85d308f14c263cc87a1106d4c1e04b828691c726b4471530586de4c0e0208258a603053429e439188560e4243bc87712294b5e21392d6a5ff009422852fd80ca040c23c52fb80d64be61728276a5ef0e5490952f585824b62979c5d3242e006c0d1821ea5e326f446c41d18b8e176c0e892ef92ca228e4da88a2a5db496449b52eb8f7a1eec2fc52e98d121b92973c42f08914b96309879f0ccd4b8e0fd810e8b731efc2dc8802a5c3066c2be52df8b8e08cc96b85db121a25a64b58968a5bb185c96dc2c725b300f412b52d78466110a96ac03b24a2006a969c7b9033e0f7a968c6d3106d4b3e2e884310f9620da0f9c739029a0cca0f8c1f1040607ca959c5eb25661aa2966c34d025e0572965c60304954b26318805908c94b1e1248075117221de4d78876a58b0474961c4a300f94b064898452a57f0b4408383008f5b1f0441b47a98f5a206c3d452bd931222ea95dc1b702c54ae63f086a8a56f218c48952b58bd64ace4c289ad12d94ac63f0874aa55f00a415b824ca55b19cc35252ab836e0572954c35d054e0932953c67505621a92952c12500f14a8e08e8078a543037c0ed81e1043d4a7e22886a9253b245c4c4c9a913114a6e1ae928f8fc61d2a467d28f119d4a66155824890df246c43788bf04914a5e019928290d721ac4d1874aa52b1e040c083a2a527049403e5291916e0922495c92b251f26b4489528d802a004403e528b925626b445b528980560aa4943c60f04914a1600a80112507047403d52818c1649fe0178454a4fb1cdc3e58334a4f704c40ae52798c1a0d8412652778f0206042a9488b8fd604444d989b5111549d60ae88bd1133264444c5273925626b443f52718f2a1e6c41b526f839602f20b6c61704a9059e0b6801302cd020e04e80de8103020c0078080a4db18e4935c39b0d57019c13c46a78d5617843535269a4a2058a933c6730d5149968658371215948b6163922ca4c717e4372872b106d498604e82dd053d497e0b1801924a2047c06f5251827e04f410f48c3a4a2230a87cc5d50dc613f2403c2af21f120164028819100d492e1b6920a919b0abc925487390e62332493c961124d497616e8300a45f48bc467525b902e1bcc4dd9259937a264a48fc9ad1255218e431891ea4af05040b452558002494e3168268a47f00141a3923ea4a326b44bc524f935a233a926c01902d5492e00192498cea0a1a923c6750ce645424a2c86b128925ee315846290cf219c4bd524582860592921c7e30d51490600c8164a47f0f5438d831e91cf21ac473492190ce248291ec36f04a5250e49789a9128548ee30b8256a473125c3345237895e48d649988d4a467127422b5231925648be4d68984a45b0b2482a522b907a1bca462c9af118948a63878668a44f05040b5493390de24ca912c9ad1185488e47292219352234290fc62d0ca948760a1816aa437259c90cc9971119485e0bd817f003548560be81790035484e03582788883109c220521181420b7c151520f86ca1d9e0a083328ec31d9c2f8876097270ee41db83ad1725483623b84ff08f1482e0a092098e5e0cca903c205041a07ba900c5ff0f1a1d0a8ffc207041e07ba87fd0ff240247fa902d023200a0d2c8255201a402446419e916ea1ff43fc1a9833b069e4422901c8211032069c1f7520186820d5c88051ffa3fe43fe900834706ba43fa900d10f0686458a8ffd10b22c20d2c8cb51fd807605aa8fdc233087d) (ReplayFast.packedGroup 6 0x51b61298255002217bc14f546b8c3a096aa34c6130ec5519e9ee92d6a8cb11040ea9463914e2432a30c0e7021d517e3738304a8bb5024229545b80be006a9a6c28d269950660cc9418a8b3068c0d2801aa833101ca0c5457835207baa2ac72d26b5514e90c88aaa8a3264c378544f834e4d32a19c6cf01ca24f449b889111c2264c98c9433021d513640d88231005512e3549449910e263aa23c0dd0d8607c49a581ef100620140d287bd2626511615182cea8871f04401544190820fec9fb543f828605a2a1ec779106d50ee36884eea8731ccc41b54378da20b62a1ac237269550ce15886f0a863010412d542f8caa50b643388b8a85700ac05d54298f7e16c4401542790c222dc126542581ca1b3c97053f188264fc2a11c82b05d550862d0883f0bb5507e36187c110a250762dd8802a7ff104c9ff541b833250663da83e0a82f1a1c14e54158c3e115aa09c84108821fb4a08c977120d503e13f83e0a81b01cc088540b84664ee24c3c867130d5026460891ca80f4bc44445405a42a0e92a01c0f109e150062d080cca7ff08942d093b8a7fb1f2c2cb52ef832e074a066c22701664eac977896703f6486408740c1819a030400d53d78d9a4f5a9fdc0e709e2121c37953f98be20cca9fbc44127ba043a4dcc99b0de1228e45188ac915322a44dc53c383aa4f0c087457d833e15f29fac05f04ed4ef69de85daa7e718e413b53f1908211029f7c61d04a94fb60d48594a7d7190c23b53e98c124f9e15b92af27cb4af435452ef844e4bba9efc83d27be4eaa405c1b30f96165237ac82b0aa91bbe37a880b0ddd4f8e11293e0a7bf25944b3897713224f7a9f0c84908814f7e3f688110de14f76447890ca7b7212c22053d9806e0962977d3ab25de07529dcc84b27714f5e07384eea7ab2644379499b921e266a9e9c86112254f4601b93aea79f176c9e6c96913314b7e96f8110a79724dc44453c9824a02029e3c6d105b54f1631c9360a787486445253c1928a24629dfc7b30af54ef63f6897712c94eee9d5921b02214ee622093b7921a25a42ed53b5923622ba9d9c8d711614ec602093af8c2e09629d0c05b00ba087a9a7c86d115d4cee02e839ea62f184433352e3a5c60752983c20112e14b8608786f125bf22444cd52d18066037c966c01500f14b1e3059398a58b18449bc52b988d21552958c0e702214aa601b8252a543053439c8334a537003c00b816a8edb10c43b652798c164b0292fc03b24bd49be01d92a083a3089c0e8523780464b1a8fdc02724dd2ab630292b09387183494d49c18c0a4ae24dfc42725bd26f621893a09377009499d49b58f7a4b424d9c097246d26be216934e935b4dec55649a9884e4c5a4d1c67f260d26762e492e0932f00b493c49958c1a4aa24b5c02f2599258601992c48887109c22142d9885a0b622edc5c70bb50e4e215839285b710b416d438f88560e3a16bc42d05ad254e21391fa887f109c21f443d884e10f2488c02f089d15f62e4857c89df1734277489f9222227a487c911121d23f648888fc91c32444470489192222242100c96b0401229e4b588a6927725ac49d490392d6254a447c96b111d0036481800c9203240c48048c192062302443c903110d21f6481887c91d7240c475486d92c221b24aec96112b922164b088849323265c4ca4939932e24e246ec99711b904ee4da813a92ef26d44d948f7936a23da4b7c9bd12dd21c64de8870929b26f44a64937937a24da47ac9bd11e906864c881a092eb26444d1495b9322256a4a5c991129523fe4c888fe91e72644479495993522562497c9a9125d22064d48880929326bc4a448b3935a22ca430c9ad10c124fe4d6893e902f26fc40b49739386205a4b8c9c1102d25be4dd88168e4f267439345eb92e617aa4b6c9710bd522d64b785ea916725b42f548b192ee17aa457c9750bd508064598200915722c4100489f916a0802449c8af040121c645582008343227c0d0413b912604ea006c871001921b6436800c90d321a4006486590ca0032430c86100194eb627a84bc87bf10a41ef43e188520f822bdc5c90af513b62e684ec89e7173427944f18b9a13c29bfc43126fd11262178448a6b310c49ac52f78c864bda9d5c23126294b5e42592d6a66319fc99853018e724c02957c609255d4b4e21492d2a47b010491e42eb886a0baa27ec5d509f9163e2e8858e874310cc1d043a588660e921d3c433074d0fb621883ec87d710c41f545578ba6155a2aac5d30aa9154e2e98552873f10cc1cf43a388660e8a2a7c5d30a9d15462e985508bbb173c2ee45978ba2165a2c9c5d10b2516462e885908b2b17442ca536f8c3a4dba989c621262549de2e99276a52b10cc94a53a9806a4d8c0b153a78c261d7a97dc64325f522b64568200a74b00bc22953a382ba4c8c22949ab8c26199c2fa875e91db26ac47653a1851a0faa9cfc1a703d14e7613982752737003c2f68258a7331d249cbc453272b246c4d2539385be4e46050829ea71f226c4d2538d80be01ac252538b80d6190c23c538981fe03ec00d5387957a0ec45525385806e4d842f68256a70718e491d800f04f14e0611283f90332074a335c6110cd522a648888a8a6ff1f041f6537d8072115a36ac6d50da617e29bdc3bb26ef0ed45514f69a6ee3da40e681cf1e793da67b481c91e994de631c8666a6ef)) (q (ReplayFast.packedGroup 6 0x282c6b48c6b004636fc13f83392aae544415e82cb1b66377c1ea8609049a22dc45e924f11fe4cc420f8dcb0fce13346ea555798d63304aab955b886210bc5585557941635a40118dbf07aa36ccaaa81072aae377caacc2bf2a8d555e5058d6904fe0ce430492af2a6e22fc45d8885131202f420386a8aaab10d42179518aa97264c37942d78d9e0b5c4708972aa87377c6df8829104210bcaa18de2aa2310c42178b0f163e5442505d54b1415554e3108256aa9f1f8c5a1554582360bf258fc431086a547a585c29d053617bc008825694173304aa78dbb2a8a09fc2188209042210cc2178dbf163e2c2c1ba8d1703d207245058a0d141e0ecc1fd8a1b0eae2872585d545198236fc58f820904222c2c68b81e92aa307244f84b0b9bc655146608b1f2a9e36ec410882f008255446ed87a50f1a2c2aaa8d54524752c7e15c82ad2a992c2e219842f163e0ec4585554faa8a09fc1b8836306de36fc6f18db71a2e552c660954f148e370aaa7c1c90e3604bc13f833912d6225444c88e312320c7c99a83d52a9b377caa38db2aa97551421a842f2a93048417e5547886210d4a0b554584fe094496d95451a2e330413f824f041208445d682bb1b7e07a46d981c92a8e36fc6ef827f105210c4410842f14620f546db836b1bc61ffc3f18a48aa8f36fc13f8829086220844fb83d507f636dc503836b0ffd551613f824f105210c4410837506d2378c6db8dbf175a0aec6ef87ff1b662aee3f183d51575550e3ff87e3159155061639324aa7f1cbc198553d8c3a0b34992553b87f22d8aa9cc08b017554de21884350ce219cc15180a71b9554d615d825aaa671f3c3b2553187aa19d49a0552f910222eaa94ca1f0495548e0f391fc9443288c51083fb1451547e04e829aaa1b121c315804f08c9542e30f937caa0f11fc3159344aa0718dc23b4b598e4a04e4296427f8866542c13f8db72a062a325a2c24d143f1d244ba88bc84ff541c6b48433085e543450f8433086a542c5a2843116a2541c6b48aff04fe36cc14e829b0d0e02745a9cddf056e330250fd50b1b7e10cc2178b5308622d44414882107aa0fec1fc8db316b2287c15f95098b82200aa83d50b086210cca968db72a0e1884a84825516a20aec6df951187aa36caa83d52d1b6e548ca858433085e378ca888d172a3e54a45a9871b063a238c4cf87490776541aa96c43108660cc419785f12a57004c12c5529aa060d346db55119bc610c4219842f293a0104a888db704b20d0430b8dbb2a1f543c1e45523aa46549e6b4860f0c12370ca92c4d31bbd548e2fd932b04aa370c30382c91bbd5476250951caa1710cc21783c72a15548638d8748aa3f10c42198129025e0cbc6db545f820e517aa85d50b085e54546dd551d8c2a4df2a8dc435085e0494a8cc70f0609545e3969366aa2b0ec45485513886610bc1e355119bc610cc217804104b2185c6ed950f153a0f243c68dbaaa1f2084219882f085e0f1c3d2550d867a541aa85d5031b6e542c6b483431b7d542ea818db7086610bca848de30682541aa84d5031b6e10cc21793131a2e0cfca83c3c71b75541601b862104b1540e218843306620cbca4e85f10e5e004c68b82591bc60d846b45501886610d402f8272a9ff1b3c37854fd88521ed44b754a5840e083ca5254fba9f62d941fd8b5ca9f710042068ba4a9f321249fbc22f27ed53de5128b75080e2d72a1cc737287153d60168244a87703c4a1d54f381a608d40f754f189124d12a77c1b30f96164a07ac8570f4d03ce07980f5003553b642b94e0a9d74f7422154e98332539e3da83dea9cb1dfc1d354e3907e166c2ed54e184721772a30c23128c123e647688f8a9bf230445854dd8b422b9aa6dd21500360c8c1d154d98d9a1bc2a6bc99111494b5604e92d4a9ab167c617533f876a05bc3b48392a3434cfc8d0878f23f14cfe3c5879323454cf62b08c1a98774cf499f8c3aa9a31594a684a178b36168450b54d38302155a9dec7b3277953462ae856717f5051e0a58147043d533e24f803900fd06960f7934b034a0a82a66c56517e5532e251866ca993167c25854c78862069c10f54c5834e0fc2a61c1a9096e1652a4cc177293153061b49430a97f0ce4a4e90fe920f23dc48354bd813a52eaa3fd47f08a152ee343829ea7b708cc9ed457d8f7215f2a5cc72f0ec55146305844d1232245c4ba89890e8617a438a87170d5219be4b794508cdb19b42f6866ea5c7088c44788a725c5508607382232842486e90d810ea69b069c9a654b7851a0fc2a5ac9450a5d514ea29810ea96700cc06f54a9a95206b419754b18c321d7aa57c04d04d552a60f994a9066152b60ac822103a51fb63d987eca92352440e954ab90461dec3c0935b0b2552a639b8592a94f00d403d54a581ba07a2a51c30b25a5528618583dea93f2664378549d82820cbaa4dc1810aa94ef641f93bca9331dbc1c85497907a088c34f80b325c1525644f893ca9270cd41d148a991520752a48c8a711f5523e47b88da9147228c0e953df8d3e4f7a9a7c04d0c5a4d3aa46c03b0105522e01d80dea913219c45a548781725216443891ca9070a2402692ef90da23520abc15725dd52064978868a8ff1954a3ec867122951ee3e4829507e151e601a93a1003551de01a9475a74201e2a39c1a90b6607baa38c5ef0bee1d8aa37c62104a9) (q (ReplayFast.packedGroup 6 0x10bc4d683cf1aed54564ba8748951b54545464b51886210cc21783d516b60ec45a855918f062d5c1e58e4cab1717dc3af4ee3867256047718d832ada3892771c3392b023b8c6b995871aee543c77183392b0235ccac58d11068a35f2ac5ccc11b125404632804f004a368423f862b042e20bc2aa84531226218c232854128aa3652ac3c33b1af93b8e19c95871dc60d0cac5558f801e563600b8168ab1700c46608e8b1cea11fc229956b28bb54046404ee3ab023304771945d1c755626a808c70a8bb5624018945d0491562615295471bd20a9c70f545d88fe5172ac3c3392b021cf41a583571c36543e219842f2a1d517e45f88b910f6219c03a945f0ca55616a2e824aab0710c4219843504e6005c19b85f504e94a666608433086a38947158d731c7e09ccac185f3006210c421a801500be0a8c6388de92ade4a62ac1c433086a09d2ac0c431086610d4198832f0bea005c13d557f886210cc760953f1c493b8e21884331c5654fc771557788fe1234abb557d813a0a8aabdc08b017155e6a808c86aaef54046465575aa0231baab9d50118c955c60908304aadf121c45f891b25fd55b61a18e6eaad7008c3158487009e10d4217891d122a21f4460886700ea09243298107054a1b9c1815569a5960d0c7485567886210d4ab2c691014e0a8aaafc5ed04e95226a448654aab719d44594b5396a603a2aa1c89b02b954de219842f1359549e33f84aeaa4b008c0108d10aa23339c69e81cb1da153d62b38c369b9717fc1a68dcaa9932514492542f8c0650bc9654ddf8c1a0d2c1254dd58b9a03c41004865924221926e5c71b01d9370e3068f309ad321b445f4cc1886610d4321806b04f52d4e219843526a1282e33187a287af17cc00a827a84ff182412692bd24cd03a61eb8dc301d237545058d6916a63304014827f116e22fc45d891f110a262426984bf1bbe372c3049537056e499c9f8c08d299202ea13fca0b1ad22d4c66083d71b8609fc19c92af2a492d4e1eb84d51b8523c621a842f0e120b2c090830287af282c6b480310c1e09fc19c8455123a230447840e996a616641eb80e9141635a413f833909a2135c26c84c11b86377c6608dcb0c1e00c4a9b92af011a22dc45f88bb123e22144c484b101761aa40cd822508264fc4a3181d29bc702346edc8bf1ba3221405d4dbf80c24a4a6ddc541183d36de3018031091251741264db38c56117a635c0970cfe12c2625c08d01750f5eab383d71baa31ac45e897504fe0ce45058d69005a22fc44d815d189636dc6f18db31bbe54dc45d898916a603a46df84130d5136de074827f0672557c3a584131b7d36ce5058d69005a559c13f833907ae375463588bf1136057407484310ff636fc68bc3f908262efa625ca0b1ad20f5c6258dd498d72d4c5058d69005a09fc19c824d1897183c3048dc309ba377a1ebd567141635a4016827f0672312c1eb88be9897282c6b4827f06722d4ca7a48f38f3e0f3a478cb5304990f5e44d88f102b90ef630f849f26f90e160f581cb14bd03a60748dbe85af018494140ed8f161d22074d55b141635a40768ddb0c0609fc19c8b5305ae00b412688bf1136559c0ae83851bc6282c6b480ed1bb6180c13f833916a60b5c016824d117e101c0744385941635a40768ddb0c0609fc19c8b5305ae00b412688bd12ea22fc44d8151086210bc39e955f06fa558c6e8927b03921d2c4e18cc1080e377c1658b0e85af09fc68b82d706e6378caaf83651b6e36fc5a98a0b1ad203b46ed8603067210c421a842f070a091caa18a71156222fc45e83d5110a25d46d987450d0e0b1420382a31982021401480ba870b10cc217956485af10cc2178dbb26f610d4217955b150a09fc635836d1b6e36ec19c8a0b1ad203b46ed8b530c06091c45e88f3077a0e146df842f07ae0f545388db304fe282c6b4833916a603b46ed8603048e22ec4c48c4b084a0afc6ef95370d4a1bac16b4c6b81da376c6dd8821105e10bc6f187a50f1a2b1a5a9d5111b7d03b65058d69086a10bc07682a516a636cc15593771bbd2d4e1528a0b1ad22c7caa38b5291e307346df40ed81da282ca9340ed941635a4635802d04fe0ce412688bf2ad2378cab580e99136559c5058d69005a09fc19c8c4b086210942198435085e05741108bdd17522d2c5c88757033205bc5ed933f11e2080407680e910d955ae5058d6904fe0ce4635802d049a22fc44d956702ba10c42178ba9080e36faab4ca0b1ad209fc19c8c6b005a093445e89752abe55a46ea874b0fca36faab4ca0b1ad209fc19c8c6b005a093445f891b250213446e1555f8e36557c6db5567826204bc6e895631b6d55963c183ceaac710c42199561829a1ce419b555f886210cc3898719066e05346e84c6b98d6345a9bbc70305fd31ae5058d6904fe0ce421884331b7e54446358db706ca0db40a08dbb1bc60cdc30687132abe558412688bd12ea4ddc3a45561941635a40148031198213846e15377886610bc9bb555f98d636dc218843302820cdc2f887130bea282c6b4827f06da378c3068dbf2a220ce46ef95370fc6557c45e88bb12ea26243a286a30f061b9c333555f941635a46f1860d1b7e544413f8339048d54de33a95371b6555761229557aa5e02e2635cdbf2a22546c635554d800600141449223063d54465058d69054a0ad4153954c98d7) (ReplayFast.packedGroup 6 0xa40188c8709aa3162aafd50118b128be074950116a628bcaaf84db1e55557e05e8b5301d2557c15282ab2b51557e5a98ca3145e557cacf8eb524b2245c4c482cd086a10bc35286e72ae1567e26a8a2eaabf02f41218b532b4e18242708f2a945f2d4c5178f2b2b3e2d4c67f955f017a2d4c07482a5055256a61eb8e0cab3f2d4c05e824309a6569aaafcb53145e3cac05e8ca3004609245a988bf123649642698eb4a4b302f4011955e945f2d4c67f80bd1946008c30482b7059a28bc779808d24b222dc45f88bb123e221448d8989096202ec354859f1e32134475a955faba6114292cc0bd056e1824623c023049128be5a98cff2ace38345a980bd1946008c15b8609059a092404588b7117e22ec927888513120a1c05c86a50d521b3c41e9259135d0b3633a86731c1a559c77940bd96a603a405e8c47059a33fca80801f19450b360749501188e02f41668c65003e32ea166c0bd188e56d43118a2f0042007c65a9305188e3354166869516a620a4410882f26261ffc68587a519b61f8c76bc78d15e928be05e8c472b6a188c22582cd003a03a462c802718be560c12c8a2f262631c419c8675195e1c6caaf82a519020f54aa64c47988e3b5aab9c62325b53b5eacf80bd2b9613546c142cd817a03a416695731dae5404ae55573817a0b340748cbb003e55ca166c0e92a020b34ad484d32b6b56d4012801f19c156d6643802b18b156a6682801f19510b3626a80e92a024e740128ca9059a557a9ced36f1d753b5e6c184e11b4d381e663956719d92d463158652862f321c0278e9c817b02f45a88d8309a610c421a80e9086609d42f98273002a0a8c05e8b511ada01245a98da1198236246c1950118ca121c26a8cbb0116560c6b986251b4e17f433a82b1062e1b9c28886a52b523b5a18bc435085e0c14aeb851310fe0c5c76b4b5181d2557c5a882c7145f10c421a80e9086609d42f98273002a0a8c6f9955f059210c421a80e9086609d42f98273002a0a8c6f78cc72b0637a45a98e0d054a189441488210412084470885fd09a212fc703880303de37fc0e787e70ce628f4517831325652d46074950119824e745a895b52bab321c2438e9cab6b03a423d8435086609d42f68273001e115aad6d53128a323544429538a73b03a4aaf82a5086a10cc13a862504e60124007958316a2311c5d6939d0dce1444a288ed707aa3a4466d85fd0cea022c35295a9862e2612a28c829104208241089450a73b03a4ac18829104208241088435085e0c1408385131dae4e74a28ce25199a387c71f84d1100607bc71b81cf0fce294a9cec43501d210cc13a862504e601241ea8e9119b617f433a808b2af621fc18bc861062e22ca76bc4311565311e07482c72abd2d46074955f16a63ad4ad680e92b062d4c71d955f054a10d42198273001e2eb47958e8b2a62235444284d12a72073c78c40bd96a603a4660844b2a0202f476b8da1194612045a8955f25fe56a4ac182a505920b1c4898e0d1c763cac7458cff249e54c205ec0e92a0233042188433086a10bc30095b108a22474443827304ea003c00a85ed0be6189415195d92abe2eb496d82a52b6a1b9c1828107017a55ec68286e90dd65754074955f086a10cc13a85ed25b6114448e8887054a10bc3738305020e55ec66d8273001e2eb468295db0f06335462380e92abe0a94212939d1a161f8ca2840bd8c02114448e8887198e37bc05e95d5039237b49828d1cab6b03a4aaf82a5086a10cc139800f175a10c413a85f3002a0a8c312860119825404ad88451122e2624ada8e111bde57543538ded0fc64e7470a55b5886a03a421982750c4a3304a8095b10c02114448a88670c9e1e0cada95db81d2557c1528435086609d42f692db04e6003c5d6958308a2244c92795db2bbe57849828e1b1c8e54c473355e19ab634c4a988d20abbf32d49828cd4abb703a4aaf82a5086a10cc13980492b06114448e88872bb604bc006808b19aa5776219842f079d576e6668e1f039254e2aecc431086a03a421982750be609cc00a82a30c4a180466095012b62114448a8867123a221c6b695d70dce193cac9c7832b25575e21a842f05fe0c14152810701aa55ec65d55d5922a219c219842f2b724d141dd8aa2aba72d4c0748cc1091a120476b55d1805a549462f55ab8ce656aaae7c7e704fd57361ea8df2ab9700c40128c64ab931cb42fc55c78bee0a8a78ac131086210ccab183370e5e3c52ae2c12f0262570e6b995631b295706045808d1be6559c75155bf86ae092a43bc02508a621dc03a55bd8a7e14e2addc67f27664cc2adcc91510ce0ed49a255b7919e1142adac433085e4deaad9c3b507762c22aafc433086a557aad8c47f091a3232ad7c62106ea096aaafd55f086610d4139800f04ad56b61638cfeab571b9c35255a985760f5e2188433086a0a741eb829a96a356a475a860b0c0e3cc4795939d16a238341619546a73b10cc21a837127392d46ad48eb50c163cc4a808e612b56560471d8b511d1556ae7308ca306ea06346aa55a9aa0210cc21a86010bfe3b04643939d26260dc469b818d1c992d4619d8b50ab4f569c30186011b05569e75a860f1b4156964768892ab4710d421782fcab4337cc1538e6eab3f5404074559d82722182acdc431086656660a08336ab2f53fc46c89aeab2b1e2c5f955938866)))) (q (q (ReplayFast.packedGroup 6 0x2f42188433085e2c24587929984c20a0445942fb85f619a2944c0bd086a10bc13283b115094a0e08d8e9d1be639bc7608435085e568c16583051d761b9c93cc7e31da319d43514e9d886210d4abe4d3d886600c4218949d19830ce416bca2f049505c6218843302e200c416b949d06723b425a9c48908a119463c6874885af05c45a98cb5006202f43168433085e0b5c62f804d091a26ec489891d122a4894460886704d64b2c9a283af06721e0c1e58d2885af00c4218843300660b5c6b1872f066e0cc400b83391d3a4b2a16bd5631a9200c405e862d086210cc21a871905ae0ce419783310032005c2fb82a31a3a33042299279122a22cc43386750ca619446ad4cc18066330216bc03300624b2c45f891b08a611ec23f82d71a792d4e0b88b531db9496601982d69e3f018403d4ee3857a2c7a76ec0311da328bc9654e9d917e246c2288cc188f64a0a5a9c171006210c4219843506720d841978331003217dc39782a31a1638545178249055623c479b4a2f917e246c22a4171861210c4219817106725274abf83611a6d05c667080bd0c5a10c4219843502e20cbca4e8331003234dc38985f7005a0a8c9658df3116e22cc33a867f1d76133c751417199c205c412382a5163e5682328c6e7086a10bc08d83d785960c0a0b8cce102e2567a18bc431086a1a1cabe4171817a18b445c8867117a25d467081710ca21b9c09080e882e310cc21781711d820d9c9bd8e4c82e3558c7548719138639ba074c435085e0c1205ec0e9017a28bc3018edd00463b4418b83d72b020ce496588bf1236496467095a902e10f5e18b8ed107ae02f45178603048603a466684db25310c5e7688edd07ae02f4517860301d233045a98f1f2ace0c5c7158e251bd255bc944431796a63c7c26195671da202f476e802300de28bc30180e91982558cac08339259622dc45f88631236496474e83172baa570475d8ea91be618ac232886d0cea3b8a78fced1017a3b7401183d7145e180c0748ea31c62123497f9581123a0ce446092ca96a73b4405e8edd00460f5c517860301d233040468b531e3e38ac71f8e252ade517615b82489e3f3b4405e8edd004601bc517860301d23304ab1958106724b2c45b88bf10c6246c92c8e9d062e575475d8ea90c56119443086731dc714944594b53811a3b4405e8edd004601bc1eb8a2f0c06090c5a980e91982109434a8ee3259622dc45f88b910c621ec48d886724b2389474e8c4d062e5754ab1862b08ca118c43080750ca6195475481750d9a13ac114813710860804a4f4ed1817a3b7401183d7145e180c26984d5097e13447688e3f199a38c471b82b70ce6023412488b7117e22ec48f8885131255aa768c4d1097e135426980bd1dba008c51780e9198210c421984352ac6560419c92cb116e22fc48f88851da2566c19b81290032005c13d85f3054655c478f82b728ba023443680bb009e5442a2ec0bd09a6135425f84d12ac63b740118a2f01d2560419c92cb116e247c21884331da20cdc00c8435002e09ec2f982a32ae23c7c15b959b117e22146ff8eed28ba350a768c0bd1dba008c51780e92b020ce496588bb131222dc48f956309a212fc26a84d3086210cc21a85f50e2617dc397827b002a0a8cab88f1f056e3b446ff8eed1dfe55d633a89c09e3f3c3c77c8f1f1c22023433f95009da302f415b88bb131222fc44288b7123e3b740118a2f0c0603a46608673011a12c435488b30176167c3158ed0aae334146798ced19f2331c33980972a0315bc258545d839654e29f8c48d08a14af623f84509dbb03a41eb95892b0603a2673d2bd0d490f5ea2e84d51dba0f5ca2e9571017a28bc30180e9198212fc26882492a0222dc45f88bb19ce3b1c768891f110a26249f8556b896255a605d859f24cd540607495011dba0f5cab880bd145e180c124956918b222ec4c488bf110a22dc48f945d09a212fc1eb9571017a28bc3018c9d19264fc6933867327e155a61eb80bd2ae228bc301955f849222e443388b710c6517e3158487009e55e276ed55f07ae55c405e8a2f0c0603a46608435085e3b7431595011952121c027945f0491557e269945c87af517405e80e9054a0f5caaf956905520adc2698e10aad303a415283d7017a331c15584d31a09557e26a945d81d255aca2e95692abe03a415283d7017a0aa4aba5569817a55aca2e80e9054a0f5cada8a2f0c0655a492c55b599c20aa46f9545daae202f4517860301d23304a2e806f049222dc45f88b910c6246c43392591d3a0c5caea862b2af31194abbc5610ca95176ab880bd145e180c074945d2ae202f4517860301d2330445f891b2aee55e407455b18f261952ab5d57101d255acad8957902e328bc0748cc11d3a18ac62680ab017a180c2128487009e092445b88bf10c6247c43d846508c601d4114817101ce136c26284d91d763a8c75794530ce615d404a84b0ab6355acab880bd145e180cad8886f24b156c6ab59571017a28bc30180e92b625176126834328b956c605e8a2f0c0603a466088bf123655deabb8450aad703a4a8095712b5203a415283d7017a28bc3018cc12b621144ab48c6f0556136c6545569923a230407482a507ae55c405e8a2f0c06090c5a98cc12ad64b2c6fc8ee3055655a2ad4c0e9054a0f5c05e8df30556567e26d8ebaaae303a4a8080bd0046) (q (ReplayFast.packedGroup 6 0x1ecc0d04b158c1e0b5e01882d6961b28bc126489988622c34690834316be0f5444c4b0d8c1e00c42188209042210bc1ad8b5f16ce0fdc1fc83fb049a289c5c188bf03da16fc48d8b7f0aca114a50dc6750d51226630780311a3a2c7c18b8e9d054a356c33885ef0bee093445d898924861aa4a998d62811f05c46b98d831976286c44c8b151a2235f41a28d8308622c346be8345025e023a58ac171197635f46b98433085e2e3458a830b07ea2e425c7cbc5178e167451e4b159afa20a42188821085e2ea42058409081a28dc58a8bbf03ce0b2c4014b8d886235f40b88d731b0632ec50d88991dc62c366b688e987aa2a3a44ccd7d1aee35cc19c88991a220dcc6d6860b0e3623a46b68b1f062e3a741528da70ce21f8c58648e99aee0dcc6d6860b00760ce46be8829086220841ea88e902522e340b281e710022efa5c6c431085e1f946cd81e7146e104c5d448e987aa1c6c18f88e511c648844cf874b0f9e1f8c3f28da71b36079c5c69331099e363a44cc3391afa35cc47481b7005e04bc0ae88951132238c48c808f1ada0f5418f85e308a611ec245847d18ca49646c4408f963e0a940474b49863e23ac45848e99afa10c421788e9163e35b41ea8b49146e103c5d44b8d886210bc5c68a3d082228c25c6c431085e103c20d8bae969310c458a48e9825e0ce447485e90bc62d246be82a51a9123a66be8339025e0a940478d6d07aa00bc18f88e911ca226c910815d266207346c784cd1b35023e18b8e9d1b4e19c43038d4880a3023c028800c961f17dc3ae4a2b886210cc2178b8b171e104c5154af58ade14ba50dcd73017a0e0c2188433085e561c5aa8b91171a0eec5cf8a1b0eae35f41fd8ba0943735ccac38433017a0e0c5aa83a906f123c6117944087af21cc48e417182e20f5c50d8d8319762bd419c8b0f1b5a0db46888f1511e234446be8ee31ada369c33a82af1a9300bc218842f08aa247448b889d131205743548413169b101c5d44b0f82e2558c50d83d719762bd419c8d83161e566c6888d950e325444ac9874896930b2c6d34b0faac6365438c85f71d3a35b45878da716922d325b1c86111292d3627184cf1b36363c04b867f0ade14bc4a184b096932c3c6d395631b2a1c6419c80051afa115448c89750e961f942718d9a961f17dc74e8d6d0cea558c6ca8719067235f43f182af161b1d2c4d0898924852bd6ab1843108660cbca4e833102521cbc6d68d951b06344410482111afa0d7c5868af51b4e138c6cd81ed0fca07345144b0d905220843ff84e31001286e50d952c95eb00bc218842f06be1f8c43d8b6316da26941fc95429437286c94483d72ac60ce41b18eaf15ea39346948e59169a391a57aceaf06c60ce450d8b1725120f5cab180bd15ea33847548e6f273a1c6443d8df3133e19d4459862d25ba3ad257ac339017a2bd46a48cb51a621c649ce87e31a3a1d2c33a899f11664b743168d5495eb208434a88290ffe0ce4219882f15ea39fc38c8f09273a4b743d28e0d1d160abc3f1887b058e2d244cf8b43161e0ecc5864f0999b62d36a88887a969310cc21a842f169a0ec45a44e7f9e124b746794af590421a5441487ff067220bc323878d0f4a551438c8e7f0fc62bd2aa2c7492a2354444d24eaf86c62c5c9448435085e358c6858e6b058e0634aa28cae94372c5c50d8d0b26de3cda58bc43108661cbc1b5833094374a241eb956308622084417842f0e7a3abc50d8d5b1a0a3c3c01781310e324dec73383591d224b7416387a5162e3caa9cec2c1163d286e944936f143633549bdc3632a594a26218843306d2527250dc2090422336c0f482c907521cf42188821105e10bc9448cff0f4a1e3450d5289886a10bc9bb4b178f1a2c5c3a4938f02b93abe9ce8ce087af05c41eb85ff0c163ad46c192dd19c10f5e0b8843108660f5c30092890e5e0cc41b5836d1d5e3442944cdad1a164b747984eaf886210cc3978d3d06620dac0c88d7687af0c246c1957f06d63b020b8c30902e2183c306957f1d820d9c1b682fb9c9a064469b417187ae0bec0b88eaf251255549bd83610062092c45f951192364a029bdc031086210cc798872f1a7a0cdc730937b0026005c12588bf1236114c0c6847b00f6328aa4fc6750d494dee218843306720d54198872f1cd54a3e22a929d0d494a26aaa8d54a5071c04336527988a64f042964eaf85f63abc0908cb49d5f06447574f1582523c52757c3d700620becab1812119e632d466a8eaf1a7a342a757c36124f134f621884330e5e0d9c19843d785f605c4ab183091d6a33847548d37005a34f41eb8eaf24f3092c38c8131116e22f449f89750a5a15843a44eaf861255fc76083671c9a063408d8c869a7b0ce41b0957e87af0f5c75d8d3d1cdd0f5e21a842f0e060f5a69ec02d2ac63aa42188433056a093445b88bf117a22ec927889b12ea262443d8ec10e5e0cdc009801924f606dc0e68eaf099a3a8c4e180df057a37ca4e1c6750d52101c998487b8e324a3a17dc171086210cc925959b293a17d438985f70be20ce41b28d3d1d6a33847608e4d1cde3a746f982a7048e22dc45f88bd117621ec4ba89892506321c01182fb1cde0a9c7608435085e49e418182cb13863aea93cc6e70e0649e475d42fb817a013491284310866041c03a847b25120bec58783b107762c1c1fd8744961f) (ReplayFast.packedGroup 6 0x1c643058455122624fc4a781310ac214b2266c4cb099a383c7978d03056254e24a7c5cf0ba6253c99fc5672679253e79a88fd0e32156c3058455123225d448e88870e861d244a7933f1e5e1f8c746533f9ab23c7419c933f036e059a99fc4e3099625566818ef7011a02ec20b8e8c929f17442ea856f0b3e1f8477b8f2f2c32133c34284bd1c1e340c0429613017523f62ad8f350c16115448c89751226238c48e8c550ba617142e88f0d260238f4b1080518e362274305834d12d604bc3a587490442066cabe831f063a167c2bd840702de253c4aa88ed11fa227c99f8051283553d62b094f48ab7174c2e8855b183158be2f782a0ac5b0184985562b809a2182b05d60b1ab158a62e985d52c5121ae4358918ac13582423e8edaac53018424a8472ac4f0d4c746455b8b9e1744611881f105a1e8c2ad8c26ac4b041c17e562386be3a32b10d5d71ab155d61589574ac3f17dc29e561d8fce586e0e78a62ac3317442ea9617814e1a4425e56158e5e0cd2b09c2ad1d1958463f08a62ac1f1f3c2e1560d802a037ab05d5d71e1958262e985d508f6122c2398061194d03be2688eb881d703ac0778860ac0f4e5422a5605a8221fa2b01c621264958062e985d1260157fe2e985d10baa11c423985f3002a12f2afec0312bf721bc22a538fa71e1d2aafcc827103e200a99cc33906a20cec1a78d591c7a4ce46d2543781e250daafbc4db100557d602095aeabe7174c2e895f18b363062af7c5d3184157b6018802f1b4a3564af5c2c7247925264a4891490f3220443c55e990921b3411795dbab3e110aaecc84727564f34379559fa7aa242aac4c7830b9e174c2b38c3a9783340c300959f17825764ac487830f263364aed8453123a2304af48cbf049657ac668834319bd57ae30c8ba0abd31864982558997825764681959f0c0256244c0891b2bb6114aaf3c05f2bcb00d495255db80624c4c65f55d99782340cacf8601103e20b468787a30f16576419c95e3273200c4aed8cbeabc7174c2e887130e3233dcaefc1430a79576e19c860106d2334438d95890e9225d44bf55d9953a337c1ae95d89783340cacf8601197200bc229891510ce2f04687878b2b112f0665c8d0317821e0c017959f0c02114c48a88672b112f0665c802f2b3e1804229891510ce562465c802f2b3e1804229891d11822274aef88270b9e174c109879319b2576c19c837106ce057466f8cbf07de159c2b08cc108062f02aedccdf2bb632e2af0c5611709577e2e985d1025204c40978cf719a21ce429e55db8c321d843b187fb0e5a1cbc67e8cf719a20734098834502b9575e2e985d12bad4ce60a09338abb332fca18c61d059250c29afc72d26bd575e0a18536abab1874ae9c2c904a956d630e93d8ab6300dc5d655a986c2092aad1cceb27163312ad0c61d2861567e2e985d508f6123423f8c5d19d6564e0308472ab1318042e985d52a0e33ac9c58cc50c5a195423d848d08e6018462e45bf90a216fca70558794c6166c52e55838f9606cc1f855818ce64a3e303928eaafb1c8c3da831ea7d701ac9f5557990aa1eaa3d6c84f0f594c3e987831eaae351f4329556f89121804ad8556b8bfe03b2ab3c3d30541553602c8268aa8b18e475a5501811a54024cbc2b7132d488e18f92231dc5550e2f4852eaa6718dc23a5275856649d2a96c52d00121192a88c35d05660932a69c35f039249eaa5cc2dd297551962fa8278a4eb0d6c0e49275049951062f98276a85b50b4124539d856a412a977c07101694b2e04680b8a4b304dc04488609e1302347844f158c56121c02784629e1319cc257487b86be21ec0e489a5113649ea771c67505624d0275ac39504f13abe3e087fe9d3b18b4a574e7f8c56121c32a4e59872a0cca70fc47d08a137563ad87fe9adb1e04a694d4981160aa41449311198300c41264bc58052008c7a44293852606bc1f54afb82720d0c18f8afb04992e465e285e3048e22dc92788e317212f1618d954d11ce22f41224ba186da52e2142cccd050a0d0c66d4285850a336a2bfc57f26cd2e4618d83190bd2002c14442858062183c1424b478062183c22a4b07863e25ac203874a95f7238c45b47dd844a519218bc1390e4a14ba0d0c08f02e2068470f8e6f1a62336c018860f0692092c45f891b062e4cbc74847d59baa25c218bc0310c1e387c6988349049622dc18b8def0faa1f72474c7fb113318643b247dd817a10c4219843516aa2d7c5a3831325311f566988e1f069210cc217837706fa0f3c01880bd0f061e7c745862d259650b4a7841a1811e05c40d08ce1199a00c43078343050b0a145864261817a10c421a826104be22c44308671010a0a8a142c2a5054e0ad466395471a0906860478171113206840b88e25068610c477188e91be5068669b802d1c4a0d0c626837715f63aec30482b5049622dc45e88bb249e238c4c48ba111fe0ea409780bd084a0f5433a8b91063e0c6414282890fba1f5438f838b05aa0b4c0498971040208840d04afb825e00b405e8431086610d418b8df3054e0f5416584cf160e2bec751825f012e4bbc9984ba19dc637ca5c8c12f017a10941ea8675050a0a2418f841f08420c6435182d505a6024c38f8723109207041c59306913300c43078cc111312e36005831e83430f5447f841d04562104221890d120a08044b781350126))) (q (ReplayFast.packedGroup 6 0x3b2a6acc5d30baa18b43158dcf27163b2a277d49509dd071e01581c7021602da681c5e90bca54b262bc011054131462e985d50c5a18ac50acdc727163a8243cc1c7021621e405b497385ba09ca2b8c4a9026e03bc40f882d0f4615c47538ec50f1624e42b795d71d5924e62e88c268cef15d42b993068ae320b409b881f0f4612a407786770f1615c233bc0ef0cee18b43158b2e8cef03bc244802b0c021154489891f1e0624e448a8867123a21f4431882d103e1e8c2b887910f0e314450a85f50cee11644b98de718ae5622653c03500be01fa62bd5e7094925ce2b092c88cef315c91280ef0ba617142ea8b2f1dce22cc33f86770cf625cc4708471261612640248cb30ca601d498c826898a3173c2e985d1189f3c5c2b794f4965f174c2ea8de727163b9a50ac5d30ba2577a49cc5d30ba217a438995012bbe3c5a2b8c827103e173c2e88c27185a166c4008c348a47050419a44ed8696388a254c13709520074015801f00523acc6508d9f099b188c26644a99e52575c783871901de150c2ff8ef1011a207c2e9882d0ba212a479186730f461e2c60f8c270a46150445884ed001912a625484d31d6512a6aeb8f070e32150c2ff8ef1011a174422a8913123a24fc44388c1116619fc2548e0b062e38e450a8d9f127215c459749398ba20a9436180bb1d7230a420c8e868953575c78385d30baa24e42548c04942b187416194c08a87174c2ea862d0c56149e6ec938b1da913b640b8ed4826f02ac0778edb026e13b42a18eb309ca00ac300935f1e0e023410582130ba21154489891f127e149c25883170cfe38e4705836d1ab22df46cf81ef1d0e340c20a8a5c8a4f1864077860126be3c1c2e985d5127230142548a150272149c71c88b30e5e0db431287650d5e17e250ac93f26be3c1c40f882d10c214b440b87251daa38e402c924b174237641ca87aa9273148c43088170a823b5240bc0490ba617549c584731bb212640268ca08ae30acc743454389da02349af85430ade3ab4300802b08aa247444385710176073c7414571854a57d46cc82b31d05151634386c48a871744055820b0426150c0f78a5c8a8702ac272935f039e3c3415295f5194e3602276d35f1dd63bc4753860100561154489893f0a863bf430c84ed062e38cc397836d0eca205c0e78e7c89db3bc49af8eeb1dfa00ac30084551226173c2e985d50ae224e460d8c090a4603ac2e785d51812174c60d8c510b8a12242a2854117e23b2c2768513093224f44f68c970216227a49ccef10156082c109859b0b3a205c0f78a62902f02ac10582130d8657d40f78e7d1b260acc50a454381561a542724137a6be03bc413881f0b9e174c2e8861f0086115c23d84d3093e12442898511026e3bac7788ecb0a82306c60c859b100657ba09bd35f1e3a04dc7898c9b1d9e17f400f804f0c56150c491881708c9150e4978542902f25f4abb4543910238f209bc5cf0ba617142e885d50ade308c6038c1913d6309411880e70d9a211c2a08c4f1dc213c433985450a8624f449c9501113e205c49881370e4252d278ec08d26be3c1c7918ca11daa17f4339801f009e18ac2a084651252248c493892f096222bc293800c9e1b173c2e88c23165e16843618c289db74d7c055820b042617446a98d4703d635342b78a5d1db6354a77bc7e71a693b6e0e78d349d73180c014824c9d1b15bc18b4e3d931238f2732c72f02820db419a4e3d811a19cca8084b11c7a0a9415b95f51b3138f604695689b4b492c7204d59858657d2681c0290c0621ba660c3952495329e01486030ba617541598e731d0e3a0c73e856f08aa244c912891f127e540418b85e50bd2388c2978529249600242a083811cf24e2c1358dc098ab183c6604b4faa72521499740ef9d1a03bc75c8827103e082c10984d109aa134c78e8d0303de3cbc401961c90f321e403a455b89e6173c2e9855b183d13ce2e785d3267d133624f845681df03bc27984cd005600bc0188d031ab236944aac2c72be913ce2fd86070c1e3cbc6d280ef09e60dc4ae944f38432207c105882d1cca13cc1d192e70fbf2b041d88aa889e703bc10582130e5e0dac474953d1e3a340c74681ef039e4ce4513446380b218c423144cdac12114c70780ef26be3c342e785d31c7a306c2a08edb099a35640c78499194d1336416881f1c7a173c2e9933d185a1eac2ea8c0901de4d7c78689130ba2308c60d852301d6150c2a0891912b62474443837302ce06dc26687cf0b5a170478e44cd8b9e03bc1b98b7f02ce17542e98edb271630242e88c2326be3c3462a8831043a171461787b3099a3c742b78ef72c320bac5a786d109e624e440b87df1d1913360db81e7099a255271ec55d0ba62b72707c5cf0ba6253e5f6855d17e123f638c938f24f503be07788fd09aa3ae22adc55d185903be79a88fd1d72340c077855b129e12fc77b494f929e134478e494f811a00e42e985d10ade3c3498095d71c7a35641a6812f004e072c0ae8895112e21844408049016e041c03c40ef81de3bdc47e84bf1d7103be65380ef1e3a156c0c7856f2c1503be07788fd91fa00c46d2802f1ab23cd4305881f105a58243d1844d123225d44a78e650f1e589c3a48a9d0e360da471e494f805657b468148fd9e6a182c22a891912ea23f438c894f1c1e588c3a444cdac321332707cf3511fa) (q (ReplayFast.packedGroup 6 0x4aec2fe927b0e264cf478b8725265a39141e9814106d20cd299ec62106ea57e43b252bb81de18b43159313165d49ee33a927aa40319d42fe92011c26150c783871924f74ed499a52018cea0ac42fe8ead18a248047594a1f897e287a900c7e10e324aca753c2a52479287e077878b143d384eaba8d93a53a4cd250fc0ef0f26287c7948e5f192f18849824a1f81de586498985fd1d8a38640158489056219d494f8a178fce3a6a328ca0d01de357c6d586510bfe4c4c79d4651826e58645068dab1abe02ac328802b142d194607781371abe28346d596191b2602ac3288451142f3afc2638f231c26209c40f85cf0416084c2e8931326563cec3fe836907e23a540f78e4107aa1f945c746519abe36acaeb8f13123225d450b862326264cac9828f3b067239a438c8650942f357c6d58ebf1226575c78996191c26364c50f85d10baa4c4c79d8719116619c425e8019142e0ce41b793990f1a39a250bc91d110e010412982a5142d283609b80ef192e28347534a1f8ba61754316862b143d3a9e30196191d4e364c0148249117e246c22884bf1d7d3cd619c81689b2711ecaff84831dc135260269236945f12fc69d45718ae211fc6a04a17a57654e2506ca2f026e586464b8ea7005203bc3018a0d036e285a506ca2f026e586464b8ea7005203bc3018a0d142f54e444288bf28b9283609b8c97145e586412180ab059e2834b0c8ea7104e207c2e785d10982200c7438a17167b2d042ce8b3c942f173c2e8859f142e2cea506c6752c323a9c0778603048602ac413881f04260b3c1f884bf0982200c50681cf1b263acc3548419080e3522506c0292a72283450e8885080222fc9574d93930a263c92788c11dc60ffc9574a2f826e325c0779619097e384c01486031bee28bc0148d929db7017c9524ea7856e0aa47094c97898604da57dc139063d25ce22a9485017512a6471831a843b173c2e893f0826f04dc2548f3524f625cc57d8c97043a023433980ef0bfa4cf43e786a9131a246c76d8ea724014cf609b84a91e6a49ec57d897301de17f410e8c97011a19cc76d8ea70b9e17442e181b70176221c48e920189a22d4c6c34edb8b9e174445f88bb110a4cf2753c0ef12e608746c9c5fd28b9356601a936302d1325e10e80ef12e617f46c9945d117e246c99a84d11d4d2bee09b84a91e6a49ec10e80ef12e617f4aeb84d115f64c4c76d945b12323bac6ac8f0312ea325c38c8e5724021f8c73e545b826e12a479a927b12e619cc04695d709a22bec10e80ef0bfa173c2e88edb27e3247448b8887267b262405d86a9036e583a57dc0ef0bfa209c40f882d18a23ab49898ec50e322bec91e8e4f0f4a1e343ff954f1ce54a461ea922295f70aec7398afb1bed380e316804d04d1325e91e931305763c0c73e8e030e322bee3f19356843b02ac00e802b003e00a457d8d931d4e087464b4afb805200ac4b98afb09a2361a57dc67301de17f4aeb84d118a23ab49898ec50e324acc3f18e72843b188caeb8831104e087440f85cf042620b42e8962926260964523836905761ffc39d80a90d26170c2fc815f28b619124b9cefd12e62bec01580291d7e4cac6d54afba67a32b457d8efd12e6023407792911226247444388c1283636ac02093f102d606dc05d53f182522182948d33d195a3bf44b980ef27e24a446d553f1808252d2948c60327e24a42a5ac259265617ec76d8ebea92b54d41f853f195f602343018861025205a402193f11d7d4cf699e8efca837180c124533d806a25ccac695e492e70234aeb8f1301de0ce44b9836f06ca36ac72080291d7204e445b886100922becaf28cac95f7174c2ea804f009a287e770938b1bc125ce19c95d71e2603bc10c882d1cd2287c1ba836d1d2a36ac1d18e410c0600a475c81390e4a2bec45b886107aa238c0248e13063a0e0c4b98de0943f39a419c95d71e2603bc40f882d1e761e942ff87190f1a4cf46d58a1f1d714cf67348219103e082c416836925ce0e8c4d6527b9e6a12a440f882d054a49ec74a82b31b560104ad7923d0f4a156a99cc48d2b7149ee09b84d1054a0adc15c80ef0bfa12a479a927b2bae360402095af247a39cc7418e9b1c963b6c38c878d123225d43a4833904a549ee014927b1b560ae46c0527ba4f64c2e1528a46a4f700ac75f82b91ce53cd626b81369e5f3c5c3c68e5a9e3b1a1c1504f0d80822eb2276c35d09d93b6e5a980ee9c7b18b43158c4f9ad64e2c6c64c278e5e0db44744a61a90a1142254c1371a8e12a42688d3b005603bc300847f08a2135c6af808d122e26242e785d114c206dc2e187cf184d298626b8d5f1a7600ac077860108fe114448e888714c202ea254c137095204dc6a38d4101de02ac2e7820b04261744300802b0ae2114426b8d5f189e1f3c719c1e90b85313e48b89890c02309e9338a61857234d22b8c5d30baa11ec246847300c2318a254c4d11a7504de055820b042604dc2548d5303d615c249cc5d30baa18b43158d1b271635022b8cd6701de207c2e7882d0f461e2c49c8c2d0b3a2982254c137095215c4627881f105a1e8c413881f0b9e17446138c2d0b3630d426987fc989f12a409b85711c66575c2e785d30ba2313c3c580ee9c6703bc7818e3d0f1638ca71ec81f105a1e8a719c0ef2bae3bac7198bf3091e120c64b96291d9538ce2e984911b76) (ReplayFast.packedGroup 6 0x15c490580350282027400d545b81da52d4a7a945a81db58b46e4805f043220b418480ed074609e259ec8e311660c7c338956681db58b46e4936127ea2cf4abe8d8d2ab62cbc1a6955b165e17fc076555b86e25412076cdc90e36556c471899f01d955f659e802d0692180c1688dc926ae482c16e8dfd0552022c12688b7249e238c14385e92ab54d5e6e48e3d80be314601992a2967b372432381370ae22cf490545438c8e1894316862b0a864d5c9fc962d18a2087471e957d2ba652d2abec6250c5a18ac9ab93f92c5a3144a7a957d1b7953d6b1694f498a318b4315935727f2150c19c86251b92314471e93d92a0a17c45978359069a36f4ad794b498a30d241aa94b518a236f29abc5430c5618b4ac694b52bbe4d5c1a28dc0a6af18b431595df1b925634a5a85430c8e087471e834326ad577e316862b2b1a52d42a185d30baa191c9c595b91c7a574e1a18e78ab73063c10e558d831e5632ad7cdc92b470e5419980171d695636315862d0c8e04dc2b8920b028200ec79a8542ab0b0d749f854b58ba61754a5a557d8a8618ac323821d1c7a55de1a78e7891fb07343f288fcaad30dc4995555b87020e54717812f0639150e4168647103e150caa7c7a30ab553d66e48c5180be3ad22a1c62b0c5a150c9af8ece8a87173c2e9854312732dfc2ae8b7a8a87150ca7a862b0c5a177c1b883731c7a24e4098802d031e4fe4b1480391b9239e402f927500f2046c905454398a21224a7a862b0c5a177c2f386472a9e150caad821d1dba38f2aadc5df0bce173c098802f08a6156c489891d127e2274296852f02ba15745bf875729a9553e2e785d12a9e04c401784530ab6244c48e893f113a14b40ae855d036e2dfc3ab85c2aa9f04dc2b8920b2a6b0dcca96c1e702cd53d6316862b1b7a191c3c9882d103e1eac57254b59c5e4e2c6dc545b832236f2767c5d30baa374c9c58ecea86318841b593d8a7f3174c2ea8c91271631b29f8ce7926af174c2ea938b1b8136f62e985d51ca64e2c6de533dabae374a905c5d30baa568a797c36524ad3bf601d81689daf00c4ac24e3d8ba6175471e4ea78e120c026ddc09d053d351e16292609a3f174c2ea9592997300ec41382130282399400d809d07e13116622833d069e388a622ce4b068638725e4c13709b62f22620c5cf0ba62d0e2b395e0967b046c9ba4571826e32e42b884db1abd15c6077813719722cf42b88b42978300c42284ba38ba2175404f84bc971f351cb0c8d1e96ab00fc22b4b3d843a345409b8cb901de2cf45a1c4d51a752cf6301803108a224744608249056a34d2533cd4d2602349210ec21d09b2087409b8cb916aa03bc5a18ceb0c562cf45338d090bfa34246878b8f2bc6337c9ab8ccb2c3233c43398ea725652d5664b8b3c96872cf45338d0901de2d0c2ea85d3271633142fe95e316aa267c5c78b9f8f161d0a5c7c7e319bd2d5631685fd173d2cf60778219103e20b466c8b3d074a33145aa87a51a1e1e345c74b9f9166285c3398ccb2c3233c25c7cb551a1e2e7c1c18cd106d22a741a98cde96ab0dd49058cdf19a20cec1c18b54967b3364077881f0ba620b42ea938b19d64c4c3d293131a1e1e34aeb8cf70ba636ea533cbc109ba339250bc5fd2ab50876413881f043a200c59e821d026e285c5334b43992e343a50bca1719fa34243f38cde942f0b1c02095af16863cec50b8f2896872d0c3f087e51d292d0e7918aed8fc63a1a533cb3d0082087409b80ef103e20b45c795af247a1e945338cfd1e463ca472f878d16862bb496d85ef24c2382c1578e8695db397c10c882d074a37645d183831c7205041b493f92981299e40f882d00822e3cad7923d0f4a03bc5338aed2bae31046228f2f186931162b780ef1dae13147814c419cb613142b78e5695db17445764a678b9e082c10985d11a1e33640f7878d188a31042ce8a66971f010441385cf0416084c2e882c7057633f41f88ccb03de337c5c783d519a205041b483350be209626b8cefd0ade3c4a59ecd53043a357c99e8d670fc2209c40f87fd026e32e401e8d711aa6357c09b8cb90416084c0f68d35167a0abc68f812101052cf62e785d1167a287299ec137197200f431082571ae304dc1638cb897932f042698ce4843b04dc10e936f197128be09c87251691087630e8041043a0b0c12b421d843a2f246b894310426209c1f880ef103e20b41ba836906de1e9440084e11996337c6878cd1145e33626b8c4e119f92f26109882707e203bc40f882d1bee3acc6728e732a7a0dd41b4836f1d8a1e944008e291c9e28be3f283d50f1a2f2210ed36f178104de09b84c30439287e1568651839e02ea10ec13701de194450f8a2f2c32347c2fe84c71a7600ac2b8821d08a128be0778651143e04dcb0c8d1f1aa628bc33a82b10bfa00ac2b88d709def1f8461a4d719dee4a7a50fc651141a04dcb0c80ef143e35c42608d9f267a12fc6c3533d8cea0ac404585fd0056384c6d895d71b324cd49968913123a245c1e9893f110e262473280bb0d5235d42cf8316943f194409b84c1143d48061f88e64843b19d4158808b00560872702d47d2689287e25f80ef0bfa586450f92011c1637dcaeb8e05266a24644ba933d0e324aea99ed6192626386295dc7e10e8549ee244947ea40312fc07795d7240249ec9898ec4a4f703bc25f95d72402))))) (q (q (q (ReplayFast.packedGroup 6 0x190c9754dd3948605645b34dcf8d9a039c486890b111e24ec4c893fb02211b6e36d85f89a8f039490d93aa937f212c4df4cb98d3e20f4378485d81ce1b34278423f847e21742ee4ca78e5e1d725ffc6e70a3d2c360188b0c97f702741504bf7909a1e8a57ac23725cd27a60cd822703a9259e78196191c310c7638d831c88bb0d841a68d7480af11fc9d2405380a64d7c02b845d09a23c1a22ec05708ba014c323896702a204dc2688cfc92cf03b4029854109a2191c2b8845d00ae174c105821319fa07ac52d81c91d0d015e076845d00a6191c02b85410b32174c105821313d2296c0f58151026e259c2b784bf19e127a62a085cf0ba6259c2ce8c1a80af1174029935f00ae191c67b813713d2017ca6749e9831e326a4b3c5d30ba2150460c445d89aa014a1c2c13115e9014e1c2864700a615c4aeb821d026e32e430080ed090611746688cf7197e1c9409c8541006249e222ec0531972191c10e845d0ae1193e2a08b5888bb1804076848300ae1174ac48ca70c9e260448d8bc1137631a2327c6010a86193c37385cf0baa048428f445d81da015c22c86471c7a12921c2c64700a615c4aeb80ed0906087409b8cb900ae11649258395070a129471e86010a8632fc66c80310f2651fa1c2c82d0c8e207c3d584830ba617441c287931cb633642a084c509b22fdc72b856f1cbd0e162e785d317f615745ff418b86ce0cca0aac131025e38d2029c0571a8e174c2e880530e5a14f40098eda80a7351c65c80ed090618040178453123a2304489805703220e1402985411e0e396caad8d991c7a33dc48f84c109ae3bac7898f09011a4abc22e815510c1014e1c28d47197203b42418601005e114c48a886700de062c48988630a86119402986010906150c2e785d309e6383c60d864f108e176c4b392190a2604444f4438580ae351c02f8cb901da120c300802f08a624644a581510ba6082c10985d10b3213cc70783850ad630642ce8a5b0a2607ac06c8078870b16640a8805701da173c10582130aba150471e838519ed351e076848308b2173c2e98647094a253a65ccdd31972063c6454cb999724d7c7564cb99ba6054402b81311a8e361c301802d1b9e37846728cb900ad374e0768647026e15c467295d71d5a1504076848300ae11642e986471c7a12945f64dcfa4ea39ca3afc72f0ebd3726ac38a5e9b8f18841b882549b731cbc19a8db585760fc250ac6211429340e31083712a8133166628d7506b6388a662c349068a360265cc05f254531b631092da98930d6c1aa8e4a96a71d5c54a45798ade550ca8040578c8e015c2bc8dc716a637246364b53826e482a2bcc0ed0906150c323860116a615e409b8571198a4cf42a084531226218c49f8d0308ca22cc02487190e4a379c65c8db88af3191c5a9860100ae03b424185d308a624644ba85791ba615045f645798ba617442bc4b53805e00c410e8d6a8aef000422940579d9e371c3008db51b9e03b424185d30ba2015c66284d91bb2113448c89750aee374c2a0856f183115de2e985d10c8e4c04aeb935f1b7215dc2b840579d9e371c30080ed0c8e36d46e784831892150c2e785d30b8a17442ea8137004e2d4c489891910c624fc4ba80571ba615e6980935f1b7215de6e58de680af04c42a08c1b18323014232852d0a2614442bc857709d613a402b871d13d230741188847260d3b3e767920b89aa3312767c647026e127c636c18f18d936d62608647098a331409b8dd92c3236d40768483097e371c300802f08a6131448e8cc5110e022c50f8dc09b9300e40768483103e20b432394150f4637245f94de1806600e46724dc98f16379a6dec01728c9351e31085210432084c416803700be556ca18950504ae39cc1d18e29029e0ce4139872500360a3c96d95b11bee33949488ebe989f249c45f4ba38ffe170a597c4d31e4523f61af88fc81db03b450686471b7a087250ac37104b128362e985d5189d03b63238dbd0ae203b4aeb8ece81db191c6de8137241603b49fc80230c06150c5068b2f0e3228546e48ba3116622dc9ab4ba38ce22e8c6a38eca942b36f42e985d52716378450a5357ab0a092a6f0c647179128565068b2f0e32191c6de8137241603b49fc80230c06150c6f08a15116622dc9ab941a942b19c43398ba31b9d28366de8647026e482c50684d5142928366de86470ae203b49fc80230c0626ec5e4891d1182092ca0d9357141a4fc29abcde1056a4fc250ac5d30baa28526dec0ed031e4fe2076cdfd1cf237f46de8d8d01da4d5c9054dbd9bfa3724660c12526d128361a1834f296a33046de40ed81da17d43238603141a4e64a2dc02d24e94e662e985d1025204c429e8ece9bfb126468f4d478cfe19cc6fe8d471dc13b7601695a881db207c41686472c5a372402f80ed296a5804a7a8ecf1b7a3b746c6821d006e4d849fa82d128622cbc3d283590f1a1c6454e8323064a4e642ff87491d42267c3118a47249e006c2fc82a5010a0a3c33882871bf94e6638c8601005e4e6423d807e9dbb03b4a5a94f51b7a58b4abb80ed296a53d430196011d9e58b42a186472ace37f476e8ea12afa482c2648ecb0cfe516c2b8958d165e1c6445988b71cf20a9c123558d903e20b430f87ab174155f607694b529ea36f4323819114193b763018edcaacf03b4a5a962d1b92017c323945b026e) (q (ReplayFast.packedGroup 6 0x2af41dd8ad2ad9f5b3cb5656e795ca159c57056e58c665b8e30b8668adc329cc53e856314f15b6e2898c2cadaf5b5c412881d2db65b7628996dcadbf0f14b6ec51718595b6e3ab87feadb3166440150f785620ae487b56d78a2e20ac28996bf2d6e30b2b6ac63b09ee1b92b69d6cf27c15b467a5847f1e9d479e246848123cd5b3e4cd96a8aa4f025ca9346ed908e4f3c3764f41854e3d02b66c23b08915b2e1568f70ad93182c894540998aa50245e056a786fe5a9c1bc56c78c06182430791dcad8b18f413b52f98c7a4be2b61c025258d5b0601d9244ad7f18ccb5ec6110cd15aee0b2837c9bab209440e87ff1baa1d4c36a56b98aca15a457856b78eae2fdab5ac81d1056033ab59c02f258d4f9615b93e4ad271ce4b49555d81160aa4aae544b8cea0ac4045944b01712fce60f8bf2acfb08acb3e566f904a2074401559f9092567c9f14bdbacde2f6ab3ec22d2cf95ac682382b722294536824914d0552445a29bc1470a6d5a0e32686f297e75a0c5f956af905618ecb2794d09153180c45456ad9092110ab55c60f10dd5aa642486f0a79b4f3437756a782820592b52c48120b15a8e0c790acad431d5c3d240cf8eae1e9a061c0c3019e4852454c2a91151596e9bf965b26b128e6b5083fb082628e2b50cbc707f22992b4fc28d29895a0630c875e906320cc418868b05465a04050821ead3b0164135569b840a1772b4cc3ff08022922477c8dd11dd58d63619634938b08ac11089c4ad2f42b48b0834922155a560a091fcad27053429d56918b621ff2b39c3212ce60fbab1ac825103a5072a66c0592c6930b6a668c2d0ad22fc2b47c40114655a3610283a495f71c6c57d568b87fe2e92149c32105255a060519680ad1329145d5840717c12ee61fc8bb8871f05bc1c74c3d87f628ca61ccc3d0ace158461c56878c7611e24d9c3d5136548de0279236ad0b5a14244848f1f6d5a168d5848b1f815a0e2b08bec983f157c2b48c1ead031a2c151567f8b3a2fbaa68c63b08e108f611e85dc9877534461d4a3d87ea102c2068a3cacfb0884522567b802a0a8ab3cc60710ed478e8f1848123ad026604d8099043d59de0328474aceb1a2c14f5673841a0e8a616d4cd185959c60c0964d074d59be2b38bd8acdb005423a566b8d160a72b34c1591459599e01e8082accb0ca4b0456638c6619a2b30c5f50bee1b92b2fc3b7153959761d183a102fa09dab2dc1af053d58e6b1c8b30acb31a043625657904a20743ff49b1a9fa1ed420389b10fd5595631986668db71b7c36d4a0f8832283ab29cb350ad22c8ab28c03b02c9593e2a9854f02fe11d2b26c7390bf1067e3dc819f0af5448689084812239592e2b28b3094f7193453d5649a42e1552b23c5b50b2958fe2aa963f0a9d591647b88ac9433104c50c564386424a52b20c181074d58f61e187a49d9f3b3cb1e9129069a0d848834f9f9efa0d2c7cf40f9846a03e2b1fc17b0a754ede0b7839092a7212c9db8952ac7b3b3c83b511b891a121c88d4c1d8aba3072b1dc833106220ac1d383e3043d58e62b38b34a33f1f9c3f1919eac6f1f444b756358c62119aaa6c1b3035614eaa97c181074901ee00b807a90df00c44374b398c62553259bcb37167121be4378bc0915300a4abd952f04911fb60cd88a90fd9076694584b083af075c0fa81d8ac6700b41244dd5904a20746ea547d86c22c32621d34528fa113261ecc430aba30f2b18d2a1074d588e549815913f530c6b118c30ac5301ac13b5627809a21da461c62d1c06230c32956238ace30aa7ebcfd71fca11fc7e8560d8ed205bc9834b3f801e583259bc5670ac22cda59ccb3f0aba2ce2493c8cb124e4b22b10d6211ef211f47bd5621890a122c88d561d8032037a5b5d57b16d654c2b09ca790aba29dab07c49b00c254cab05c4a3010158260d383ee94e329c453f83fb14dd2d8e5b1815cabff0e5c0a28332abf308d40f455f3805e1c6c96355ef85a2380aaf6c06108e9579638d812f063d55c6ab8845087af26ec1eb8e02abc72b2420d89f8abc3057400580baabbf04bc18e55d394fe27c42098a70aba3005414f55af8be217b41ca8eb5002e0cda93dc60124f5565e15c95aca53f181c94f428582e20a1250fc08b143d4aee30292ba9c3f00ac70f487b8c0a21ea9dec59b277956363679596a4f318cc93c4d478462351a586c60f161927a62ce89e8a8bb00a4a2e40578c02015a3d6c4310f5956261b99512aadf18b4ab754d3804e534aac3c02b08a95616af995eeaafb181c9335531855e54c2a6ac59d29a953362b394cca803106ca0053b984624ee25e0c60f178155de15892489caf0dbc72b55678046506a5e2c031178953a620394e8aa87090cae854c38b6e530aa39c23928e5498615e926092a7212c4a954bd806e48ea162c2c5297955060a8821ca493022c92454f58c16122c22952ef811a4bbc43054b5806a05a2a4dc60128cb00c412554318f02526a9fdc6330c6a20da9fcc72f06ce1d8a1c8c76907214fc60d48592a7330d541ac8f80a5231f0c948535780d211ca99ec20d040a07aa948c1a90a6616dc2c952798d0218442fc52758c7611d290dc065043d48662b289e4a41730bc775c56517e93b6e1e082749d9f3b3c8c38361214d3b3e1a5834921e1395e98993050c2e543a142c28519c13786a1c833481f3175407c821e9bb3) (ReplayFast.packedGroup 6 0x185c2668eb300564b6c67e44cd90de367c02284cd01de1274b8a4b2f808a5c52266c86f1b3e011459784cd19412cbe4378d9f0c8e56e2437c86f1d661354597486f9c7221bc6504e398c1e00c4bd58e3901de092445f891b08a2347e23d847f1a3e3b5271ccb2f0b9e175408e84a32f5d2cbe9008eb3165e12fc7784b2fa4023acc71c8609165d38e667e8e391942480475980292f56092445f88bb110a2624a2d808d0b9e175409b84a10172041c269851f2b563c8aa2dc9b928b63a1a900ccfd00525eac30795fa9c7333f401497ab1c723ca430692011de2092445f891b097e3accbd68452af6f521c97f52019c723ca43068cfd011a149c01497ab0b9e1754124886f116e22fc7598861110a26e409b80b9020e5ee271cce390a4f174c2ea804d009e149a783c5412a1938e667e88270426480477896191c16022c4378eb326be3c1cbdd89b9027238e46a9520199fa02344378eb32f7626e4bdb4e39a40238e2bddc0292f56173c2ea886d10d222fc44095670172041c07797b98e1e127428f57b78c3e33f46a981372f6b010c919486faf56183cbd6886eaf671264ac957b1824a0c02bd7c70f0a3d5eb623d85d30baa123424080ef2f323b52bd5ce8705660ad467e84db1e455ea630887030d8926e6098812f13715e9e38d8719137338e4b008f068fd3210434f87e9137114be38c852eaf4b183c245886eaf4708dc0f657a181ca514abcfc7750a9d5e761e292e6af3710d4370883681a308d406881eeaf3318dc23841ad836206b2bcbc9590b491a16bc686850b295e560ac8b7eaf270f0c57a44bbaf1a17e425d85948f971cac39693f0836706cc3e583eea5731dd495c5463930a527a342c6190d0906b60d6801a8a6714cc3bc964e887f518c21f5791806a49129fec1b327f95e3e2e485c718455e363e187c70bf15e2e0218456af132304a2e524180224902bc3c6350ef217e2bc2c5cd0b8e3022bc1c2dd2c515e0601e80deaec717342e49762aeff5d64bbec1cb12625dee4ad85a4aef308342a946858d0a17e2bbbc9211b655dd601597591256114237dc6fb106d5dce1b49256aee317342e480970cfe12caba8d75b2ea25d7a24ac8550eea1e8a03fc061092a01fabb7c01702c95db601c84951e3d5dae2e485c70b6e16f45fe576985a20c02bb3c78f16895d966278db2aec7248c431892f122612b40018450aeb317342e49758a917079ca45575f8b92171cbaf57618b92172c38c8528aebf1f842d1575d92962492badc5cd0b9219cc2554db38b9a172c6d95759811a12b2babc1cb0b495d562e485cb026214aaba9c4ad2ea3247c4ab574f90c654320cec04f08c1024e927809305120674430574d8b825bf2a5dc2c329755d2e33984b0a673007c03a53118c5a244c99c9225295d4556022862304b51a8e3f186050d45237e07888de89530e0c1228b91116e17a425449538466254a03ec03700be01f28a7c74f0eaa1b6a890c4330eee20da32fc06b2621196e32f865b0bf141c683883610696427a88dd14f22aa121c7c64f7b9ef6446c89049cb80e6272a988c64308e93f667be8fd91e9e3e44306802913464c441264f7b9efa3de423f8f7aae931df42aa5071a0e20d348814b458c1a2d12a48c19929225062398c7350e6220daba3c779106e1cd42ab57458c7209e2ba1c72b0e5220daba0c6210ec95cfe0af816127114f1e07893c6ae7b1dcc3b885f88fd320443f4573b90b20f1457a54eb845e53aab9cc6632af153aea758110ae671974b9957378f7e1eec4118bf70eaa58fc23592eaae6b010412957338cc24baab98c4991e3d5cbe3a78bf6ae5b15340348476ae571dd42aa5729a50225642d557278c1625ac38d938eae4b00fcb91c61508ad5c762f985f72e395c860b080d903e15c7e2f685f12c9e58fcb8ec53b002e11d2b7fd6ff15995c6e23894d12e3318fc41b570ba9f65c2ab8bc61b08ad5c5631184569537193454d5713a6920baaa11d423074d5c462f68456ae1f0194239570d880210345d4570b979a0fd45d94dcf845e21246e78440ad07210cb4148df8da250ec46f82da961f186458786c4ae131cb429a56d38d9a5b4ab83c23f060d5c162f685f30d895c0e87d82af22295c0610781ecadff2b943268ae2adfb1b0c40256fb8446106c05987ecadf31a0c3625631830250c493b96292c6123de3c183cc91b7197c32d92ea83eb236c97888f7120a0f840fa93e0adef50dca1d88df9276237a029c05301dd26e642489b908795bd631b849b0cd15b0630885f30d064c243334d699ad20912b44c3fb13ed2f4e5208ba7080e2f4a5a6c9f9169a2b2251cca392d11387e3038e1e90f7009c43d56bf83ce5b024e2c22913894ede1da93b6a8071b44a0154f5804a53d2a2ec60928b959963e29664aa5f1e04a9756298c8658a2a61c7c729854bbe00f92ee8cef172433b44ef8b9a13ba43cc01f10f1270e15789c2a88f1704a23527589ee49d237bc6f72d7d453601b96eca1ef40048a65017ac962c8a800d01705720abc15a9000a02f43dc80282ab202d43de15b90f6ace359c493b56f38c661b92234c4692861307660e8c2aade3445482382a922955bbe5ec8a430b3a2f5a9bec61b26f925664ac89169daf183c76b53978c1600bc9cb874caddb187412b56d78dfe5b5a9e7c63d04e91bc642393cf0de15bae0e49596add3))) (q (ReplayFast.packedGroup 6 0xa421984312ac23aa41308339054a265445f889b29a634dc1b281410e92393205ac26105fe360c218843306223894ab081711d5200a405a83651a7a0c6469b8ec1117e226ca6940b5886610c41888e252ac23aa417f8d8302e200a4ae08261067207d415280bd189a10947268245116e22fc45e924f110a23fc141828905aa0b4c33e831304be0e241c3886d24b204a419b872f1d8202d40e2820112e210ec3ec841e816b108405a841d0fb208bc9834313886210cc550431184c20ce40fa82a505fe360c05e8311062639341c182470bc22e42189c31104c207d415282ff1b0610d42178313130a0c64014802319c2068464382cb02360dcc75d83051d8219d437386a28633098419c81f5054a0bfc6c18433085e09344ca95a711e63b02189c261067207d415282ff1b06238c18985e10bd20934002831e8623098419c81f5054a0bfc6c180bd116e238c18c83111c990c661c184a9000a0c62188c8b706220c4e471924f04c20ce40fa82a505fe4d0414481a100160dcc293831e862322dc4718261067202f42f486790cfa19d418d838d085e10c45588ebb189a1094188870915710c46424866e84c30bfc6c1843104c20c447378343151d0c4613082ff1b060c4c67080292ada0c42189c1f5057a314a188c26103ea0a9417f8d83086210d473783d51be6559415f82bd1d463aec67086730c124abcae093e7117e101c6e8426183ea0a9417f8d83086210cc2178e252afe05c4a4e8331005234dc38983612b222d120fac2ff1b0610cc391843903ea0984ae08029076634dc1888e252afe0d844378afe862302f4219834906260c4457f43b385fe360c13080292b8210e40fa8723017a10c4219949d1c4a0c4c1888aff06960cf476095891c990c46188830b04be35a2189c433086a2bdc1858af884c31c8c6708171163e314c71241f58e460ecc71281f519c22c7c62941f586720bfc6c18435085e00a40fa92af049a3aec9bb95a683eb5704217843304c22c2421a8af906721c8c17f8d83086222dc45d891f13120c4c6f993492a8e0a747518ebb0ce2182478493e72e961a94a1b83fb0f6607d2189c3b31c4a1c8c1ea8e6e84c30ecc71283391cde1c8c189831105fe360c2188435085e0f546f99547163e0a7475d8ce10ce21824957802927ce22dc46083fb04c22bf21d9c3390e460bfc6c180bd086210d421781710052234c69b83652b360db47268e6f0e2617dc760829d0c1a09146f988b7117a25d453483b325322bf21d9c3fb07661d12534c339086610bc58483fb2b661d12469c433067229b4437c4330862558475482ff1b0602f40b880292b8204c421a8245116e218412f8a688e4710c453784399cde0bfc6c182b5054e3aecaa38df285ff21bc7128a81189a02f42188425086610d421782ff1c9a0e0c5418ce1150a0b2415d8ca11cde3aec6f98b8b067654c421c843b05aa0b4c46988e706320c6c09a81330e461c7c9834a85885e21bc71280bd05fe39341c1843108662a845518cfd14d92a0e163954885ff10bc21a886f1c4a395c69b812f2a260ce41b88ec10e362a0c17ec2ff0a320bf2541c86f1c4a0b2415d82c719423aec6f9922319c121be437937b1c992a065408a8326f63892541c431086a2a0c21a842f19422a145348cfd87ee39ba540c0bd086610d4726886f1c4a0e0c5404ca18576314eae68e6e90df05c49448d37031a321cad88ebb10de39ba576c4f52c1d26e601381c90175225e3048ce728b921ee443898f248521be21884332ac22c5c9448ea91d8221ec69b48178c5a194a3a4c43108660cbc1b6959b1d821c4cbb345c5886210cc1b2832e8a4f1c6c76044cd8706389204ad485089d020e2668eb30e9203bc04197ad1a3e3282041c4cd1d661d24077860110de367c10e802f08a2245c4c4891d110e244c04a8ca10a4e3bc440b8cfd023a020c70580970b89020e4378d9f006e55041058213058207b40414817899a3acc3a480ef0c0221bc6cf821d005e1144489891d110e245c4c485271de200dc055808d0b8a382c27282c32dd917162668eb310de367c3a4821d005e26e407785430c0219fc43088b3102e5e9c76a8f2900b2014a293d24f099a3acc4378d9f0e92087401780ef0c02586426284c3112e382c67e8f231dc655dc14095390d52101c7434095899a3acc3a480ef0c0221bc6cf821d005e114448989b90a4e02547789619098a382c67e81898116218204ac527099a3acc3a480ef0c0221bc6cf821d005e114448992251372150c62985c515da014c134886110ee06140c480e5011a0254a294aed9e521d244378d9f043a2bb41af8e8695db3ca4bd3891912ea1d24ab580ee912f586426284c31c1633f41588f228e931d2444b8f2310de367c164886f02da367a44bc897099a21bc6cf87490c2e1a5412c803d09c9225e2668eb310de367c3a493d119420094bd685270c2e586426284c31c1633f4791808b0c0e4bfc489886113724c0c6a94749899a3acc4378d9f1c721d247789619098a382c67e808b09863c8c3039335056219d444b89171aa626241ba86a915da3ca23a4c4cd1d6638e419c886f1b3e480467e808d112e354c1ba836f1e52397c30597a72b0e24644ba878f0e91225e4dc833910de367c74381c902ba225444b88611102149c05d8ca1054a52f2900c86f25ba367a71cc86f1b3e) (q (ReplayFast.packedGroup 6 0x18e4309879b24e25d0c34785f8aa570dac32cd52b2c29195e32c85df0cad18ee31d9718afbb17a44e04b458e362d12bedc02b089d5f6633197d78eea55e2abfc2112afd20262ce8808aadb00d4ab64a3d886e28f297cc85925f12bde05e8af688770d1c21d45338bea14cabeac6032b7d4a1e0189286a8830f04a2056478f7e591a536c02914d95f4e30595868623183c188572f806e095a0fac17903e952e615f94b8ad331dc4b9745c582821712028c5c900a15836215960caabb00a4aae542987ea5a6298ac6070d412be64289428844f089c98a43e187ea2be2140c3df05020f8257cc3ab15f15f460d485b701a15f3e16780d50609313633f8c4caf9b145c28a8304af9700aca9c57c981ba515e11b945685030a0431754eb81ce53aabe3c515060d5f162dd823eaf8708bcb564fd99fb23f92be0c21505d55b4e11796d2ad531b34b5454138f6a504abdfd1c322260d2c8b457bd81ba0b3abddc70f0ccd5ee636e82eaaf5f0efc57a54539046206ca2983ee863709ac2f3831aabb70fbc1f58dbb8d1e36ea119c2330e0b1b34aed46f98df21c14ba14c01980229442cf8bfcaf5b18b43018654af5720ac40e87a2af4f1dcc3225701840e5c024d9c2a713655e762d089beaf27483c1f757678f8a1f2432d4b4586962d12b8ac025253d5b262038b6cad435a84206840b14c55a865c18413144d576e42495daad3b5a747db848723555a76240847f1f815a36305845294172154505567189fa147ab20c84d2d4157f610292e6abf720944005159891a4562ae8c23501a64d2aae6c7770749572626b8800a6e31f049b855c1904620027eec3f908811b462e686d09fa73f2c7e9847f1fb956e630080570c564ed2ad9c85b15e91f561f583ed0406206497346d18da21f52ad5c0dd03e156963e088008ddb1b34376559b85665022404c96912062022ac8c7770f4d53a6112819b03a5241e48394e8ab1702cc3ee557f842620daab6c37302d155263848306a8cb183ca32553b8eee0e82a88c1a707d5518e4d1924f28c514c62e585c90a61509e014808d284d537e304867329be09329f3c60f2bf928f69f38a3c99cf2624abe4a69804618246738248873f0c841d0839f104629a2a84c60725fd53e695b8452a9a7181c15886a5253a4bfaa4cc82310321e9a067c84d019d521eb4692e6a90b15bc6354e0b8c625a72670c513060d267641187fe901326744048e0a99433384650545b84621bc2a29c20325cd514611b8448a2bb0f144684f419e8e3d0479f5123841a08140f64807900e47048a482ab2225201e8ae88072245457615382b522b9472e24391caa1f3040c87c54418642097a97cc3c30eee10cc1d183a1043205f497c8836a87b1cd429a53e78826288251eca21147a54ea9eec3c12c854f363df853aa22f432488b8361239141ae835835d194141ae9e69079068e41aa9e6c34506be44229dbc8370b0e354a3f9c7f90fe620da9bdc5690ace2dca838c0a509790e1e8388386a6ef0edc1d68aa2a68311acae48e86a6071a04341883687730ee454852998f0259c2930c61924b31cb43b2522f8d821acc2fc5223909a1eaa900c56715c9441e2f7958aa0ef37cc80ec14d24ed40360bd8e869e531cb429d4f23905620743d54ef18e9e1d542fc442590b210925d7c419175d3b560bd85529d5f214c7574ec18c420dd43b24ebb8c7e1dd423c4eb3805649ea754d3350056521a751c4790be612f2743c7750aa539be83b8345220d397e300862d2ae1395e886878b221d031606292409c9b0b046dd4b8d87aa2e341444e39aa4e48d44d14e25851a0baa705c2270b3a176a702ca73139301cc4e44df38f0259026e8c48d1c0a26ea1c3c387223d367ea288ee291f3100418594a311f25262292c04f10c62184292950c85ab0b549c54d83857648f26b4c6172609354e398853a9a6f17d42f886649a3f1c3c3364cfd89ea11d2670c34b06ba0d8484e4ca199420d241ad916e9943432c1a190aa990f4f740864c5382de56949db4c4d855e1aa491793309723066420381d48fdb167c3f64b0990a65422518c5ef0bee1d92510ca21147a5a645184aff8fce499a328c08d0ca12bf6094853a863b0ce4586426391c61c6c09788b310c2098c18e4af98616458257bc0532e852ae62e9943c950b50e419b4a8185c609da536c60d2a2107de307958682270b74a209260821b04340fb8112913f10ac0b7889e94d308341f7497181ce53e2446c7c11119234e42c823b25cd22f642c979c90df123443b47d98bda17d43b2474984ea09cc2f995d08e47216457a467da79a4eaa33cc8592f25149e47c8392899b170440244a98b8207c221dc71b07aa0c6a21cc3c50eae1ea2212c3c3083f1ddc3d543b38be617dc19a965c848f180c1234285850a32ea1c6d00d054e40721c4d6932a2e0de21c3c24320e245e41a490d88633181c300860b23f10c4e3ae85f50ccd0c4630096c885ff1e2c96342fb8be617bc33342d5a4ee484a130d4312c5254ba12fc777074507d6191839e838b51640f440b59cde098419c81f5054a0bfc6c180bd086210d405a8df32aca0afc15e8ea31d7633843398609255e570401493e7117e1f3c3f188851d8226e405d8d37036e101c1b9836d1456133472640b5886202d41ea8e25038a3b0469e8e6505f507160fa82ff016a0f5471281711b06) (ReplayFast.packedGroup 6 0x22bc489886d2ffe321499595b51ce64cd474a4c499676020c33a867f1d2a132c73e4ba18ba2174c12d9811171e4c04506821d06be0ce45d0932b1ce52e862e885d304b660445c79301141a08741af96191cfa023401380ef0bfe0ce493f8ba1190a309e15d92a8974317442e9825b30222e3c9808a0d01de5ffc48985d10ba6096cc088b8f2602283410e835f1d0604c44304b8f89da388c1af8d24941b0ce430b825b04b2003cc0b803d02da4f44c08932b303628341af8e83190a39cc66f8e79301604c4305804f08a6244c0c482bb1be1283619c861704b60964007981702da0a949e898112656606c69a8c631a763504305848108a6245c4c48a0d2baa357a506c60b0fc655f450d8b8e84b7283419c825b1cda392c1ae835f1af634b49d8821c906b0064150425b941a13b470e8219105a20d4029825d074a492c6248a0d09da38743978339105a086441a805304ba0e9419980130662188412d8827042636d241aca0d106a34b419c8c4927a235c241ac613141a13b470e872f06722cec0418835104e086440f85cf0ba6084c416924b028239946139313074a548c1f88e691af62e843b297e719b20adc77882952c2513b6506833909da0d1c1a283431a365254bb78d2c9a37359c6d88d1b2a81525666293c58f3e156a662cb3b010608742b881372a5a32fa276c309141a13b41a68e4b198a3a6caad980489db0c242764f03967613440414d1b9cda35a46d844ed941a392c69a8a7709da36046b4821c94ef0ce453b8c459a6a2cec04181372a5a337a53bca0d1c960ce43cf861328d217d4bdd4a0d941a31149898a77067e0cec69a4a778672283453b861704b2004c62288270426095415d83f12c2a4c4c71183511a493116506833914ee31141ac8353276234d2622ca0d14ee0ce49d88d6706a23a6a53bca0d043a0d641a88a7700a63a6a53bca0d043a0d441ac8e9b141a087419f8351067209741d48e230c4220b410c83a5104e084c39783330662004ca4a4a0db03a0ea4506815118912836c0f8053075220b410c8c45074a18e430983a30e5e17e459d808326be0ce441385d30426346c6cc8d15141a05047328c270a823604a9183f11b5632fc14a82b914ed346e2e985d5075220b410c8c45074a4e2c1a7935f0ba639e4741854115b93116c0f8053188a346c9e28f03303e014c6228d1b278a0ea46b84d1b9a360d546b5581f8752607c624582185622d3ac0fc3a9105a086412e83a5188a6076c0e8db106a63602c0ec357069e3a6a622c3a9249631146ba833b1b014e369c682788af3247c49f8578aa2b4a0448988e30e36577c305928112320ed4a8a581bb03600bc0128c62b03734ec0108c8ab0330aac50d4c49b0323124696834f1a6960666bd8d1506a23602c0bc5d30baa18dc23c560b824a582aa64c5411a9a53245ac42d78c1e0d5416b44ed89da3a6c1a18e44b02b121423e8c8ab02718e433458119ad25502b0fd61f0979603e16e82bd06014c5e3819316b01b174c2ea9798b01732142408e78ab27120c2e985d51d42123cac98c8ab00700bc0ae9323089d35362a092c888bb17442e9845d2602600c6a6452fae96002c29758078e321c6cc038d989e271c6c4354e418ba6174472093011e2560263a585e92485601eb008d74a8cb2304a325727869a5c9ac02c18f190928163268a04987b30f452957af8c0249fabc9c2c9148d5dbe9898d7aabef003cbb755858b9e5b9c3cf8d711a5a3c0e0c98c629ae3063c63ec19118f92cee59d85cf0ba227fc570859d15bd30fe98889ba97bf00b4a174bc38a220c1a5c3c7a72dcd2ceeafb8b3b0aba561259dc2130b32082c0f780dd0b9e174459d8bc3170e1314c028e7c9787173c5984b87abee2cecc0385990416084c0f688270b9e105c2088405170e15bc7818bbd2c3253125c3c827103e173c10985d1170e2f7c5e197af15ea5994bc94b3babee1664105821303da575c0f780dd0b9e3a0c59d84c509b635c43f38c2e9677207c2e785d1167630fc20b84110fca2e1c5ef98091e2d3c0e2e782130b32082c0f780dd166207b440f8e7d0fca105c2088f0316fe2f64c04c37315e9601e2e78c2eabef1664105821303de209c40f95f6b00b15bc611540fac8a503ac01cf1706c2366222ec45d1ace34541a58d2488bb117472283491b6160063d196e6afff013402780ecaffb1c6438d8ead2c0238a2b39c53b0e5a1eec40055fd8b7a53b261ecc3d147d514e1df94532ce60e8c40c95fc8df71c1c37d57fb8d5e1af4b9e52cd80224b32bfcc03328e95fde3ac87510bf15f860a0836d02d12e3638d86050fc619d43a5899f249e238c5c6486b8c161f84435932ea8675f840bd8550927b400c81f834b2041238607293ba913f1e7ca3448918462039442385c70d9e24f449b943311c222444c9931905b6044408794ff0de6007c33a85fd0d5226144c6924f244a22147718e9d2a72066444f5231943648c463557f588fa4162bf9c6130ec95fc644c87a30cb65fbe30886c4a43701a490d57ed8cc219742fc56fb8b3e5bea9fbc0b327ed5fae0538691053d5fa62828503060d5f9e12e935d0c72014abf2c2ed288d5f8e88c834d22010406080801aa77708c49dd57e18a9e50c43bc8332ad0718e431b806d003556be1b195af04b14b7e114807325be5a0abefc043287d249e4938e0aae33)))) (q (q (ReplayFast.packedGroup 6 0x383a5b8c25b0b9e174c5b8855d16e529de59d8083090a13442644a1582aa35ec7258f031c9e196412d8b3b01065024acd82b519b2138c73447438d860c1a0aac74302aa207c2e7882d170d1d0e98987432b0a03ba3a1c1550c8e0874aa0874292cf1344645474398fa191c3a148e9858e4c9a0aac1551676135c0414155969e604453b981b11d20874077881f105a259c3c187a306e24d7c3108a1504aa003c0088013054a2e3c5d0815505762e8c613825b0ba617442ea844f30062f2448981c91d46218c62e8ceb1e0e33da613ce291d7e33946fb81c92b592f2612d8601089e600c48989170392493c4c48d091996270c6784ba38a8632146e88e729743188441382132c2a2e841f84967843223a44138213105a259c1b8862100a628541e6825504ba004c6dc83a692cf2d3c105981112cd2e3e22e80ee969f2cec26c808294ef6044413881f0c4655a4bc987ff25b6082c59d80830b9e084c2e88e32941b4de41d348e9a5ba23a2505c12f300523a6474837130222cec0418827103e173c10582130ba207a426b8ba292cf084c0f48b3b0106209c40f85cf0ba22e8a474c61730222cec0418827103e173c10582130ba205b412c800f002600f4aea82bb03d20fc4474879f174523a647493f305e24de2474c20b042607a459d8083104e207c2e785d1174608644169615074e0f2417c8667113f17d43b14659b02a1322279c25b19164b1c65944ed8ba6174463a93011935132623d845d01de6034648848b1d41117623d84892b250a5e15b96aa84b7096c27683391676020c14b84f30cb21174264835b0ae204dcab6814102ce079c66844c9852e196402980ef08ba180c2e785d314ee00b47818e730912114c48a8867267e5eb222ec4c9052e13cc2768d750e5e0ce432c8cc508ba014c59d808311d23c0c2e985d52f6636646c68dab1b0e11f46a68607005e53e2279c2970992096c27683391676020c2798c8518d231d41ad872f18c60504a918c5d113e04da279c659067213cc47bccc502a21d0a279c65901de123c14b80530a8613b419c86030e8605446228bc909e619544bc8983244a230474e956707020ad46d24743831e15c232cc297278a096a14bc4c909da0ce459d8083052e36c47228e9b06b6359c0a08521296a32ccbd284d11d89148659d8083056a0acc79d84e31a1d0a5e32c84ed1c4613246c083611a6a050419c94b50cb22cec041829709a239ca14bc65909923604642848b29ea244c912860d09da388c12d85cf052e0e041ca8dc1009a0994b5596e710ee0b4415283c32c490a5e32c84c91b020d8469a88f7190a122ca7a891d123225d4460891310c614842768e230282183438c825b067220b4a4e8333079a0f1c2fa85f70f061d0c3e7829704ea37046a6804d2d5621dc73c82a5020e60345058300852f209c10983f11676020c14b82ed05e65ea4a458e9528ba337a47bc4ed1c4613246c083611a6a050419c8b3b010604dca918cde8cb3132427683391676020c1ae835f1aea34540a08659026e548c65f465989920d747818d8706be34542768d7504b6259c489886311ee35acaa2800f0cb1259e30584ed1aea0ce459d80830baa53d463480352c1e489c6c681e708fa32fc015845291ef13241ae835f0a423c0c68a8659001e00d4c0b8d8d2c42353232cc4c90cb121b63f1929e8cb30d741af8d1509da35d40a08f348a43132422e8d991e2e0d74741445d8a424d7caeb845c899313b4264865926be580472246598992096c27683390cb2391471a8e232ab6188463a886d01de014c47b932b1c5123de416821904ba0e9c2a1825b0672180424689bb122a219c47b865490db096cc0884ed1a4a00840988339265605b412c8e29054a003c01e981719a238bc0e4804f141a0aec6f546598992096cc088339104e084c436896707e219649e88617265605b412c981b054a003c009803d302e58547738d671e2e343c70c8cb31d8a013c09881c9141b062443f97ca8cb3209c109896707e221b42648339141a4cac10e802703922d3c07786591e2e38646598ec50262022cbff8b8e969f096c19c955b26564aa4ada8e191d8a0a945a78f3a941b132412d8339141a556c95482c71a1d2836413821312ce0fc42648339265603bc2a1825b067219646878e1919663b1401e953d137656bc79d89131bce489450b94af0e260e0419846598672188432c496789920ce450680ef043a259c3108ba1857609524b3cc4904fa0ce44b38d0f1742309c6594ba186725ffc013808d1e2e04c49958ec5171f4f4c4dd4a0d86720aec0b6486d8992096cc0883391d0634d474d81310e5e227c5068c4919be586473e808d04b6604469a84c91d36556c64280210e5e0ce407780530a865ffc43688cb295e0e04199801305764d1a506c4c91d36188419c882704260fc432c44c984b660442e985d1171e4c04506821d06be2e8466f8c49099237c2624c33905824c9a264c5d10ba6096cc088b8f2602283410e835f06722e8466f953d1d2a3a0c098871901de17fc2a18c49142e22c44898d1b190a0084bff89bb001a39cc04b84c91cf9346e2e885d304b660445c79301141a08741af8e830e3203bc19c932b27b239cc2f695b92c5a39e25d0c5d10ba6096cc088b8f2602283410e835f1d0604c438c80ef0bfe150c19c8027174237c40458c491166) (q (ReplayFast.packedGroup 6 0x45410f4d258c3e496268dc9dd02b2271a0a7c20f042a053a68ad615066205e431a4d0fa6f62a72349c2950d253426013889b110a578267bc145030533c66ed82448c6b57341d286350cc933ae414859491ff183476e488391fe220a672c6090c1a43ca66fc91f127e5d2c005852a99b35d742b54cd1929615aa665c2b70ce6225a0ecc67303b1331641b8332997f163425e4cb38dfa598a25ec68d0979162e2c5957e995b5e342ca496d88625d9c21f48958262072c0138579112a0572264c08d099114be30286730ade1c644b685eb125e251429744b9835a12e40544ca189721642527c5a10b36293a64dc1af0356006a648d5832d25322e65097e320dd3216190945298fb1c0430896f498eb21442dd85dc98d34d0c631d38905d5317615d82dd2fd531260338063043d1fb62468ed6812304bc38d834d0c164a04489891d1232238c48f889d12ea577c18f952712d654843a5816f03325064110883b11f61fb410080910959311626891ac8ba717fc90f407780ba01dc02d85d2988315b429e4c27aa5e28ea60cc0372aa52ffe1a695de97db25ac991968c97bf00640b44bc983b6087a5d1c0a3043d2e863bb963c971f08dc9cf4b858c224c74b7c47298c32226451887290e561bec3624b7b8eea1eaa5b9c4990aa92dc65b88193031e41b25b8cf7503223d52029c05324352d660299474969f014cbfc4b4380a65c6231dc0530c751bee02986fa8df3014c37c4b3b80a64c0a596c053276d2a160298d528fe7014c3f94a7780a62a12533c0532f3514de0298536942b014cba349b580a6378204cc05301311cc6029873092ef014cba1496780a65c6a4b2c0532d8124e60299120919f014c9fd483f80a64ca23d6c0530f5920de0299438905b014ca63482780a64b520a3c053028d207e02994788cb3014ca3b45d580a64e822e9c05324dd174602989b48b9f014c9ae455b80a64c222a1c05326191486029927089e7014c93144ed80a64942271c05324bd10fe0298836843f014c10f425b844a0fe421f9380843b2b842ae8adc84335cf43d3420b80a6076c934415580a6486c23a41378016001405c412d80a61fbc3fa86af26ba17e2077c029004e41b2076c12d03720572041c02b258d014e0aa960b0432020c40f882d08fa082c2a080532a9e4d7c09b8d9880a703bc041820b0a8208640aa821d00ae245443380ed26be014caad956f1cb503b640f882d2a9d020e59d808301da096c26c8cea84b737f40aa40ed89c605546fe80ef0432122409b80ed1b1904de10c825b1dad03b607780ed04321224300802b08a62454433956f1ca624644ba813702aa096c40f882d2ab61e8c773878b1b962a741b18e2e89c708640aa8b3b01061754b078b4f19d6130426b8ecb1dc2023499a82190c0e00ac0aa84a30baa583c12d85cf123a245c44388c113124abc6c694bd054a02e4956810717fd084e1689577119e387a105c5cf2dce138c10c847d02aa207c2e785d3105a24e45f68c1b045a082c25187a28417174c2e78c1b1676020c413820b0426174439e87570b863084b9d94e3107e1ecc5ea896512ee1fac20883fb165a2eec06e939f06da0fba271c5d30ba2306210ccf030431132695780292aad116e2fa85f10cd1086610c881f0b9e20b4c0081550b9e174c2ea960f1d42128c707845b0aca306a22dc5cf0baa156422d8c0888bb18c4459421982aa173c2e9845d1876128c2e985cf1e060554264845d187611ecaad8d871676020c10c8ce52a6a34ec016935f1d5a096c07785430c062f7c1258b43116e15841b3893f16b238a222ecf031676020c10c8ce5099254d469d879f08b913262e796e709923c0c10c8ce502aa2cec041881f0b9e174c41685d10f561d5c27185c31d7e037473994bd2c260ad46c344c99e064d7c756815504b6207c2e785d3105a17546208a9d0f56583c7508541170a15942518b7084333c0c2e784c91a7604dcb738f0326be3ab42ea81552c1e3a842a0879f1c9e1e7c40f820b25ce096c10c85d3105a2dec5ea836d07620e8c5cd44c99e0613242ad879f0322393a264c5cf2dce117678180ef08ba150c0aa825b103e20b43c187ab17be556c6c34155899219640aa825b1e063b5c64544c9832613220aac4c902aa064c63444df9172219c5a844c9942a2cec041852109be13244b344df89da32cc2ad815518d2096c3c1879f01de014c2a197ad285e260c01888c109be322a276c81f0b9e174c416873d2dce4cfc3d186591c1e13cc38d871909d913ce39e849d09e51966781865889bf0554634825b1676020c26f84dd18ba4abc65644f382aa31a4645803109e51326225847d0991148650a852116e523de16e82ce8a4314842ad45718be2199a290c8f70a422e3c38d87190ae2063c2e985d114cd15c6aeb83651c69148647b8a7702aa207c416818f0ae20dcc3d18db1093a14822b8c5710f3e359a5c7c783103e20b439e87a3093a29dc0aa825b2d86361c011860d2a5123de3c18a7704b623dc3cf8b8f00461274290860d17425ff4a944ba18f061e7c290802304b62cec0419409258e1c4c38d87192fda2e84acd82b5054e390434384e319952e8674196011c45148612d8ec52812148474d493984b6173c2e98938971f29dc0aa825b1b62601cb618f031b0d23de3c18a7704b603bc2a188f7170f008ca174b7394ee) (ReplayFast.packedGroup 6 0x1a26344868c958f5eb4301942c87730ee41dd965e87730ee456355df8fe2566a739c9391ce5576eb4c934301952db620d840f16d9575e347868b1c5d285649c83c68deb1bd450a4ddb8d7e376a74ac84d100139e62198e948fe75b5c3f94ac99cf22b22ae3c3e32b8e0cdaadcc77729b556be2f985ef0cd14c26586802b2611569668495a4ab5b1f8ca2555a5934a5482acdc82310321e8a55fc82b104a1cec36d45718bea15c2553caa707622afaac9c3fb156d562e55a8ac107f62b9aac2cac115ce104c4ff4ba588262e92065c84d0195296e52f855d14b54d1e3ce9346940b17c43624a03940a280a9b1c01326c555c6ab8835b0686429aab8d16b0692431a91ac9a3246a31aaab6c35d2811555e10281e892db21544b64077802a01da096c6bd025954561a69514a7ef103c9fb53cd868e2e32524c7bb2799283e5248a0e9c1f14647074bed805e2fb2076c02701d9553e3049818aa8b5cccb9b47c580566082194c7c50651386616096669b630b0470c4ca1858636c20c5c72f031506c60d88ca0aa83214cad2537d893e4df235ac6b50d5a17e22e7c25d0b9d01464758050a6834d04b95553d804a5eda368c42d0da1534e33a94d298a710ac62947e988221fa2a31c60728c554b6207958a9b3f0ac46cf4897856e225aa94c7812c615246203949092cb1a044b254e3a52a09bcb2654dd86b60d7485d432d83560cb2980d583260152b60cc94aca20b0d741a39104a98f17cc00a8276a96b2b941dd8ac0a93b2f7420c8a42a92b1ce4aa692a0a33312148cc548b8e62154aa3ccef10f4d0cb619683f0a8ef052410f5429a6ba2b3c4a98abc86530ca41f64d1793f62b542098abc969b50a468b8b4ca853281cb4489f893530c9c1f54841908258144d4432d852a0cb41f74b5bad922d6a5d7d429175d51d690b8552a8a70fe45d94b0591b63d8a580c0a305452ae65128b6508262dd2091c1471509045e0918117043d287655c843e94132c145048b00941f28745078b20963b213c4014a1994322c72a1cc04106d2094a065d73d1d961fbc21f40bf817e032c00d4ebf83523afaa19c97728d128262098a0896831efc21f4a1994322d02a17c15f02c2006a75fc2112afe069c75f4a1d881a102c50e4845908a10f29fdd71d2c9d173e05e85cea7a74d5cb1494e508e14f1642a86fd0f3225b2675c21119d54ede1548f8aa74353744ff41af8bea06bc2c2801b03564c7a9c7c20d01524852511ca4914461044514535f854a551c9af53478f2e4d1a8a1d03122160aa48a147078d6a1ab438387032e7a376c3f786faa7030fc40d58cc507d94dee30c875c835f06c40d787cca6bf35f466d82a91bdd4d765fa8bf10b4229329a3cb3b2fed4cfe56283b115552bae575855d15e54ca62768164a61b25dc3ae4a15942a5d242fc5309805e3fa2981c03900fd4b963be864493df1df44f752d58862087a93fcfc51f6e3d7caf98f98a4bf3bc43ff4f93ae060ad4b8182ab229530067c98f7e949f3004527967f14a53e4e92f8f92a4e30e941d3836307a149be0188e5ea1fb0ac48a54f71a1fa3dc41578f76a1fb0aac15a8f8aa1ef48541e7438da1ee0e3415682b321f949a680a82af2061498e2f685f50eb9497e1538fc2a4b30d5c76b52518c1e589a90fc68f0539486e1579018a2b31a3c21f51459e8a3dd415b8fb2a1bb21543d1882f10aa1e8c24a90dca24346b47e1848d2389446e88d82b9055a451288dd1950562450a86ec82312cd433632f847126ae539280ecdf30cbe50c27c8c06d28b13e3e14e829b0be659b27b1c84f0ffd29262048415082e29221d1c77b07453d2e02197168d071a0c3e64f3b8ef60e9a79ac0a305413c5e3e487c52fd93c1e46792e49b0318e46248d809e07185c96c4ee7905620743d34ee1a03a4a5276ec6372e913b3e41782170aa93b2eb9e87a29d8b2cec3624ebf96761f3237cc6190df21d92756c619220e1b12751c6bd0d5e1dea750c97729613a6e94a93ea974321645d0447780a611da74ac77b087d39b673696d1091a5a92741c84d127139f626b823e939b0ec44e64e7987622aba739c5cf04f139b68269053090e3d22734c1f32865396e34187c50bf12ae655c877d0bf120ee41d96fa870f3b3c24483869ca717dc1504e4f89125fd2726cbd50aba2f624f7c46b0c8927ae4f5859b13dd392e87790d7091a3db2722c1470a7139063c5903a9c6b18ec23a477f8efe43547b5848121b91dfe3bf848d08fe3d8a3bfcf61090e43323bdc77f0ef617e2346c68d087d38ce2f78bfa9c5f1e5c3ce843e9c53123c2418f4a9c471a1c2fc4e1d906e483a70cce4d0bde4b626d2c1931b49383eb6b96589b8337043c9878f238d37f60158d3a9bef37dc8d58483234937de23e8489236137c605a8c81091a3a2a6f5d38f02b9379e88d8de722b23e3a6f3c47f09023e426f0cbf12cfe29326edd73d0f4935aeb4e8d6b234937068cb878b232536e66c688232c8136d604e95db0535026e04d80de9b6318742a24dab9aa61b126d2c1911ebd3666b518fa49b1b1d5c6c3c84d0ffd360613c9459242a087a6bdc82310321e926bac1e503be087a6b8d5e3081e10445034d6ba36212347dc4d6786c23b5a6afd19706c242b2196c32d0bf1354eb9e85429a831fd44bb4d3b8c0255c269ac359223109ee2e7827a9a5b050400d411f823e))) (q (ReplayFast.packedGroup 6 0x4c52baec41b13e55ba617896289dab0cdcab08ed4983f5ba460f88550e1e3c8c99b893904660be43ef56e9983e1c3cbae96e90a362b32b74c8550e1e1eac3ba851115d1307e3878ee10a365e1c28d823305f20bc44d696e904c2307abc3cacd2ebb5d748cd848f1f4d5d76244848b1f615c4ea9d83aaa9173b742fc978729153e067da83611eb92b7656e856115c914d639885349ee73e041ab83411ee53e067d1833d1f0156661bc959906fd4666bd491991f4d5c2e01e93aeae070104b7641b5802e06d2b7dc61f16a92b464e88abd15965b4c56856d193a202cc4fd56b58d1e1f32af4d4971599531e56894018d3e2b52119c2330a2e500281ec65f2079525e2b48ae4a823143c336540184662344be353dda11a3fcc15890c887572aa456083ab15293f1e2478fc6a6ef123414b52ed96e25fdcbb752b9875e2a4a23bc63708ed49a637190f902065c4a8a7c5130cd908ce1198a74a237233c2fc50f58ef60e9281ed52f08e24d5c31f83a49c831b8c08182ea846708cc7208ee18a2230b2642c2dd0e920bf4642829d298e0a6a720c2332f361c3c1194ae9929e157e2b2855f15d11d2616e8748836b00540da8c489aa71dec1d04ce18c424b62668c025005e3d725bdd7ed16e31a2c347852095df446c934903c95b70ab487a4a97893a010cb914a8d819e21343ab899c93fb0c1c17e811905d51d3648c878b19a11d1e3a685e30e8d08ce11996e68fd35364976885c846708cc3f489fd0f5208743ba87ab10b21d5c573819303221f7c54b8ac093fb2b845718a8d046627f4b6880ce93fb191c57087e90466125c27f851313a6064c10e943115ce08c4a00975d1332223c95889fd2e762a9a54bd3dd252a10447328f5e94031a7c41e96fa8fd308cc50087a90e7a1d5c10e8ae30eea1eac42c87e928222b9a3f4cae315e62b1411587e92d592806500971a951b15945664a018c8e08cc28984ff13a62804571823313a608743ba80cf15ae2b9caf4940115821c8c4ff4a0189fe1974330864715de2b6436680e72bd22b14217885915ea2804a4b8af32d6a1d5cb998a8d1aa5138e720903e822b04542714233adce5c6c11997d9043908ce670823310b22dea546c6af0ffd1b7604e83ad85c259d2119d71b04660eb436e8a99151a15747708a968dbb4ddc1db8ee11c990eb654a8859085e08ccb8d9703043a1b741d68aa884672a5456d971b0cc62b845b8970b043a2b8c3238ac104665ccc56b914f2572085c290570bae36198c5718ae116e22b6c53a8ae70e7a5046a088ac096e310bc56d879b0f2a29d4b8d865d0cc205b4bd9945102ce27fc778854316e2056459d868b2e16422abd9cadb2e365edc10e570b855642e256dd70b15b62134b814adb94ea5c6c3318ae115c62b04331864704665ecc56d8509060d5edebf9872d092e5e7a1d9d3f3002e0eca770c49728613386670971a8dbb1984a978261252a3b8493b94e32c2a1b7478b8520af674b5c48589912eb95dbe3cd87952edd1c163828c08954b2a9454946aba4ee484c2a785510c821aaaa08d2d70fd350443f457a9891611f47d4579bada255e2bb7c54312ee5fcabb3c42f086a0bf2baec69f0ddd5d1e2b28ac4ae8702cc4f457379f5e1f847d9571d8c6e19a2b8dcacd0aca2b82552c3ad15495c667ba8fa5056a3ecab85c8592e071e9cb68c7750439357e6af910a866b51dc19a5423a8464f240928bc2a8470494a1156b794be2f641fc8bbcad432d841fd8b88a93b5a84a4e8b66ad3b5a745e68419147d508e68482bb006e4da403c805d00b65b441e783d106c6508cb5b56f98a220202b68cd09006e01e402d93690576556cb0597ab05d65ada684cd09024a10d4b5bc0810a220c12684c12501022f0c684967f824a0204a5bc50f2dcd342609280812da21dd4b05849928620f1cb5b8339259a592401980350aaa0814106854f054a127c23d93630a220c1416894b70eb20d9cb3f81e9137a0afc26184d714172d3450594091a1152de09283052c16566ca5b956106f941ae3bb906aadaf1d5cacd8d8c98431574610567f8ea24d0c717967f0d1e0b74bd397f6acff59fc16756d1824a0204b64c50f04395b061599064ad4b5ac48e2506ba68641aab51c2e5074d28162fb8a0495672b5455e83fb15655a76206840b14a55a2656a841313f553ee5f889bf17952eae5d5840117c12dd6a7d970b16e959fe0198e3d18c559b69c497b897732ee45e956678d861adc1835001806a078c0ee8b58871b40041c656638be64d84bdc51038c2219746d54bb988262ee2835d6010a850d1e1a3835d068645e21a3d11f068e440a645d06b1915451eab89114a203211c41e8c2ea1a7401482881cd1fe940160e781c921a5282e802910120de444450591129a13469c85e91a9228e41044d181cb1a122352af8c7f50fde39e2610d5f11841555e1069556acbf0d6c62a563d905e20843d15631866a59844da53a3805e4e8aa3bc14528ed58b62768168ac4b20bc41087aaac43215c4288760883f215c20f561987a20f1c42b87770f45583e3e088ce8f4b20bc41087a4ac0b186459d87ef0d89282e0e58a0aac0309bcbd344bd8fe21efc25e84e4abe7162c09152d5a4121cbc0a4c149028a4b541984a9b953a2a6c5494b7b96f60872af1c84d0f495786137922e9683214c5a0542d9d961d94346d66112ed) (q (ReplayFast.packedGroup 6 0x4fe47f482bf05960dcc0f88c252d0a08fc4839308984b5ae4372c06b0dca282e36187608dcb2104616806b0c321b940358373067218649fc82bf05920b2c15286c30eba135c28984c3266607c418282d114153086af883ce97bf11b497246e5885e111c17686c324c64c3435984ff0dc92f7605a848b0912328a2c1d7b30aa514de2c18536979b0bb41e341e38c225c720eec1e303ba087a5e3cdf3177f3b2c93b4aeb80222f7a035c4d700d52836245847d191902a605492169337484c97d8e78908b2a742b38b7e90034bac4004811a22245941a591ae8e6f1cdca6243e7843e0f9c19a4771a42a0e9a191c1c920bd096e188860d0c06477a035c2bf00d608fc191961900d6096ca70881b29da08fc165823903de481c0f8836502c251641e783a704da5f3212dc06b057e096c191c611047e504442b85dd047a081c182850f196619a431c82ea84b701ac11f961900d63fa415f82c9059620441b2804704b6215c3d187710ee648ba12dc23f079e096c1ca832310a2200411e88250ddd2046164837d00d608fc15f95f71022215cacd963d2f56177411e8e73040e473a408c2bf00d6241c11f8fe9079e20445a68844920f0fb41f5881904061772422d6851083143c5664811847e0afc35f8851100208f4975931b06091d0657389ff08322a5239fce4106091bbe63183048bb32b5c6e789d284b70c241d483cf06422b04573958513fe2b9455a89071089068ea298bcc812b1dec506406b857e0b2c0d1825b00d6025476585d903e205043778ae10e7e0f1c93b8c208e7f49f49f846ef859607c42e28141057e2f1c1e845d99dba096a234cb830b362df204ac2bf23ce54441659207036e01ac12d81a31fd20b24152869507520f1c1e88777074e4c745708a950bb22efc90286c108d2166c39f80951c9a1bbc5eb4095a5ae266c04a473f983a3094377d4310c864a4204ad6cf0dde204436486cb0c8e2104b4287410e7e02547bb9111276a4bfa234cbdd18662bac77596cf08d21b346074bbfae1a2f741fa8bbea63b3a5498e8bf6a3cf01ac12d82c90b42059c64545a196fe289c2d086c31705473e1758304978f213474a944f104a26d25d5d48b175610341fa8bc680d7096c165806b06ca07c476ec6c3220901ae12d81a3057e0b24165837d0d8644140af816100d60f0410e82cb240e096c0d187750aaa484c57087750596481c2aa82bf0aca1b0476e959b2f56318c261830527da144c90584b98b362fba035d1ff240e0f3c42f806b15c230840d480d129560c141d3826d097144169d08ae080d710cc93b8781286237cc03592fb0036516459680a88827206c8e7425b83460afc16483a904b60f1c1e887770826441476583970aa60872209cb67137e2dfa12dc1a31fd20afc16482cb054a0ce412d81f106ca5444361958b23cd096e15282c91fd20ce48f381a304b656141d486bf0d62104cb5b96e71d2a0f04b9e87bb1daa4dfa209c7c106423a541e7425b857e096c5a6873507da0fac411820d0aa63934575841314b5479e7df91132352122ca04425b8d621afc1d482bf2cfa0b241be815104b65b9c8f38e952b365cf497586370a9e4dfe4df8e4c84b72f646158a5f2d5a2124486825b114e2ef4ac1937f184630bc20994e8a9175a845b44ac595e6564c5624edd9dba48e2a16c25d242602f42aa881b0de94c263618b4ca3cf0b241be81432dce213474a87bf2ce51cd6ac1969307da0fac39a954c98d30f0454c44b98972006a194c4c32ce10c9e194832718d1068e8f381a2a39f208c4158a1c9d974c24b4941a38d661b04361844705ee111415f82c90596068cb73467d891a5aaa0d1c3a907862a5434a8ecb0c8e10bc0d191cf15be2b8457189d315ce166c33e41a39d96322c8828167269607bc0d49207034605a400788f92e56522c24b927491f32bac61088f8a613560c9505105a20a5efa8e7d5832951449621697a0a0eb266c3775073824a0c127f4cfe90a1e473a7f4d42d284534261e28d089faf434ca049309089e24744438fd720e63fa43289074812b00a41a5913d22ca0254a9c5105a20a44941a19182af67208c415882f143905260a48332aac3130c9c7542d85ee02028e7c2c91a12473c1e196e6a8530efca1151cfa39e4f229c7ce41242643e28e7c2c91a12473c8f3c3c52dcd32466489560a39f0f341768447085e128c36186c109fe1acca1650098c7617e27ebc1c9039a402268bd7ab198a322a47ccb9d18362ef447c8c2297c3444c1aa90c494cb4e3c352441b8806106c5d9433b86760d3c6b94a459fae479c8e7848723bd20d634783e5106a29da2cbd78d0b2d286668b9428882328642088be108362912208c411081e2992b68d6d114e5530e17e86ff05d54a46a6192910bf15ea601780251ebd0556029821f02aa03f400d579b855a55ea5d1c0a117455876009961caf0f05044da56b58e5e54eab4ed69d1e9e12247a4569d8916123c829519f8fc24562383cd770686386a35cc7070d725d9a8cecac5081a2bca600d19f23461f948ce4b1187ca5ad2508ca11080e2c424e7cf71180125b642a896d136927364e689cea62b320465787e31951456698a932e95735a7455c4b1f963e45645fd528f80564a3abaec675251d4e3e94e84509a8308549c74a6b94d65d7454f46b59a821fbc31d86b4aee70104bb95315a53a) (ReplayFast.packedGroup 6 0xac79e4a07a86239a2408c60108990d1e1a388108f3b2db451145978b2e331237cd4b70df21e643d0879d2e661e843cf95c88f3b198c30883252ece3b1237cca070df252dc19295492d321fbc3cb879d0c3210bc59d8e2f2bb61b541804a919676402237cc325296e281caa487970f3a186421783c50df23b12503d4b7140e2134acd95c8940f0c943848307296e1c24192850f09fe2a44a8993ef0d2a0f0c42c8a0726c6356468b8a94940f129422c8a0695231c24a5b832514cf0f141834a0795c62b5c4e991010fd10a2e33f828a907720ec4e949efa5ca105c503483b907627fa4efd61d2ca1217e6178567186920ee5728ae710762b7a41cc5c70b961734609477b9de25cf4533472b8ea25fb2372c79324f51aee40d86e484e309c4a6d45a1a40e154a279d19d153111ae5ab8e46864b0c94221c6bb1d690c96a5b86b308d61844279865d2e7a5fdc19288590f4d0c9623587030c221accb9e84f30cba5fdcbf682c906f20c94b2680f50c8e1a5424b87a70a9e20e43ef8e4d0456110c83a8c1c88d7134c35986bb0d861bb423585a111a25b9a2d0c50f060a10d430c8ca70d2a217c98682e50dc6354c5ed446b8d661bb430c973d0b4211ac42c87aa8b43215c3d5446b857e0b2427982cb0dda1aec35997f7060a1cac1bb85a106ee324419c82a508f6135c261846b03e21f7c52d8fd70ecd1cae30c875126860db4395877b13de08723bdd37524261292395c26f2a751bb63d494b68b431b04359877b064a5782279d4b70b420bb421786c10d661aec36188592e7a13cc3d345a18b4252da0a7c2eb029e318a2d0c50f057e0b2436186bb0d661b0437682cb09ae0c1421a88990e561cbc99989df0a420b94a9d83ab152207c451096970b424642548c899060a1cac21a852105ca1b1c0b3920726822264397953b07561a5461249df857e1bb4361889926661cbc3ec82c90d761acc36082cb09ae0c1479189df03e228842698a912d2e44145f04a918b4244424efc167240e47fc1d182eb09a64e32376c6c10d665cf407a86bb0d860b2416582bf09ae1bb41a981f10b4252745b3940b16fd1bb626b87a90cba059c54886ed0e0e2efc10e46ed82ce1ea432e8a912932059c3238695098613fc9f6846913be2e045bb89dd04621bb2548ce5b298a18446bd4a8f951e2a7c1fd8a9089e72cec30c87d909fe13ca3fcc6b10ff2376a4efc9df04522e245b48b611756504a105c21104151c1ea5f835286770cec3834d158146571a370c6e12c0132fe1e095b889930adc2644bdf855e4f32235c77d08d51b7e36f8bde968310bc5a042e98d160ba2407c0a5197d0a06407828080a300bc0284c318e5e3452131c34d04c530a611193c2835f17cc0d7420b8406082a342c6190d093036a71952e93d7213492f46cb93d63724a6a80b3180e30a4a108c228d931b2436588b288d311a45bf4bdb935a30c45ed86cd18194c76a979598a61325d43a34c0d9812159c6064e5b9cb65312980c0dd2ca11dee192877b074a4d0cbe040a9841a08540544a319462596297ec767039e07347f852f9ad963dda678c02919e14b9620c841514fd28065008b7ca49b00449265143ac3a47f23b3d0ad2322072c818473782821d9c39b832ea21f036c0234adba2860acc56d453d8aaa14f27c8c6872cb6505a6afc835087d0ba617493909a6b47fc9038f9103dd0d4e6af8351a41a0d4469a906e86a30d4c1a890789abf357ca6e910f06be41b2950c81b2f654a66146852287e3396c1f8529181ca314a906c355069e0d5c8654bbf977e4a5288fd477065d11ae235854e9d6b134c0354e59a5fa4e2c1754bcda42643e45e649eb93d627b2188c0131cb217d475a407b802601ea12dc25b0622447c2ff911ca3cf366c0e58d10a227004c19b5111a3522c548894c25983a30947264c438c02310a2cbc431065d06b60d6859697b730c46128bda836b06d413b4fe99be64f4a09fc13f03e13bae1f297869dbb42f473cc18f1f6d3236114942491b353fc46c931887df3c5c1f74c3d8fde1fd47834c33801e4eba612c22b2d9d2fd6b9f89669767004412c4b0183de4d2c5804b6599162dba141c3d5050504fe0b4813f03dd2d763c58744897312e45fa4a2596ba2d941fc8a24975f0fd44fb4ba596ce2ea41ff8a4292cf083c10381e887cf10cc23893d312ce4d5c23985f500ca0f9a5adc39707320f9cabf821e947b53dc51e968f14a528f620c83ff1765068e61e81a3174a0f4c2038c3c94432d6c5108a3d175d2f36b148273279e018c27e4b5b947a2d6c510410188da50c207ec0fd02012bde1fa8a3294632074afd4a0b85ee0f424cdd3012541241ea3b8a768dcb2074322468d9036570211ec2050b0501ae0358619057e1b94483868d0d86498444c84d709861cbc3ec87970f3a08f44cd85dd047e5f341028209179a5a8c4bb499b94621e743cf851f13363904182842f12ee5b54bcf821c93371cbc395825d13362bdc87c93cf25f20c1211ec23d0a0a593c574468d920e01ac37287970f3a1e7c30c8fe90d861f649308899146213fc397868d094a0b5450583c68d1b10bc176868c94174a641d3817d2419241e48386e5078a01ac3ab83730f3e3fa4566968509ae56acac249078dca0f14035879f1fd212942898305086a4d1c23596c88dcb01ac50586e508f619b403584d70c32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c14885bf0b82513491196e697072bac9b94b018b7e5b9a4cec2bd239d156640d899c8523037414843e185c63602148c2910c265d32148c70f0522532c3878d8d0d860f8407482cf052212a42ac9451060a0b7c147974d2caa199c17d8e53174205840af92072d05156638780e917065d321f0cd8d0d860b3c387829105f608d417785c116010a46361884d0952363416783e1052208d4177944687c35144176973b0f3e2bac6c38eaf0f7a0a8a148c70f1b1a03a442685b9059e12a42df8305269a0a4416e82e12e7a150c2fa86370cba4d9cba687570f3e30c4a9d979f07722a541f08bcb17b215645ea43e197362e545ce83e117792e5696b8559120a23d45ca4b9b97360f845dd4b9597622fbc5ca83f5294536366c684a89bc71fdc3f88757119e199a6c6d3132e991bbe15d86ee97575ccc6c64ba18fee1fc44bb911a9707394c1b981f10fee1fc47834b81829643e2591c61530252806631830092b31404b0b483b92b2115232dc0291bc6451a25cc4d31009106ea9c9449143506c632d959a8293106c26184110e12186c59186f91cae39f428f90f902061af426b84351fd212e430e86190c2217c42f785ed02925cb40d8954d070d06c608184350df206c49c78f35070f111410f41b1974230b20a4d0f9020639f437c814903622eac72086ab0295052608186f90d2a0e1c0a48ba110765b820a4c44502910e1e0b3838719162e0c5c089dd1402289a591cb230822486a72bc4112a912c8e30c8a858c221bb250cce570f261e3c894441b8e120c04208c1250466184430d84b9024a106c35e85130a2e286428b96850aca104250cc3a91431106e289812504665b7c20d4a71839e27c220dc4d7083514362078f9088374e8420d8a710c22109430c823b0c3a17c40908119029214346458a9494e3106c11f96da8837049425c861b0c3218449d083a92c320f441e3959b2f563a0c20d85132d0a286225ccb2327422c8c35e85170a263f5c26b8ea7046a186c30e86110bde0ea4ae881ef03523cd409284b92d0a2a1453853a1824a08ca7ebc12116453a9e591812109ae2c8c09282331fae07c2591c70916460c1a25cd4fb09722fc2591c7090c362c8c37c84d709b617c42f78ea7047e147c26190f927424fac0f8945726ce1aaa9d0c237047e0694990ce410a3d2c8e38483012a92136c26b8233286a07c4990801500b6017c78e82eb103a2bd2581c161008d0e1e581838716452d6e5ad8148a73717c42f695a2a723049401b8f1ea71b3064119538b8b02048a9bfc519010137ae38d812f1bd51436286823b085e58b48ff81669faf4dfc217850d047605a408c84ec9c6b143411d842f2c592a16b4e968505660ab47eb848f21f5143628995e9271a046411f84470a1a4e2c9bf851305ee00ec179804100260044007842f0a320f0c0b394730b7e07745428e352f3e060a9c6c5132e354e2e28982f714e6145cb254e359c6a11d4520970507194dfe28983c52bd14d5e520843ea697125c3365347892e54ca9a0c3a10e5e17e2999d7331b0d0a2633a8288a61b2594bf743b9ae260ee297ccee72ca94b9682b87e3208129860158a61285549c642697fb0d5e51e2472c2a504651d1630288e511ce238c4c485eb133e1a84324c6490e89497e21480e5281d486e040823299fb18dc24b8cfc8e171e84385866ca33b16cca7051478052092288ec5f92c1e2fea613cc27192144461a695e4a2030b74642946ca1fb0b0c9f790fd0a323fa287ec2c327de3fa416193ef2dda004478e83630c3a15149ac820d0f820dc417984d705ba1a3474a9271079d41d624e86f8a0130184a534fd588da1552596c48b1fa905ee95086f50a9e02a40bd8b2c93b301cc4ec4fd588fa3f521cec39d04e93fa67f484d30df13fa67f484432a920f146164fe99cfa110caa44f419e823f5e97c82b3276d3e7e384806a9efb4d242724ef1a1fa47125d3d6291fd12cd67e291af091a471a599c29f05361a3cb044a418d1e0a7a13dc43f073a09ea326cb330c9a2cd2509cbf72b365fec6c3440f872e28fc10f43f79426103c51a83f71481103e201840f174d3b16b239705195939be8df848f1f7d2c4641b8b11087d39a60e490549ca715c4a344a85a6ce59845424e4d8c124f94a2e4ddb8a262cba57bc48b09123df2512cdf329ca11e2507ca25141e102c57b4d7b87062a823fcc7fb0ff1345e239939b08e1280e2398471001e5c424fdca0313f5345633a8a08998b102c5814ca78c3e5e2a61ac3190bfa18148ef4b1985723dda589c3d31cc9284e58c8a1307f22c4a44fc5ed113d2c969758e94947f028c1f18e530669155e950855694670d348e34a11863228448ef860523b928462fe85ff23c1283eb458a3e94131814354929d2501106e507841a8f3b3e442a2441b8f3a2822202ca110836294c2028a32942328445924c2580d65bb260ed5711cde451a4f7c9ef14d5304e70991c697c33de4247911c82974fac1758e4129a102960a580a48b13208c40c9604814b02942c4961e973f17fc5cf4bdb8c0617fc2fe912a977f156c3364baba9de4d2415087c70b1d2e267cf8fe494fb0ae48054a7b94fa29ec5394b77843e51dc68a4b6d8dd258da4f1c22b0452278a5b4d00127512d8697289f095cb4b3c1cc81b2953f17cc13794e505425f0254cd21b20a912de25b85f89447) (q (ReplayFast.packedGroup 6 0x40028bdd3130a3202049669001086a20bc2189767064a2e5416782a30bde17dcb9c875c980330048cb91910fc246528bcd32b2ad20d8c08b516f8b6e07c24b9c02b12e5458e0e69143805e05749918454a28315b4b494907abe6048c9c5821f259e06041508bfb078e241c00881ef247649141be512f97f63cd40f449ed93da502c4f040a181420ba4520855a8e6f069c39b83ea96e31c3c5b892ed09ee44a617096f2a2373ed41a58f969cd3182c3a54b5b9cd2435a41bc83716b544261598343281142ae79180caa05f19d495a949e9faf0d4c54e4fa393fe3e460ac8a94850f185cc094277800e012414382d104ed165e3c18d1e873b208c40d85cf07390e6640d83990b2d3c1e42c83c32b212eae5d596d69db71ef4a224e73a66e3c8c73944138826153a759c5f50be631d42ee85af0f993a9e1638363264d395e940835926122462721c2ef0465363631c8277001e185c9d78edb26f131762458ed6986701bc1194981983e19b2306c60d004656fa123d42926c10636092849b1e3d045e08b9109031a22fc48d824722f22f044c0848b1f4526060c688bf1236045c884824722f22f04b058489230d091e12384d5205d091e12391891866045c8848609031a22ec4c488b7123e12fc268917d23060234933865b0b3e5d2a123c4d322f2063445f891b022e2d1c884418d831a461c08b9109048e40bca2e918900522604943824522f212747a58c8a9303045c8848247130240ba123c117221213548bc8c5d250d0636123818d205e31768b7811722120ad426d9188831b06341234c33822e442426a902f056e134c8c44247822e44243018e43250e559c123941b228e58cc8bc8fa30672007481790ab093e082c9494bef80be4a5a5a8c3252d79137e1928080890f180cab3848709bd0f661ef948f135d07462438b50822b04548a1418d822e26048844117822e458c0e883d925523e8cb9a818d21550f661ec82c7205d2316228881f9102245a1ecc1d107b23e8c9e89187006e4cac9ec91790bf600ac40f9293118a018448a92bd22f5207e0e8932b22f200ac1ec8fa32b6a46249ec85fb054a45bc23d881f08a1231643388c503a24cac8bc93d1230e00dc08b91632526017c030912f22f611fc70592b92a0d29be094816a87b30aec1ec49db98664fca1ecd141003e0a948b782c92312276c8bc86071102245c4dd8451230e185c38783d893b74cac0e8c1d11f46045c0c99162935b185cb8e45d58c6e48a21ecc47b090219a431b917a83a304941ec918703a240bc08b916326d20204897862d093e45e43c98eb287b3074481785d5231245bc15c83d9297a185cb7a917b2a3a45e4303802b1c3e207e48b8881057645021ecc5190dce074481783d90c46185c8bc918700564da4040912f08f6397a1ecc70f022e00dc12b82f90a321ea401b811722c601e49b4933b1359074609082c703a2207c01e85d52312045c72192d9148e0c1c2f7917915ea08dc8b7837b2406076c5fd8b5922823e8c15789da83a3207c08b85d5231200f418082d1148e45e418380df013e45f470c809b015645048b7837b07d62344157815114de27c453c923528c60f64423859d03a1207e08b837b022e390c5f781db03c2057c063881f148e307a5f7d16f0baa4624a469141055e4b445238fa322f2276e01289da8bab0b2408b970306f5045e08b916f26de40bc2ea82a5055a5bb48a08b8f802236022eacb8f22de0dbc85581170baa461c9b7902f0392390c5f785191d6a4c3425489f097df045c7f48b8e8bab2e3c8b781170baa3e8c9b7902f17de45e4246860118ba5bb40088d8122820ab40458d8d020e3fa26c6d179205e1754a9e8fa29b0343f4a5d4c5d8592045a5f7d793022d2e3eaea8117822e3e8c5c78bef2656122c8bc4bef971e31748c48bef1ad2461c2fe81171f46009497f8917247a57ac8b782a5057640bc440914097df2fbc8b74c5da65645e25f7cbef171e23a25f7d0ab171e045c7d19189205e0ae40e48bef22f2181c53092ff000e0234045891322fa450491282bb18ba05b4a36912f230e321e168925297df2e3c9954bbd8fce298a5ddc2bb148d2e6e23d8b2e971f0dbc8558117031e3e8a4edd2dd230e0b1c5239179091a276c4dd8675122645049128db122020b44701912e93b74a7c3f384d92305045e8c48e43006e45bc08b82a5055e0ae412b923d228240bc2f7809d17f6046cbc081a7084607945ac4423af46508a08bd1892c16461c2fe916f177645e408b92a905760b1c8a0902f0056220448b81251ab22e3a08bd189177645e4b05918722de01bc1d4833906de045c05582c702362e3c48e89171202262496684d92f0213348c181b70fce276c2118b9b0d4d2e3ebd790aa822f0dbc855803722de40bc0e48bbb22f2582c8c38e43177a095c4f885ef2aae2fbc5c782a11e6a045c9664b8f971e508a5f7c5fd2282022c5308bd588f64f225ded16f03920aec3e291409777582c8c385fd22de4cac3118a4706de4b6c15d90ab205e450401381c908361f9c268918293030acc8b745d5a79204949be86f884174a6c02d800f041607842ea4881811648844408bba92fb022c4bc898112fa493c4428bbb93123b8c05d840714352ec65d88fe509123f425d8c48b091e477a5d0cc492e89288e22892ff14452e76017802b1ffd2e6e64397c2972b) (ReplayFast.packedGroup 6 0x4bdc1688283022d205e3018ed1102e43848be885a915b13547ff90f1118e291c83c82b71159231e87884d51ffe3784152801f075222b483c932b057645e4932909b2a62235444284bf21ce134432890ec915b17f4ab388b7123e465a243c877000e54f209dc487213604ec4be8ffe82771c2487988c71ede04ec86c86e729a61234456497d92fa41e438490f3090e426c33a813b21b2181c4638f6f004a1b9c96e90f1091a314a4bec70921e6121c84d8675118e3dbc37382ab14d1121e38490f3118e3dbc373870f21e225f483c8ed12f0643848c3848692fb04ec86c88c71ede1c3c878848d004a1b9c15d91011cbe421a09dc8ad0e1243cc26a8fff0276426c5dd9079056e231c7b786e71da2121cbc190e0827704ec0e8c4d51ffd04ee38490f30e1e43c42fe8675118e3dbc373801f05622e7483c8a47219612fc873813b12fa5ba40e890e0973b1c2487988c71ede1b9c5344983965e41e2466c0332e61232e0198f1e918f14640efc1df010122b638790f090b7008caaf481f8ac25d3a40bd783213658a4168881f1ede205c87882a92ace22dc92789a30986439a40fc1df2791205e6b1960b0e062e1496292fb0ab608ca0efc85b000641e4b0590f1089604940ef90f30df2205c4c188c106a6526a40bd60b21e2112c09281df21e61be485d87932a0e30d20efc1df0006461c83c41df88f6000cb5590788007582c8788d63006e2eb48798003024a205cb978a4706020c1c2f785f121b20b449e4847b0932077c8708fff1c3e244c48a924f10c6219cabb909b2726440484392c91a9a55bc29f90e9217611147224817ac1643c401b8bad21e617f415282bb058e432c84d8fff103e205c4568879973a231240fc2c71ffe0aec84d90cb054a582c8788037175a43cc2fe849f093243648708b9d103e387a42dc49f21b1205e01b929300c24384b0590f108fe22b20efca47032e38f40ef9086800700dc5d690f32c1643c42fe86e726fe11ec46390d910f2000c84d9101210e18b469d8817173a25e46d8922505a24952001c037175a43ccb0590f10bfa1b9c9bf847b118e436443c92a91ac2000c42d90bb24ca0d8c1578117293e0f544c2924f0511216e6b08037175a43ccb0590f10bfa1b9c9bf847b118e436446588790a320ea486582af293e261492788cd05a20bf442d8af525a1358601b8bad21e6582c87885fd0dce4dfc23d88c721b219d4629ca65055e432a61ac49921c1232e33a8fff173a0ac453248c7893e4dfa456cb2f21b121e615282bb058e426c5ce867514c9217e9b78ffe862b5e2449a41df8066077c83c90d906a62c520efd0d9217648ec878862d0f26122462141978242131487392dd21e24dbc8798c3521b2432c0ef86e7062a3dbc2468196862b0484b7c41978ce64b7487882c7004a065c53282d1055e36c484d41dfa1960b1c09084c521ce4b74878936f21e6436418082d103be12340cb41df858e4c9c0908307088a0f14865936f21e6358c7b792d1169e077c8768805047e1f9c42f4197aa12244c0b9924f210e440484d82af134505ce4899225004a18b40268e5f0dce5da4134413ba10e18b4339808d027652bc46588c7110a24cc4c484d101765d2c8c886a8827702343399189210e01346b2813b126a065c43e810b00e904ee09d84d121d904ee0469189210e01343168d651ac221e409d898f24ce1f9c865413b811a5d2c2ba86732a023c244398887001a09a405d817301e2167c45692b3062a04ea0cbc04d0c5a24d4496893310fa221c0068867115e01d405d83150caa04240cb8c52a3133b445cd90789da346247688fff0cfa135486c4ed1a312008ca0d88b7123e180c76890f3232e4ddc86c5197897e439c8cac673011a196c72684b109a246462cf90ec9da33b448c4d087054a46247ff82b721e61c2426990d9091a0f5c95f9250a313461c26d90f2a30f0ad4865517d8566432a385d17d09a61c2a8bec4431bc3064c85d470b80de08cc308870121b2122c6b1917d0cd21c2c98684db119e135c28b87bf21da07c46f0517d89b63ffc8bdcfe92baa432c83c82b31c093b4626997a521b1219602788652a192f6e0f889f082974fac720970f02952afe55f84fc93bf0b1c4ef88e906de0b1c14c81db03c22d3c1194a8fab660c02541c6750fce4a7a351d44d2cde150a235cb0d054a5d9a14cc12101d21c3c37382991052208421a842f01562a0cbb382a505960af43ff84d5016a05c4047846b2a1e0ce462a88bb1312508c5ed8f311d16141c3518f2a88d710c4219842f0f4a1c1c1bc8a8f08d52f6e5ed80bd0c5a22ec45c898910ce194c2468ca918de4c544e78ed094033cc43f18f2a853345ecac48a01053145eebb39589140202f412e8833043610bc4ce84d5183d280606a9766903b183c2458d488a0f0b347954299a6ca01e601a8125010201e4283976700ee0a62283c5072626020419282cf03ce07840ed8b4f104203a42ee882f2c1655e4b734507857a0afc1de917b024a582c0408499240e13fc272850f2c2e141c9f893372dcd141ea2a972b2dcd0a6601a8125259a4d8c9ba808122f647fc1de881d14020bf4283868705323df2283d1ff103a2804183850705425f840d996170e121392500d43522fa0a8240ed18315ea56cc40e8a00a307530c183517d8bee17bca2887230eb945ee8bd812501d2))) (q (ReplayFast.packedGroup 6 0x18141b1833908463fbc83e8db11e064b6416890a70bde2fec0f28f5b091a1924461443d8e964e544dd442386de108c1b880030fc6181419c874b134a246ca7a44238572075c152836f084610f4a5e8f031e7910f6bb3836f1ed63fec08d92cd25b60794b17442383ae217c1b8836f00061f8c15c833908463cf47f5862d087a1fce09292cc887b0a94302874b133e269459e891b000a4cba211c1d710be0a94bb3837106de000c3f1860506c60ce496c809d0bde17c415083d3036607947ab862d084610f433984c51ec910f657e8b488847000c7b3874b02722cf44cf41e586de046c70c81a7084607945a74247891a00943248d3a83af0dbc61280ab054a0dc4001860506c60ce41d48a471e064b6461085ed0fe60abc33a8d331a5e42f484e8d310e36091c7af97a910d643144dd8913123222cc316862b210242fc93589a9242635d41df89750c4e1c6c302874b2a421f5c3e8878512de228448281d7087a27e2123c0030672091c840862d142e267c5568c3189b243123f9c2a506de309496c85ed1e0630841b880030c0a0d8c19c908d21121f8c38d8c311eb2091c83d862d098a424c33985eb12ea1fca618c37106de000c1b190890e360a94523908f184a0ce4012886b09b24252324c6050d3226ec4898919116625d4324486f809a21ba612c69527ba0abc15c8fec9843431c157909698073db47d08fe717da3f3a58cc5131805291679f8b191efd1dfe6b58a4506be1dfa601cacd0aca145c57042018d9e0b6a0dcc62b09061952095c5f925d62cec401404b8116181c33a81bf0372007c94f884525fe54f441e89130212493cabb86cf0de62664100812b009606225e4c39503152e7609089de971f0dc4b014b81a01a49dc1994b658b8a38720ecc60903b12d76345912884170a641054a9f8c0e4ab2540c103170101de14c8076904f0a64413450d90a214321ccc82b07310d4624c835093c7371c9c649a980c62a023bec77d1fa906ae0d589a8845b08b44f1449b89364e42061c5190185299601d80df143b078414c8bc8822b0a6408a49838c265dba1d9c3b326a125f6219906a915b198c88148798c2630c2422c60714c920d62189380897b1fbc25e46f59d9e1bd23f9c5ff16b91ad642786b48f3b16dcbe4470b8b765bf2130c3c104c118fe81e94308a1b1efcb4844118086487211dc843107a300a061c517024a0afc20882bf0a8a18fc0618a132dcd07be5c796ec81870afcaa3863f0e1615140618e0f0d0e453c1e0973d0ab621343f987c1106a0a7479a8f1d21fa53cc00880192d75030e0f782f3057e030c1e3823283df0afc3ce8878818722b415f95470d0e4e4c06196cd04760bcc28640c3857e22b475186bd12fa083410280c309ae07bc31f82bf115a1af4751897d0d0e081426b8a310a260834aa3884504664fbc1e883971b564d6454f924d19162d942b28c68908b1a1c9c99547053e505c2868011249a1f04a3583531d2a21124bec2fd2a8e1a1c17082dd21ea0e9c1e8884d1d061f0478e8019136922b615f8879882215123cec2bf0f391d9e97e87672072072485a479d8c7e135ca0b954105f918fe09286190d0e0afc2a2863f0e161e7417082f318411e7615f870b0c32151431f93f90f391c2e15f82328c7f1d5c30c884d0d0e1fbc3bd879d053e0064904863f07860bf231fd6cd05f90e1e80590fb055a5bc20efc6bd25d628720e8c5530aa218fc23a40a3aece4e4c16e94b90e920bf4051839b070d065e1e2830482e70af49c9413b915a3c22001c00320f2077c87981d121b205ccb05813b1edd05ce87881d121b212240ef90f300061c2c83c413ba30e5e92001c1d100063dbc09d8193032e42ea09dc1df21e63ffc09d82b9219504ee4c1908700063dbc0e890d903be43cc7ff8193217621e40b990f102da013409d848b2cf229cc08383070a1e0f14b1c417383a243640018f6f091625f40ef90f30c0e114443c8983210e05cc538c107050521e60e890d900063dbc24581df21e6181c15282bb058e21e484d498383a243640018f6f0916077c879860710be426c4c182a5058e21e643c8ffe9307217c84d800303a208cc0cb81df21e6074486c80031ede122c3038fff056221e24bec1d121b200c4012907900063dba43cc8792195217e15d9100902f285c04987b1260d1c2e0e890d9230e5aaa2e1c91f0b8615b4ba54487856e4f9a1a8c4f52bd90a0e2468601090d077e0ef885f03be000c164823303a243640ef80031ede0d4487889bb123a221c012813b0752575461292651fd200446c0810705050d460ef80031ede0b24385823327de144c7f44283af36426a0efc1d1027641e40ef810702423ffc141806b057e42ec84d83512ab90a0e0ef812120f2135c40b41df83be3dbc0e8813b09b63ffc14190f112fa42ec035907522f525f626d8fff0986439c04684d721da41e486583510566231e0e78cf08507136c7ff907903a24364246828306a23b5a40bd0ed1ffe432c0f882b314e107460e8849d130612fc87384d121da134c87984d51ffe33940ec41d183a2205c25f90e6902f205c7b7800320f24df4879945d116e247c15b90f10c0646520ecc08d28ba076433982b70cb6167c72648ad926a2304a0d4817915a134c8794283a1763b443018817054a0afcab390cb213622dc045924f0506216c8704283ac52) (q (ReplayFast.packedGroup 6 0x17fc03f8f6d21ae392cb6e82ad05763214842862d144637f448986e7244a57bc18042ad86de0c7c03f813300aa392c86b8f6d003e0dc400190ef0bfe0d8c85490c906720ab41c083d725810ab600185ff21ae007c22883cf219242a484c83d512260ab4927933121ca24744808437083a073c26090ea87af238c9128e9d0876421442f9098863f2c647f4407fab620c7c5dd831f06de01541b8800306c642a438d813321de17fc84c8a47054a00dc03f90df0c5643241ea95bb097e439218fc13300aa0dc41b7800306c60ce4ad890a9219243bc86b8a110e361e2c2449521258e267c002802b11c60c7c7fe923f07a642640f2d2f5058238ca099c13303ca5e4c381866d05ff144c37c41e582661c0c30b83c507825e4c03581ef03ca4e0c37c8e0f13f9079638186f7050e27f2041c47d010504ce02a837106de000c1b1833921521c6c09982ff21ae0f5c3c181e527923db21ebc1331a3d0bfe0998b2e83cb122cb6141338e1e11ec1b8836f000601541b190a90e360ce40998783078a508c7b696c3093a435a099c36f00aa04ccb058f6c826701541b7861726f24214333863721be0164312847b06e2000c1b190a90e360ce424e90d729ea5b0c48988630ac2119202ac37106de000c19c80550fc607940eb8133026f18143a59395266904ce0eb81e5026e04cc1b8836f0006181419c84c11ff22ab443589a5003a009448d8f3d089a049423d8f1f2c16393a0ebc36f05fe04cc7fa833906e2000c0eb805506c63fbc5c68bbb1fd90bfe09b84bf06de04dc0998371000601543f18695098209de0f88805200a298a123c2bb2691079609b813306e20dbc00180550fc6075c30283630bd21c6c7f786a9131a246c99a84bf213d04de099837106de000c02a87e303ae18141b1813703ca17a438d86a91fde364c84f41e586de04cc09b8371000601543f181d70c0a0ce43a589a51342246c4c486a90ce63fdc99a90ce826f04cc1b8836f000601543f181d70c0a0ce40f28137171a091c3398bbb1eb23fb400f86a9131a221432884d12129091e19c837106de000c0eb805503ca2e345dd9092826f0dc41b7800303ca1c6c022813300aa075c3028363067201fca8e8bbb026e3fdc871909321b619d4a98862b276504de38d87e30c0a19cc5c692b3026e18ac84841e580aa0dbc1b181331fde0dc400187e30d2a13440f888052c364292099c4d9026504de85390e3212e04d61ea8c4c826704cc160869506e220141b8836f000601543f181d714fd04ce262837106de000c02a87e303ae181419c957302661c6c5ef874b2126423c67389a082670dc41b7800300aa1f8c0eb860506c60ce484f90892142429450d9231131a262c2b6856f123625d4851844d265e2ab423d80250e263d6c092807b0a75015602a82c7026601541b8836f00060d8c84e871b0672291c85e97a910d630c2099c055007a0dc41b7800306c6427438d81d70c0a50a4099813524764e1486390810c5a4acc3f08c30826b0b1c02a413380aa0dbc69886710cea423416081e480ab01549e4836f1fe604cc85e802b00aa0dc40018363213a1c6c19c847b09460bfc863413380aa127c597405586de3fcc1b8800306c6427438d81d70c0a04d4846867500aa42f40998107026e19d4927957705a209dc8638247210218b44594277893a1c3c0cb8d1e82670dbc02a90bd1fe604d4846808b0cea3d7c00f837100060d8c84e871b03ae181409990c707ae493cabb82d104ee420422e90bf09262cba13bd24f0c460dbc6988363213a18e493682772b3a3634b14839d27e6430c38686fd107e005c398978d0a790f5e33a8137930a270409b41339736007c38d860502664204123887f2af5091e927957705a258a485f862b142d04ce33a801f009a18b403a88b310e901561b78ff3026a42347af801f06e2000c1b1909d0e36075c19c886b02660f741ed808b0c0a34bc699848b2a7a042c084808b0c0a19d400f871b25fe4a7c530884512261f5c0e986c9249e2284abb92f110e225bc4d780550c5d04d61b78ff31ebe007c1b8800306c6427438d81d70c0a0ce413e8135177642f4435813305764d248608673011a091c083810b13924a7ca488a60848f122ca9e413789a2431209ac36f07a604cc5dd90bc82670dbc7f98f5f003e0dc40018363213a1c6c6978d3303ae0ce44359335122624744718887063e002c0998137026a50ac084810b1145075e1b8836f000618141b18339054a075c1eb909d0e362eec85e8247218e52f430b8f5f0e1e53d424596c3122624643c189750cce1d2c312869b1165091e1b783d706e2000c1b1909d0e3634c40eb82a50672091c7af972f0bde108c0f2c1e517f5108e1b783d706720dc400181d706c6427438d82471ebe2eec85e86051fe600ac2118bd508a1108e1b783d706720dc400181d706c6427438d885f210218b45dd90bd0c0a244c48c88b312ea1a6c734424790be42043168bbb217a009424682470d3e397a1ebc1d7054a0dc41b7800306c60ce415c8a472ece217c1eb90831fea427c6d88f0325b21c6c16890d50bde17c45fd83d3036607947b08e031192239c18f8afb025214ec86843d783ae217c152976705720dc41b7800306c6108c38d8fef20fa36c478192d905a2429c2f78bfb03ca0f5c7ad442383ae217c152976706e20dbc00187e30572) (ReplayFast.packedGroup 6 0x21c05c828b2a421e2c8e240b9a2da0724816408786720dbc1b18055063e01fc0368b2f012206f42609281123225d4017837114220ea404380b92046409c81587e30ce61d1c8ac87830dce5bfa05cc05525022474443802f063e0dc40368b2f142201fc1b181c91f3245ac8b3808d015e00bc0a981c2815f02e443782b1225a217c89e4087a50224644ba891d113a244c471802f025e1c6c5ff911105165484734842b0ed208840b787d7010e1a6c45981d5015e0ac41318527283107560cc81d519ba411c071c8a10c4e53f2043c7d70442066404381d519ba411c82188a116da5602043c2210f6a06644438087015a070c0068c831f763f0407193070dd25602043c199017255ec9658087283239ecb2241c3815a01c400641bda502245c4c4891912ea2474443889d1226238c01784e5037a04bc4b5911105163da41e990452382091c8a482b12af601c40c441bda30245a481480eb85720b0a048c31f06e201b45978a1100fe01541b1836f06721664402809101d608b40f881bd08aa450c48c812f12ea256c08b81c30fc21d1c1c9c5670b59070e8b691851f421f942468a52837b08b42cc880514220ce40de9611235a45dc3f28dea837b045c8d7905723c20ae4acb89f10576455a075c091063e0dc42cc880500da2cbc508807f00aa0d8c19c84c501d606f408b812f228647847e887e70242276456a41bd965e024426280eb063e1f941b88599100a2b9a0c2d7271bd61c6c010874b1f9e3f247e6897517be19cc7c685eb0c5a217c7c340eb863e0dc40368a1100fe01541b180eb083a46b48b6912117d903ae19c8117166a46bc09793a281230c7c1b88599100a2cbc036807f00aa0d8c19c81b7037a07340e581c307ba13140488b35235e47248dd802f265e244c1638121123e5e04042974b0b3e2b52048c31f06e201b4508807f00aa0d8c19c83a9083a3f0c8d691c523723a3c8b68e93224200849d28091025e1c6cb598913030a03ac21e87890f0a489447188930fa61b445ff88ed1c060e4a20ec31f06e21664402806d00fe01541b187e1083a3e648b2916722d60084339848d233e5004504441d8fc20c7c1b88599100a01b4508805506721c6c556899f134a268448d8989250246ac8d3867324ce22cc35086e70c96531a1eec1cb039a08b4820904b20923c4c8114323a08a56948b442ad855a07340e59046855b0c8c8df406d8e1e01b212bc18f1e8508b6013814e80db01b431b86172471065e5e98a5907f628d2036c61725b601b40c1c49d165d05ee0468b62829f00840178f4881ef0a94820922d204a2e3480c406d8e1e10dc3d0879907820f14036861706e2053c0bd825727065d9c17e800f002603dc28981272b5e5b945df821f05d6060c483979e82f7053c15d824f086e1e841ee86170a2656bcb728ae91d9e05ea0a7c43707820f141ee806d0c8e0dbc1d4822d060e03a40cb83e90a6e13fc0a78ba104821074ad5414f886e065c1ee83c507d214dc18f847b06c61e0c30b807f00aa0dc41b7814f26861c4c19c8535031e14f47cd8fd11e920ab47c6453d805e113c9638913022e3e547a98fe7249e54c229ac18f24fd053e21b819707ba0f141f485370cba0c1c1b1824f01d21e843cc861706de156c377814f2f1a0064b2485348a6f0a1c990443b860a0fa4175443787ba5b9a211c23703d1108627284ff2c2d0f761ee83c528210f76a08806d06c6145c28783dd07d60fa615d830687bb0a1cb7286170cd2145c3d0830701d2065c5df82bb05d6081c759406d8e1e0844107820d0406185c323831f06c60dc41d480a5078a1e643d0806d0aaa1a242fb95af1c8a139455f85130a1e166411683dc814b52dc336406d8422083430b807f063e0d8c1b883a9078a5cf43d086f5014a156c21085f92fda18e410686f500da06be28b8ae880db083c106806d0dea080c2fc83e918ea17740d7824f060d0fa6107820d00da080c1088e450a3e2afc260858d100a1f341f48c9b049e460a210c64708b61f0c289850f09fe41c411684e5083b16641eecac1137e30ac4df8704814b084410782030c2e209431996e50bf213fc39d80a50a6e13921ebc1cd0392418a161c7e30c0a602209bc1370bd22822156c1c9004e04bc38d83d5261e0572145c60b025e1c6c5834133824a04ca13ac03703df0184952413388f63c7c6fb41198a224dfa03fd3c928460f14a5b405586e201fc02a81ef0c3a04cc5d682c9001e0f1417e83c11fd21c2408c8e0f05d609e4509970483df0b0c0f7405580fe0f14a1183c1026601541b8836f00060d8c19c90a9219243bc7b6871b0bfe09d452382a5051655cc5dd8ffd2132007c1ea83dd2b7643ac26390e4851718ac31690df2426421213ac37106de000c02a836321521c6c03f83c528463db409987830672435c72596c280ff0ab4ab982ad058e0ab401e82570bda0c7c1b7805506e204cc03f84c521ca435c725841d0156000c877836321523db486480250bfe11444898915249e48941eb8867070209d484285d31cbe380c3c48c8c84eb217c13a909905a20f5404b828a883b0c7c1b8836f00aa04ccb6e800321de1e2c4eb42ad86de01fc02a831f1eda3ff400f90c906c642a41b8800306720ab45238bbb054a42641ea83dd09a243aa1eec7e5039e287c4418420855b015418f836f1ffa0dc4001813321de)))) (q (q (ReplayFast.packedGroup 6 0x44fc1838e1925ea08dcb8091230bde20b4897400d801a0244ab984d9235102460069573017602442ff800d063e01541b1833901c645d48ec87e3098a474405b813507a607948a940e389b2003205bc6730e361d148884091801a01b4ab984d923ad00360368055016e0034156809109a246aa048c05500da0ab405d831f06c60724829902b03764192006c0b700fe01541b7800d038202ec07187e300aa07242ff836306de0ce48699025025e1c6c260904f0ce602443a2862d0c562ffc808904d0702484a006c0b701c601fc02a81c3045a46a482080bb06c6459438d8055025e01fc7db85ff0982469c339808d269e44c400681bc838701fc02a836f0383134407bc18f1ed1038e18f80550136311402a831f01360dbc2688b5a816f02ec043807f063e01541b1837106de0ce405b80f7092212fc268880503e207048308fdf230247ac8f28027025e038a0e0c7e314c506ee30287e3098e416c09a8bbb203503de18f80f709a2470207bc0bb0c0a02ec036805506c60ce426891bf26161e2c19140b780fe0dbc76e805500fe08b418f837100da284405d8363067202dc81290550fc637aa05bc05500fe08b405d808708f601b418f836306e20dbc07b91dd180647648bb812f098202da07bc055017605ec18f837100da284403f822d0fc60d8c1b7833901ee13040c2917081ef03dc8ba417b857219cc0469243289226e20a7c5990fce09da05dc055031e02ea071c04f02f502ee1b18371022e021c23d806d00fe0c7c02a836f06723f147f380bb1fa2135426888051ed23f840f88bbc81773f942fe812f274a247444391631fc213642608f5301c63f6c15c808d285501d64dd891d10fa244c912848d0c5a01347018e9d18864a4403a40b9891a397a04dc09b039a0724830409ba092072c8e040919692100c959408780da01fc18f805506c60dc45978a110122021c05c809b029e06ec0e491a922ca46b48d791ab098204bc38d91a7011a19cc9a79131001a24d44588f090c56139c05d400d825e23ac0068bff009e0e0490991a48377015403f8b2f0122021c05c809b036e0c7c1b8806d14220d8c19c81bb100a46a48eb91db22ea476482887e30e3613148e88673026a1d148a991110582027470c83d308060fe459082f3053506ee02a807f165e024404380b901360c7c1b8806d14220d8c19c84d90982415c82a904120a6409482792e50e3619cc3a28bff22220e0420192b30c5a18ac80881bb2099053e7e58fb709b207247a440b9804e00840a784d91f95026e1b8836300aa0c7c03f806d165e0244043809b017247648ee8fcf22ee1364260812f20aa02de8e9808d016e06f64d38dca83772f3432f40b986e20d8c02a831f00fe01b45978091010e026c508836f067202e48d491d722ea1f8c38d80f7098a474433981350e8a454c88882c107a62fec2f792f481ef46a482881f10572565c4f882bb22a502e61b8836300aa0c7c03f806d165e0244043809b1422136426080b9234e3edc8b291ab20820234339812f0e3602dc49a88b11e1218b431584e7226202ee32f91a48173130426c837106c6015418f807f00da2cbc04880870136284419c87e301720a9415c90531e92409454c904f190a1c6c33990110e8a0134316911111620f4c4398c87161502e626084d906e20d8c02a831f00fe2cbc0488087013602e48129171011a19cc43d80ba81730dc41b18055063e01fc5978091010e026c19c84c10fc62e3409784d901720aec07b92471f1a4544921808d016e263a05cc9f1099a29fa04dc117235e476c8f08fd1025e1364260802120ae475415c9597011a455c05d885f10fe58ac89b408781222cbc036807f063e01541b18371010e045c09780b9037606f426c809b238647d47f080d301ba26ec48992251c0a0abc8af8db110be0b447019138837b0dc402a831f00fe01b4048808706c6045c0978b2f017206ec017836f037a07c48e190630572565c4f882bb22bd06f61b88055063e01fc0368091010e0d8c08b812f165e02e40dd84c1037a063c7a941bd86e20c7c0368a1100fe06f47e28fdb057202345d88a60837b01541b18371022e04bc017831f00da284403f81bd237647b415c9597091a456c15d8a72837b00bc04680b7123a2ec497f40b7910e02da0ddc02f23f247dc7f389bb09b2130448e906923de221c04680b7801a01c405b40b9817247248fb81c909b241a205cc1b7022e04bc0178a11013602e426080e3166a412c7e291bb274a0234489891d001a247c026804f1e1244d48d984e70cbd038e01781c90376070482e90671ea634344dd848d1226247448b924f244a21f44c489c3203e217c809804d24a63a741c5912500e902e61eb91c2813700f426c8805238647d47f0848d058e0484202809b1c320faa043c091063e0dc40368b2f1422015419c92811226247448c88e3113a25d404380ab09b2131405c871b12d62ffc888828b2a4239a474291bf236a47043b48789044219cc5c880e3116502e618f8371100a01b403f836322fe46048b48f9d091a1f8c56a408780aa4a0448e889d00fe0d8c043896b04ae0154940891d113a0ce4017815d001625ac443806d00fe0d8ca1580b701720ae47cc8073159902e603f831f06c646147d0848d1599021e02a9281123225d448e889d1226238c18f837100da2cbc50883630672) (q (ReplayFast.packedGroup 6 0x1ec0d08da11d163bcc0b88d54834302d4047802b054a02f431684890dca5aac6bb41718392196a03dc02b017a10bca11807b1cce0594795407b885e508c01580bd00f63a2c72381658c5a1b9203dc42f284610c473280bd067601ec0b882cd1b423bcc73093e90cb60e0c3e781b7080e28aa03dc0351ae638c4a0484c90cb611ec08381b700f605920b8c0bd0c5a00ac0b88d8f011a19cc2448451253e29844898407123e22cc517974b0e2636542b6936682e300d4884847b08fe05c4264865b020e06dcafb94a682e336fc763408f850a0a640d04075854a061405a80bd00ea05c4110808f034200c40de4221904220a43ff8431058e0aec66d8ccd1a0a342c55d8cc6837b0a6466d8cff199a341468582cf06ba18b438d827d29be381a03ac2a5030a02d4218843500ea559415d81bd04423cac6d38f3719523a44246956c844302d40158221045a091c6f896aa848f0d74798867d195d08b605a8c55281222ec6f88989045a3bcc2468c92845b55f4500867d262908866d08d8f1afa36b4632848d0ce621b20dec0b500ea0aec1528185085e06f4a118431030a10cc3838221059a36847988e8b0fc64fa2110c43308621c1c0c287a50156208441487ff04420dfc1168a9d1c8e1e3474b4221816a00d411093e71af908b62188209042210bc0f4837f1441088621984310e0e06143d280b5086a559418c842f04421f8c6d68e6b1dfe2d5c32d81b72d4d088605a843508625594015822128124a7c3398d8e844302d423d847f086210d40929293251a01841518d890ce24fa20dec2a51e56369c79b8e91091255b203ac0ab030a02d418c82cf00ea06f410d87a52a6e399a10dc42f284506f601b82a5037a38341668f311d16490c3f189851a2a493c6aa9531251238ea0dec02b054a10d421781bb1bde38543f18125060a1b9c353898d1236114423d847f1e3e37e20ddc1250cea02f4316802b086210cc21a842f060a1b9c352902f108a2614389847b08fe493c03d8f1f037901d605582cf016a00ac0c28319104220a43ff82a500ea06ec10d8c6f262a19d45ee929e843700ac1528431085e07947068f311d161f8c20d81b71699079601580bd04ba20cc10d842f01721b9c21d41bb8632208441487ff054a10c42178f2b19523a44708848d01162d340db8a6080eb0c6415280bd020e06ec0f28f2b00ea3cda0f2c02b0506383479895ad1d1506f619b8e752a6238aa0ddc02b18de32a498a8607289506160dd81e5016a0614bb382bb05920a9401580bd04ba20cc10d8821086620bc217870f2a3610ec08381bd0f4e2c5c28996e30c6e28349c38e471cce37b45b58e1a837b20cc10d80bd04ba10bc387914f087506ee11081bd03ca35dc05a8217105e08b40dd80e918ca091c24b851d0aaa0872123c433085e122c9c3422d8a32307c3318080844306f40f295371aed07960ea80b5030a00ac0de8433085e544c1e783390f061e7c6848dad18ca122c96387190e36570a0eac433085e07920c2c1bd030a10cc217808f19b605c466681d503cb00841e341d5aece0aec66383d5017a10c42198d7b19a906f60de8185016a546cbb38c5903830a94bd241bd886610bc0e088f3037a02d4a8d8c8118f20d3c23541c1837a02d4a8d8c81195e0d7423541bd830a06f40e081c384860acc9af8e9083835e9405a41bd816a0adcbd241bb886a10bc839418581560a6496e81a0829f2f042288601221903de1a0952081db281c4cd40e3804205b205dc021265502de7ef848f23e502be95094748137026c8648ffd039e43aa048d423088a2d62043c2bb1b8d01d6026848f0f164ce49aa85d280db185c2ea40558a3615c2010c055001a02ec01080750fc60ce4043847b00da0c7c1b88319274a24644ba939706c601fc048891713120b0c15c80af0f1640ac26c917e815f1f8c9cb93a51232256c0e6839280eb0ce402a807f00da021c23d80bb001a0c7c1b88319004202441b1916b016e1c5c38c80750fc21e2c9cb40759f3245ac710847b274a2474443889d1226247c927802f22d21364260902322ce03b40468f09015e5d2c085857b00ea254489688dd10be4f1cabb913c816f0d8c19c805500fe01b4043847b0176003418f8371063202448b593a5123225d4ab54091a74a24644ba891d113a244c471828b031e372c7e0402186e20d8c02a831f001a02ec043847b004245b40368319274a24644ba8dcb23890086043847b00da0c7c1b8800d063201549d2891912ea247444e891311c602ec03f836306720a2c0c78fa0801b02ec036807f063e01541b183710672003404880b7142246b47e791770fca073401040b7863e0dc40068599100a02ec02a836f01c61f9405b4021804237aa071d57300aa024418f807f1f8600841b1916d025e01b48e280bb001a166419c809b02ba226c4d28dca81230c7c1b8800d0b32201405d805500fe0dbc3f080912ae607c407b8a62816f0734531957303e1024605d800d0fc2181402a807f063e0d8c1b8836f067202441ee822d1bd645940a7902481230154006833906c60c7c03f806d017639e40e687e10c0a13140c28f9b004223f48b98091131a262c44d895d12ea05742d58aad025215b4389853a81230d8c262833900aa0c7c03f806d0176003430280871cf207343f0818522e219cc28885130b320dbc92182a5055e) (ReplayFast.packedGroup 6 0x4b2c4f8887f123e5d2c2ce8b30834304847f9812d21920adc6ed906e825b00340d090c703763d7cad8906f0c06075426d8ff3005207dc23d8209217a0bfc38484512d563b5c856891305520d4c19e9225211a18642c4909d0a8a1cbc3fa8e23025a07a2104c1bb26fa3d7a0fbc1f709b63fcc0dd8f5f2b6241bc0d090c7020e030c454908c83ef06ec0408f5e83d31894840863b016a42fc1d78e0a83cb3c7c85f41bb8376136c7f941bb837641bc03781d5017a08ca0ddc4d30342431c85e848d048601bc0ea87092d5606ec1549251211a4204061925c83ab068486382a5059241bc0e18f5f2ace22fc48d84d3137642f20e1c12509bd0686b0584d31ebe06840dec193215906ee83781bd037642020ded06f054a041c26d8ff305524234384925c83773d7c4dd891d1182559cbd4891510ce244c48f9225091a1a5405c8e032f5a494442182d103761fa40de8ff3099e0b148609527211906f615488d88377207c48941a19ebe0bfc85e870303c642fc2408acc830b2c64180417182e2061488c82b72391061615982b9225505c6807939d20d10576597837681d3109c2168b4a817b00849f7407bad7a144c5a8407580424c9a01fc00d05d24d5a01cc237078d00360de800d104220bc3d58185185a10d421797cc801b01d42258039001a4caa01cc18500ea00e469e803f1ae6542c03a807b09a6369a03dc07b197601d40c28ca718ca549468895c5037a368430f80bd105208442fe84d1097e115c6c78595002602343398f29269e1c946ca408f811a19cc9a7407b80ea0614b7d403f807e00e469e8075030a329c30f81bd086210d4a85845716aa328caa18c5f18e231643018349049622fc442807b011e31bcab28170811f01d40c28ca718be022c4dc8c8080f707940e1403f80ea00e430f8185086210d422b8b55002200fc15281e50536070c6828cc7054e4d7a01fc0391a7a01d426880750c3e06145aa803f2ace22fc4428023194e01ec65a8d4f0342350c3288d3080f701d430f818516aa00fcab388bf110a180c0118431086a01ec71b8ccd039654e432d8de92aca38c203dd567116e24fc03a807b097e01d430f818516aa33e422b80131052084467685951e523a34679407b825e0d24ab388bf1136180c01180bd009a509c0d08eed0396057201fc02300ea061465381bd086210d46aa8e3b19fe0d240978245116e22fc44281bb1e32072ca9c92ef1c1a55947794039807201ec074803f1e6e023c68581d500ea07642688f2483ab01d425f8efe81d301ec0fb8039037a03a410d8ca3004600fc795850703d2075412441e9837a10c421a82a5056e0aac67f951f1c1907560fb88bb131206f403a86a90fc2134478c40e9885e508c03d803900ea10c421a808f01d231640f48c5f11fe22fc45d88851312075401480752ab231bc26e82a92a72072c64e41e9805217146388ddf117626240c28075086210d4b8b81d589a232a464e81d92aea324cab28c6e81d301ec05e862d037a10cc217963d091e1e2c5c383390795023e26a807480f701d426a8cbb1b5a06f46d085ff017a18b401c8075007e369c0dd8d9b0fc212fc6c786730a5e3654ab18d730e3601ec959403f830a5c5c03a403981d2075404781d501d201d40218039007e00740f441f7837a180c6e141e980ea02f43848d051952356c79b804d11fe22dc25f8ef9011a218409781311c7e558c78741d583aa03a20f2c075007e00442188435054a0adc155829b198d075634a85190dce01d40218039007e004441484311042084421a85150a06134425f87fd0b2a07540f286710ce619d41518dfe83cb208441486950ffa082410881eb112e316467c86cb14d1075603a803f0412010c10881eb1976479c6e48d9a81d3075428b80e883ab06f40c2963d185906f60de9555030a085c41785170aa62ba20dec1bb2aaa146403a8615030a115c25f801319d6116c29d41bb89a201d20d0c4bf00e9061641780750922085c2aa8435085e087428e851b060902d6300947e811f1c246d3407580ea023c0c280b503425d9c7cf82cb054a35dc7308cd50062506c45f891b03ed06861d481852c4a54da047c07505925d9a03ac0752ecd01ee15c82b71af901d60c280b5017a0a9403a807b011e3a2c7958ca30c0e009402681a1058e0aec58b8cff1c1a38ec0459597110206dc0e488691aaa04a4020837502d5068605a82a52f4a3682047c07b00ea0a9405a8431086a10bc0dd808f01560b3cab281bd183e06840ea83051cca041c1418c651902324c19d84c8837b02d403a807b037606f4aee41d58c0205c424689bb2d5624746be8d111b1e221c04689b882e331946408c5f02e2324a0dec0b52b9602f4316878324f506ee58b81d505760b1c0de82bb054a06ec63c8a7103c906ee05e8c3f18de32040dd8c70834302f46548c3f1ccd01ee03a8185016a01ec9898b172ab606820ddc3d50441068615d82c70342383467f8e8b1e56355471d802b2dd506861048211058e07a401b82bb054a18040de802b034208b40dd8e90845b0a94218842f045a348471f81c908361f3c5a6422d87aa088473396eb1a51088605e8431086635ea0dec0bd086210cc66d8ccd198e33541c183d51541068605e84331bde37a468e8ded070607244fa407b885e508c05a8185054a01d4ad3808f086a10c405582cf2aca))) (q (ReplayFast.packedGroup 6 0x47a18fc00d0e51014e0068052863300345a7430d801a2d0a179c00d0c750b4e00686fa859b003459d42c5801a29da160c00d136902660068098853300344bb428b801a2592142c00d119d051e00681468507003432c4277801a1742138c00d0ab5098e006854284b300342904257801a13b2123c00d087d087e006821e848b12d487c422d801a076ca1781e100a508860068b7a84372fec7be421784525032108c035244d0826320827081f30034ac781052c59028628f85dd0b7a059a01fc03f041203e401f82e1014103e6006803f041205041b28399042e2d743d082110436080c1028445060a03e40b3421b801a00fc104814106ca0e6410b8b5d0d161e8410896d509f6281c10d8b7706ca563c67b4209801a1e841b2855b2f0e1f04104421b872e0e54b1d8830841300341b2814107322d94bc38ae5162100fe006836502820e6410d8209072e00fc1108211045a15c417d852307ca0f8c21f821f09f65bca116c00d0dfa3bac41f422186ca05041cc821b041200fc505870d088e15c494c830484130d941048447079100fe0068397081e2e8c9c982df007e1c3417d421b888a0f4210bc00d0dfa25b2050c00d06ca0bf405083c3088a38d488f93c506010846006828d05c25e1a104d20f16ca1bf42b841f782b2042a06bc00d046e035c97941e98ea61d6c2fc41e5825e0cfc8a141d78c321cbcb4085f90fde1fd42e7413786be1f8c09b41c18572490a0dec021273609620d0c2bf0a8906261be802106f504b601093d88227044c242847d1f6d044e8d2848b1f71042e085906f00ea42f409690c909aa12fc2688ff321820764862410b825a432403a90bd00fe42b408581931ebd042e0858075093e42f2085c075165e42f203fc1d7265501d603a8f5f034201fc9b480751ebe01fc02f812d219241bc08582b705563fcc089908c821741bc0de90c7021642fc23f96aa830f181cadb89a2821701d47af807f034204b486486432c5212641a897310cbe5e0c16890c10066139c8468c251c7101fe03a8f5f2c1601d47af810b006e0684863807f08f611fc0f2407fa102431c31680751ebe042c0c38ff3058e4aa460c807f1b82310a0c3d081034201d47af810b006e5cc485f80590c5a04b486486070056061c70f8673011a244c459886110c6247c389812908ca3534ba5853f1882430a0c3c12d2192181c0158451122e262448e88871226489443190810c5a34bc699805908ca118c0c482b1030d0626b7b8b38830f493c015862d0c0e19d495395772f9655ec50b818914361ba437582d304461dac0ba88168217420409690c920de061c08590bf037a431c0bbc63100b200c43038bc124de02d4b558ed712261a641558863244a22cc4bd84651672382ca1b83af061a05dc4778390837b01d4b058f5e821701d47af8499030e41bc09690c903420a5c085418780ea2f547af410b91963fca03ac48b025a432430380751fe64bfc48b8989123a221c489891f10c607a40128d2f1a66061c8608673011a3c249658a9f2afa12c453080e70d9a042c41e859f03361ecc0e988a1114a24dc4a6887112de264442e93bf0a9254343794187825a432430380751fe64bfc48b8989123a221c4898863249e07a40e0906f004a129c0c3908110be4234abb92a72af6286c16880e50d9e237c41e962905b642fc9788f152a95061e0fb804d025a432430380751fe64bfc48b8989122607a4b3c810b021206f4863924f025a43240e0906f004a181c6978d3301c60aec84681870cea55dc9538093143622ac367883d27a907de09690c90c0e4bfc48a8867122648940e081f720dd01d60e0807520dd07de31693111d3a4d1485683810f0600841e64075858e01bc03a823283d30704837812d2192181c15281e910be309496e8c6d00ea4c9c8638003215a0ce43c681f7122a219c32b86550d3e179c32441f7825a542486441e9a10207a410481f7218d082601280b883ef0a940e0906f00de038c11941e9838241bc09690c90c0e1b9c97f8913244a06f402682a50342038c8638c870601070609690c90c0e0704863848d052e07a4155908d1376244c48a8863244a219ca2f90bf2f064204937886f1c06039498c8229280e043a0f4c1c10cfa431a0e0c12d219207040f4908d05565e920e0c1c1186507a6387848b0382068409690c906020c1c16f82e1088a111c14b8ff303d20ce476b41e9801a090c41b81e9191631720f4c00d0c261e7c4d5897705f644720eac00d286506ee26c82ce834304b4864810703420a940dd90bd0c0e075483781251ebe07dc0f490be83ef04947af81a105de075483781bb217a0a940839629103a42020f4c481246d07560dd90bd0a3204940ea8f5e837706ec863849d0a3206ec86381f7165e07a20fbc6150c6e124c33441e9834204b483781bb218e04947af90c90c120a9428c8107217e07a45919081090a35220f4c1bb093a431a0ddcddb03420a94083906f024a3d7cab38023117e12fc44290c1259604847f941a18a32068485e81251ebe06ec0eac1d502423fcc09690c90c0e041c0f4953d27ba217c840804d2cf107a6083812d2192001cb3c41d588f6123424090c7135a42fa0ddc1251ebe068485e848b025a43240908ff320de068414b90bc834306840908ff3024a3d7c00f8107025a432428b84bf09a2430486281f1011a) (q (ReplayFast.packedGroup 6 0xd7426d804f19de3a946a2854309ae3bba2a4c06126a5150e2e485c72fa6244c48c8863127e256cbb085a51dd206dc2a18ec90a3a5e4464a4543805605242938ef50e025c7229ec4d30986136c02785c90b8e155c2a1853c8a4f172c2e385268a87013c26d835d0986134c2a485ff0aae14dc2a1455b8b92171cbab45578b92171c67184d7250233ec48c895b0b4a073466e45498a92338c6778d010c221c0426b928119f604ee4898919123e256cbb8813b19921f3c2a245498b92171c2a4853d9d4a135c9408eef0a7a24622a4c5430c1614da2a1c5c90b8e135cbac977d1d6114f60e5977a8a7717242e38c952efe327a29bd7591256561a1aec2c906b914d695b8db28a4f12243a6968c86bb136c1ae804e8a4323044af435d857e0a9426b84c309a6110c293835d19c6337466b834f16190d76014835d1bea3a94738852113290d76be98913161a247c1ae97591cf5149e65e8d851ade35fc6ce860b0116073c4b9413b8b92171c2d1406d88fe36ca027c527196201b40278f3909b6134c2618d0d1d863c04bac892d123e2484489851d13763b9479986370e0204ecb718dae8277013c79c85271962134c76184c31e02136c686848b0275149e03693c88a434a2cbb8406d80da36bc23d804f1e72136c26984c31a1a3b0c780813b8c1e5dd2036c4ff009e3ce49b78d0d0592130c384850f0b9a171c59585c9182a187426b85131d8a279c0d480b314ad013e2e685c7009e04ec78084f500da13ee2878c0880db013c09d8f0109ea01b434a85cd0b92171c5f38be90a1a13045f58f270fce3a6209dc06d027636bc27d8ec30c0e5dd4bad8d0d125e245c9d2812113be000a27dc04f027636bc2488b2e80db013c09d8daf08f601b4799847b027636bc2908cb1091a13ea290c47b009e04ec9c88dae809f04ec6d78ee5009e11ec2908f3308fe13ea290cee5009e11ec09d8daf2c1632c424084fb965e3b0a027c13b1b5e013c658852110c6244c293951d09f514be015831a8a4f04ec6d7804f1962148443189790a6a37943188f330bfa14bc00b8527125221cc46b89210b9609a4493865305a20e043738185058e0aec74c8d0d1c2e54c433a8ee3022e22d41e98713066d14be09d8daf009e32c42908863122614ba29ac13b1b5e013c658852110c6244c02f852fa99e13ee76184fb1c3e3432293c13b1b5e013c658852110c6244c0008049299e0c6c7614521806e17342e584611b660124799850789464a4a27dc04f196204ec6d785cd0b9604744ef800309f6244c43184611b6601244b08f3289f700bc18d404f8b9a172c0278461124624bc27d85071a1913ee2e685cb009e11844318913124624bc00f8f091e020c6c25f8ec28637181c228413b8636343427d8ec3052e04ec27d848b1d850c6e18d88b7123e141ebad85068a3b17342e5804f0902118218dc13b0046182418d824889f713ec26a8d0c862b173418a8f08827732c409d960b1e6513ee26884bf1e4e0764780413b89f6343401482b70b9a147479384c102763c0228ec4fb1a1a3a642e485c70fce073c2d4978912bd119e31585cd0b9601641248c4f08cd13ee27d84d51d8513ee27d8507898a3c0227dc033023a17342e485cb0ce612ac496891f1242244c5e0847b2e624a5c772804900be119c3188de486370ad474c428187060cf418d420183e2481c9b3855681271b3c07286970d3a171c6a393bb2756007c4b192f111ea4c641008d9f2a720134a7e887f01260a02276c7f90eae1a34b2044e79f4e5aac7ba41d583aa1d82200c4011569137e26f84891659137e26f848509063f3226fcfc72399133e20a810a899b1dccb5e44c989aa1292263c4a7101511debca8a5e88d70ffca56443f93fe2b84560979d15cd0756729884f03a90fd6387879f0cd908f6235823d0a1e0fd43cf85150cd90fd611e850f087e0fd42dd88510bba145410298130c690fd62df97c50b7611ac11e84d50a1e329c21e941f0a2a11dca9f8b2f07561d9c1fa44778eae19b213dc0111db508f611e850f165d08f626a827b087a1b0c2dd885110061ef457c963508d61d4ca0f843f059e143c28084570022004c76d8f2905ba124c501823d0bb90fd64f989f713f20fd4b4b427b88ee09ec21e86c30b762144a2687aa84f711ac21e941f08ee143c21f845700265854008800f165e2d543a786c30b765f1442887970bba140425f8203040a591c7948e8714060f1c4be83a71db65b1413d447788d610fc428847709730a643b14493a89a191409544778b7610f4361966e88d716ec25c43dfa5a60f7c0cc8a5c887f1af42dd861f100910f6be285172f8d077e5718ac10bb22b32006c00d03bd04ae006812a812300340484437801a2dc221ac00d2c5910ce006932888630034855442f801a1a8a216c00d261910760068de288270034209440f801a39ca1f0c00d07c11016006840e8807003441b427b801a09ea1f1c00d147d0f760068b1087af00345b443d5801a2a421e5c00d1abd0f260068c3c836b00340da41dd801a07721d7c00d2f0d0e5e00686b482ab00340aa4393801a260a19ac00d06690e4600690008717003423b437d801a16221bdc00d2bad0dc60068e4486df0034b184363801a1a221a9c00d1159048e0068122819700340654351801a3a8219fc00d1c5d0cee0068daa86470034624411f801a) (ReplayFast.packedGroup 6 0x1fe02785cd0b92171c03f8e9f09a6329c76f84bf09a2143c27f849d093e3b2460a88391db2323cbac880b286224d47328bb717322304716857b0616362c1ba8b7888cf17242e381cf0fce16a203fc07f08ce141c49488c10a1a14f475e45078b9a172c0ce84611912012401a85068a1b01fc027931328ba3612233c07f1d6e36cc491892f2eb23a94286846709863af2233ceb70bfa14d46c28029056e119caf38dc48a1b01fc75b8db3124624bcbac8ea5125223040278c8909863af42bd8411a626361203fc151009e134c65384bf093a127c18b89291246230449797591dea325477d857b0326364403f8e54862f36cc0ce8ca480af013c02b8cb7062e338c2698ca71a0e12fc23d8491093a33bc6748d010a1a5d6a18bc54919d214c42088cf500ae32dc02785c90b96171c2f284970932340462d89bb1226246449f894b062e15ac667878306da1d8458081668823015c65b804f08220dd465e83390a9233a42988ed68823013c02b8cb70b92172c2e3943f02ce00740208035036e32f462d860f0916114c4898919123e252c4ad84110ad633ec3c185a70ac31f3c3b045498a92218c4898925128a11f402b8cb7009e17242e58bc1197a01041ba943f19ea14a429585e3000a114a2a4c057196e174428e8cc32bce316a29ad313009d14c6244848b1a02316c29a849b006232f2208c057196e013c396857f19de5d6c26b8d0682731c9409c8530827712245c940578822338c09d8d010912015c674818f18b612642f2413b8a92128c09d45498822338c017813b0a6a33a423e85e48a6b2bb4677858d18fa341a208c04f077a04ee0c78c5a80fb11fc02bc53500ad013e03e841102761524683804f09a212fc67d975119dd152626a807c833b17342e5819c8a4f5d6c752407d8a92149c03e80250c0a04ec26285611e4216347774561809e182c22a891912b604ec2e485c70bfe168c3f28e928a4f1524208813b0a4e013a03ec549082204ec027807d0a4f338c75e8eb12ea21314752435d80ba016c50e407d80fa0d742a4813b0a4e3c842e28d5113be367401885608b8b04ec2a48f21005e15862c6862e8a4f01f409d804f0ac200bc2ff8cab0066149c79684a30b8a1762293c04f005e149a2b0c07d06ba04ec02785611aba32ac4ef8da90062149cb058f2c8ac3013c305975f0bfe15844ab895b0062247c48c975b089a11f430e862718c2277c63346278c4e36445768d8a8c4f277c24d8d3e8c3b355c4ef8da280fb013c305835d0a92104409d8d0719f6316cbaf860512ae256c0188863123e246465e975b089a33bc23d807d19861744674856115da34021aec61d024210441ae461d8a92104430e8627004a013c302858d0bfe18be2628eee8bff182c2ff4627882204ec0908d068c3b04846714605809e182c208813b1a0e33ec2ffc83b2ebd17ee012802f18c117660c68ede8b1b5d6c495932e8a93104409d804f09b213046838ce319de1814339975b123e244c4c28b4708aa113465e802518b6337492182a5297a340413a847f19d11436bbb892c88231044027858d0c0a14dc2ab850d0bb213046a285e50c0a14dc2a445e58b9a171c5f8850117c51526245847d192a152476445d98056181422a891912b65d7c4a5891d1182244c4318d510bb229b474245d98b96171c6ce85611e3635a42908e5d193e1e3c245856a8a1b013c2c68557082200ac3028455123a23044cb891912b65d7c48988630a1a13046ce85611e3614840c78c9e8a43126c092807d1da617446eb450d8056181422a8537122e262448c89750a1a03ac73d450d86be39ea208c58d0aae013c208850d097e13442ec8151165e14822ecc04f0b1a104428684d1097e3bbcbaf895d134a256c4c587e10aae351454b8b2f1dea364415b97dd173d14866c88eef1a8a5d7c29089968a1b1044752858d0276013c2e685d91d621f84baf895b131655d46fa85e512b2143425a8c0e8bcb5e3c25a97848bb31764208c04f0b1a1734784893112b65d7c2ab84111d6217342e485e50b5e17ae2808c068bcb17242e38c230b6a30bc3f18e70882313442e68f091262256cbaf89452ec23c142088b2f1b3910462e68f09126a23044438029056e265c9578c4b1aa20ce40db84108bb3130475245d3857239c22e8c5cd0b9653322e7c08d0b9a1724ba9855a8b1b04ec2e78ebd009e174476f858d1e5a12fc30a85d31df516362e585c7090616322e8c13b0b9e3af425f8efb0ba24c0c65545d3811a04ec2e78ebd0aae17342e485d28ba3023409d85cf1d7a155c2e685c90ba2123c79686150ba712b4498895b2f1635742ad84d11e411746046813b009e17342e485cb0b8e17442fd86151e5a1e2c2b589471296247c4bf84b30bca19522e8c13b2f16063c6ae45cf8aae04ec027860b0056149c29b8f2d1df617142dec5bd1dbd171609d804f08fa5a3448988630a3a4f2465545bd8b9a2bb427a8cab09162f8a2cfc1b7189516366d9878b19b1162624884971d6d0e461c893648af70adcab3413b8276155e2e685c70a1e13fc604453d924624bc26197591d490d760928c5a827714f4269835d09b6013c0a484d70aae182c29b8cfb0ac23404380813b29ea2d1c62d94bd197915862e585c70f1612242b589491021155e2e485c719c63ac4bac893112b616942a1c1cf1ce114f629e84d30986))))) (q (q (q (ReplayFast.packedGroup 6 0x26c02b848908fa122c6ab8d3f15da318202bc0570aae06cc2e685c90b11015e03f809b03fa011402b81eb1aae130c6ae93351226218c1798d3f0a3a582c63042f3809e01fc04d81eb1aae184c2ab81fd09ea5e6431b8533096d07ae02285570912179204dc557036608fc03f804500ae20542e685010a2a026c0f585e514aa2f3c1fb8c0a813706cc28a85010aae026c11f81fd008a015c40a85cd0b9225645f38bd1182e0bcc1fbc1c90912567a179c04500ae4cd448c895b0b92171c2d287c51c11026e179809b098607f204dc057008a00ac2e485c71e423cb404d979702750bce0fe80450b92171c2618f21013616944ad8919122211f42de41fd80ae07f41fb9759123e244c49689211262256c03f804500560bcc2278b4708f611f424584071a2634fc24d8c60880f173c27d85210a750fde0fe807f008a015c2e485c71dde35140e585a512b6246448897af168e11f42458ef51b223b2424d853a85e7011402b85370c0201fc78d855b1aad07f60d985af036617342e485ea8367171c57041978c321fd435782f30bf1026e03f80571aba072c790407f80fe0114225843709ca013c0cb83f7080e1cb49ad85310976171c04d81b303f910de0278045089601fc0cb83f7080e1cb49ad85310976119c76085c70c32135c930937b0db6202c19c8775096a162c42c8436896b013c203846724c20dcc19c83f700fe135c40585310e5a186436d80450896065c9ad84bb1d82171c342859508da206427e8207096912ee39685b70352139430c9207097514c60cb978488cf013c203872d26b60fdc03f804508961efcb2385b5041a139430c87f50d5e4a842fc83d52e91101e03f819707ee119c203858f0b22208cbbc44b5a5ce10de51c8436880f0fdc03f93fd032e171c2db81fd94be0fdc2da8599032e0544027873d102607f40fc880d0b8e101c0e988a7136e1fac5794407832e171c55b819707ee171c2da840715e5119e2e585c718350fde0cb978e839b250c09c41978b9a172428081970b5e301a0cbc5010b9a1724603807f008a112c2728501009e1734405947302ce0ce41b9837511a210dc1fb81cd0d86065a21bc04500ae39ec6bf975928ca24d20e6c3f70d862ee203fc1cd0a02130c0e6804f086e0dd4233947300fd119e2e685c912b20e341678b2880ff130c0e68437009e0dcc468807f0b9a2be40d98467252a2f3c5a68b9707623922233c5cd0b96301221bc167009e13040e6962129c10c56b1094e102cd0736bc2804f039a12d4a8b41cd89ea13040e685c90b8e153c2a88823041a164c61141cd8b92172c2e38839096a30da0cec4ff2f0901fe02784c11cca492c2e485cb0b8e01fca77819d0a0213d46b68c36833b17342e485cb24ee304203fc04f0982545c25a807f23fe013c04dc36d02cd01fe027836d02ce013c1b6949524961cbc9ad8181043e08e4bc2404580ae01fc0ce809b009e12fc26981cd077a013c23d8ca7008a35146ae8315165e344a022c04f08f6134429d8467086e13ec022941489f736742e78d9088cf3c842e78efa886f17242e383150af63bbc45f81cb12ba16920e6c47b1dea3cb418a8b2f1b45026e0ce84bf009e01fc23d819d194e015c0e684d1086e357477d8e930136009c2a482b3165e36a221bc4d3033907360ce807f00ae013c30f847b194e13440e68b2f09f507363879813009e35147778e7b1b9a009c0e684670572255c4af8863110e1744a9c8ec91c0218dc21b866489f70c5468985cf1b39067603f847b00ae013c0ce8eb109f63adc309870f302637142988ea52eb224d449688871242174474f86372dc619946c284370052150a298ceb10e1e013c309847b3026371473884c31d7a119c4ab895f10c623042e88e9f0c6e5174b718d8489f706747588057009e13ec75e85fd1ce2073c3f382b908ce257c4ad88c11316286c6fa945d1b0a0aecafa8bda89f706747588057009e186427d8c89003e130c7529759126a24c4384888712b614c40d085439bea287c73845318b92171c3e785430b5113ee5ea807e833b13ec027805709823a9418a8d85033a4c4c69c419d8b9a3c2449a8887011a174c4dc8e7080ff14c427f859f00ae01fc0ce85310afe17342e485c722de30522cfc50f0a6115fe69c850f0b9a171c27f859f14ad14c62e685cb0b8e14c45fc850117c907ae2d981a9047207aa298c07f033a34e402b857f0b463ac40e585308b4717342e485a30a0216bc5f345a38afe171c0ce807f1a72015c528859f839239c22bfd76b033a013c2e685c90b8e15fc2cf8bfd17d21f2c0d484f508da1a14272459f80fe17342e4859e8aff01fc2e685c90afe167e11c81eb035216262808be68aff067474f807f267a015c02785cd0b92171c5fe8be90f9606a425d86190c26188475e8eb71b0a5d94a2e44bb8efa12ea0cec07f09a207c40ce4549aeb214f69398c4a833b015c268819d0a62072c0e48e848a6317342e385310a1e13fc52b419d8a7a12fc6a29759125a24840ce8d3f0922179229ec04f0a7a0ef4630453d89a212fc02783bd0a7514c62e685c714961404528450d854a167a03fc07f0bc913ee26b8ebc8823184c2ea407f809e015c03f830b09f6104415295f51b0a0acc7384411809e0c2c24c8c890b12559c20844fb809e0c2c45b891f2eb23a9427a85cd0b8e13ea185c491194d) (q (ReplayFast.packedGroup 6 0x854b8084d5167e587428885031492011403fc1d108e501f63aa874f0daa013c3cb805f0eae0cfc28885190daa2154384826300ae1eb458f93252bbe2d540228643230608fc80b89cf00db2b3403989d2808b1efc13195df008a137cb1f823f129d017e3aa82f9009e508c2888b5500be01a626f8acc80bf145428c87570eaa21543a7804f0f2e1b5417c83c70f5a0bc4a94851101ba090428183e6809f4cdc02740579c7a2334bd3404f8eaa1d3c42a86d5048e1c2426c944c808b0bf437083c6800f2dd4a888ab8800b184c14c85f88003017c00280690002064463d400180d2001c02f8001009e329424b83f4800f017c0028007005e011409d891d031e06444608c7b00da319c26d8cab00ae320a036c0451a06013a02fc04500da0006003800100d2323c02f84892c163b6202fc001000a001c022805f1b162f0448e88c109b639dc02b8ede80bf00040348c8f000a013caad81911ca1001e0008045000e017c0228069191201b608e88cc80d3063c002405f808a01a4027400580020114027800500be34e469f80698c3e12445aa405f800a01b402281e100d2017c027406d800a011403680c7248101b6034804f00da017e185804f008a00ec922807d1d560db402f407d808a00eca1f92271d56017e71381cd00bd01b603480450076013c2e685c703ce08b421a84f9062a3022034c001008a001e26a8e9e800b0004022804f000a1cb4003803b26b601b403e807f013201a42a68e7680ff0114027872d26b6050c01d801b2b1e01f4b5f92450bba08b440d964880d30114027872d26b601a44ef803b0002173404f809d2fc202642a68d8b1c5a37ec4d98ec880fb08e4922406d808a00ec03e806d03c2491203ec045028600ec07e978480db011401d806d03b64912036c045009e1cb49ad806913be00ec00085c7043e05fc2a69217104e362c0628dfb1cee0a9c5984069828600ec92281db03c202fc079817f043d001e0228121000e143c0ce8007800e318424585e4800f000469f88cd008900160008045000a34fc1fb88cd000a352c0008d3f0b96171c2fd8c61000e122c6ab807d092e165c2b54007800a31846a58007032634aa003c04f0b92172c4dd8913244a24fc29581390252348c0c58381072a05a2002c0450242013c002861300fe064c245806d008a00ec00085c90b96171c5e089131232247c49f894b12b615ac3c180071d9a18dc24b80690cca33f49a381ad0a162ff2003c001008a17342e485cb0a5614a400581290bd21c4c25980071ca2395431b849700d233f2003c045009e17242e383732a6a47f49d381b70f9e169c317400580fe064c245806d000a011402785c90b963c2c73183731782244c49f80070a5501fe03680050002055404d8ed91e16126403f409b82aa001403683f70946026a0aac00500da0fdc0008ca5191e125c04dc0310002011404d8ca5191e18dc0348cfd192a163426d8caa80d30054034409b8002529c030807f1d9901a601d801700d2019453282a501360c740b1409b80d2005c01d81db03c2055203fc04500764a1400080450b9a17242e584c5168e244c48f893f0a56002c09484ad00360184764406d800a00042e585c70a6a368c6c58d97092e18dc03f8c67004a122c03e856b03261e0c036866b128a36a448c932e80fb17242e58947129624fc48c85290bc6114a002c00500fa01fe0008045023a14d46c58499201101f60028045009e01f419c83731b6e0a9408d807925a101f600280450076082c9518044800b1224022804f0b92172c0028c990a6a319c5e08913127e14ac09c812918e60db477e400589121804022804f004a114c489893f032600144aa806d808a013c2e485cb1b2e35e42958373000f04a477e40058c020094229891510ce24644ad891d1182244c49f8045015620542e481f903fe20342e585c70fda559c19c80050a5614a400481290bce21dc8fe95230ca606dc97085a5056a3a12002ce81056a07f2000c001000a0bcc22c84df000e0c5a002c07f0002001422c804f0b9a172c03e847d00da3c2c6ab872d26b650c404d85d108c2117c6ee80490c4a09e204dc001008a01b403e811d0c3a01fc23e886312262f02036c07f08fa01b4003c07f008a026c262800680fb01fc000804f00fa06cc6d1955b0322398a0d9c07f00fa11f400080451782244c43185d11c7a377203fc00105e63adc24181b31b65000617980450002017c49689210ba207ac6e28d39031e01fc6444001808a131404d800108fa001e4318913000e248c49785cd0b925d8c2f084aa800f3bec303844c8003011426285cd0b92172c28e85d108fa118422f80070002177c2288913123e12b464a807f1b990fde090804483fb011426d8f108367248c497805f808a136c26285271d79015e15a965e800b00140228057128224842e881fd05e634e46e2818f036632246d98033023a017c9618eb685e7135402241fd92822484002804509aa07ae2e88dc5036636cc2838eb68367011423d848517de322202bc0050b92172cbaa81390a5604a402b41699d3a346202bc045009e015c01d816906da13547134057808a135469c40058b9a17242e5847d036614ac294800500ad06ce2e685cb12822514490891908be11842ef85768137136c022407f89462fba02bc0090bc653e4230404583fa13040fe807f008a) (ReplayFast.packedGroup 6 0x42e2075c0ef217203ac0a7c513064903ae075823281df03ac7ae847b20da061c7f882b70c1203bc14b90ae81df127424890b710b642c2075c47b030e3fc4077906d216a05dc24f8499094603ac85c90af2d8e42c485b814f04ba0adc3158913123a246448b9409249e221c4ad89890556422c9538a1f265a1f1450b95772af61ba43db8199061e0f62155c187217242d485687670fce16ac2b68420830f42d426a90af063a11ec26d90b9089e114c090845720da00c420384a301d613148598301301e0b4484582ab030d101e26a90af063a11ec26d90b908ae101c8364457863a136c85a84d5215e115c85c84530465115e96e8e3d01d5114e23d82a5058e0af483690ad211600c4541444f8a220c7626d831c885f123423f8f5d04ea42c218ec42f216e135485790b925ba41b418e93e6886f4f247ae442fa16a135485790b90c0e12242268917131210bc21b84c521662bfc8564437886e31b48364437863a42e2217c64700061ea4aca44078c0e3d7497f891d118242b415a8c4687ef1fd412343e79236561a0bbd37d09ae136c2618ff1216656c4836817705530aa4061908a82ef3fc4857860f0ece196a075c4992162127c857847b217203ac85c907f216e05dc83640eb88f6127c8578499216203ac7f890b7093e42bc300847b25b623a4310833900061e2c226891912ea1d1c3f190ac81d741fc85b802b1c3e246448b8975131205dc83680370656554c1298003067203ac85643d5a172134485a84bf2166127c0ec8b2f20d90e9e23d90af19a20e5e1958232869b0b440c2432b854a0b2416382bb217242b47f8908b0c0e231218ec2b521590c5e3ca836300090096015802500623cfa18ac71b069a5aca179c2f3241a3e02179cf7527323d52169c2d32bc61ae42ac42d38e062c12141c5c10072201211ac7f10fee091a105d4bd0465080651d952f03e5030e15f80c32a921c2434381490d8a214c11992cd05421c2406183070f82572446887c10e12030c343861906021decb73416b864a0b3a062c0410c420dd476080c502d507f61d88aa0820b5e7c396963e80d3041426a85110e1e046403441fb84da32fa0c6c3bf2a51051e00b82c0820b04142888acc820b144428181050e1e4372082c4d50a22140c28c88cd183e145442a87970dfe091c0828759031a157c0a387c727f5041626a85110a32233460f87090a2a1e7c0fc88e903d6041417881fa820b135428185150a2214644668c1f0f3e1bfc3cb885503fa10945d382fd01b6037408282412cee100a0fec4d50a2214644668c1f0f3e1c2428a88e903d607e41e382f903f75a1415a9016831b144442a81fb0bf2051e26a8519119a307c3cf87090a2a4b6c0a380db03f9051e28c85150156063417c82f1020b157c237846d01ba03241209475003604140a3418dad7206cc23d96fb031a146438488cd25b607f60f581f92d0a0ad4b2541f983f2122c2448fe283f347742478fce83d72bdc5f0418d8f3e063460f41b3ad7211ec28c81eb03fa07e4bb6820b08f61d5c100861f08ae13440d997212209080630f820084171c3c0ff420188ae003c281953283f311ec28c80810e1e07e20fec47b0a321c3c0fe808103f107f638796b908f607f40ffc49515d107f60f5861f08f65ae442a81fb0daa1c3c0fe82f92dd22ba43ba9579048e0f1c93b9077149234920fec1eb2656187c28c847b2d7221540fd86d52eda08cc3cb833f03fa07fc3e08277202e115c62b838c83ff5ae40f5861f08f621540fd876483fb187c23d885503f61b541198797072e0b34bf841fb85321cb436b96ae83f338a482c84851e9d07ae387847b0a320204b4e41d1a066122481d41cd9ea23cfc15a8f4683673d34247905e80af4a3402b94a700b629920d6c515185906762bc887f1895062e305845482d30274a594163a4d20c020aac40b175d04fe0ac840b021504e61b3840525a9048e94e954e823b331458d40fd80320cac15140f98f3e0f42079d7b10465035e30982850cd1034e01c8b00818b1d8c01cc75500721fbc06286ad2e7a0b4a062c0390fde213406297fb048d031601c87ef0ff61d3c3aa8757109a4d0c06286c30601031641583d524f21a042df823501a612a4a79813f0352144c02180350402137c4a7404b80a63aea022c2e12cd500e642680390b82510a01cc0450952012c022803928a221343ab8aeb0b82200c0628ca70a262f0a062d7e90979012e01c8b94808b00e40228b9503c2076c119811b050501160228e3d0072012a022c039008a012e5ca8232808b011401c8b95023651442e09701230501163aa82bd17f617cc2e0842e807316fc10e8797109a16e43a787550eae012c1e38039104a2c2201cc74f109a16e43cb963f0eae1d540258039078e1e7c2df824704c61fc4aa2846d08de2c6406280451706041409180d70b4101163aa875704aa405c7c78301008a0e32062c2f50a3d012eb1f81812a5249dc9a19693048e37641d340018002012a05fc00124bd027e00093068137000433740998002496a03ec0012c19017e00089b080bb00044b7405780ba529a027d3f703f654b2022c70910aa14643a787570eaa1b540278797067e577c3df805f008a00ec08a8aeb2a2e563c0f094750a22140c07c843508e60b8c24940458a321d543a786d5009e1e5c131805700be1d5c19f95df00fa))) (q (ReplayFast.packedGroup 6 0x19e4ad9823710aa0bd40e281ed273e29d421181a9032a146454a8ae113a62a245548adf156a08c40b787b907fa02fa0f6c1ed2e6a0a6c53a8709071909b635b8282845b145457141ed8e6e59d45b28b3283cf012ca464171801e00541369404825b4d94119405ba74a247444381c91372002c9d14003a79204940018d59094605c4895802103cd000e0f681712256330489d822d23c2000c017827523d218c401b92a500b6012423d813b02ca244c8d18863025a508c2328d4d0be2111429f837123e108b60b8912b094202ec0f3417182e207b625191f882e305c432381e682e3127c121847b23c205c40f6800282e34784121812508f63b5c19c93a9009605c20f6ced706b6445a0b8d12b08f6127c8f081712d55079e8d081bd8f52119a0cbcda51b3105ce31b866a827b18e4182830705ba1152090c7a91539044601081bd001e0c42063d73d0f55029611b81a928ae012c0f640a1935e520c16c409585f60252025c1210142144402581ac8143079c0f081db032e028402580dd09aa5c1c063803b1e5e30b427f84a5045a014c1e6943f242a0b54512404b83c2076c0cb80a103ce53b4034804b014a132428f404b818e076c0f0803b045a014c7978efd086a50fc09e84f9201a11e416a804b29ca0f1c42c87a300721f62052c0dd098a43e40c240a1814a1e640f394ed0142031c01d8111092e592406e96128223037480b40a58142079c052823f01ba58e2052c0c703c2076c01d83d121ee057c10f93892a31028638780c700760a9426d84c513be07840ed81e7022202942268bfb0f4200ec26280c703b607841838257007e0eb40b9973b00a60fbc27e80a082230a941d48807030a0c1c1f0823f1c82147c24b96e70f3e1e6408886790cc2197499996490e6e32b447c8468822f0d148b5835f022d0d161a28a328927034c3b0448f85725542195c5190655122e3e084d916391216205840913e101864268060881f103cb58443187fe10c2105c7c90d25028e34380a281c7038c10544838c2e4de2240c02111d111fe37e8b5c87c7083c1f1447d80423422237c99d060d0036357800c88db206475943b987520ee21f1c20307c5119e9008af10a1e525c5694461846e214cbf2445f93962a4a22cc4a304650d760d3832113790d3e4ef810a8567049472141cd839a291415b82b31f8501d61aa834f00e905a6019816906ba095a22bc76d27551156167816b0cd5114e74d953a889f0a6444c4089811213ba226c68b0d1e09c2224d5bd259107f60fe8ab080c31d543bd401b8eea5924030801a886f1c642a0852c804b00945e28f79003e401a153c12526c50716008801515d60712028c7772809007600e805115b50746097834516c5014657795b111c9007657784d715de40542699033054e40fc30582a50292130c81a867f00a20074489891912ea0744a60843683a340cc81f860b20421c6c459862503a20ce4ad0893c83a340cc81f860b2a421e0c98b84e2803b40cc22a8b47089a0074801923b03a1014633f8097207240fc8198cd300de4a04489891d1232247c4ba84b1290a15b481b969300a24082153c2a5054e278c8014437a0060a9e153903088671c441834431833252821c3d6f1070e0a9c159901a885f00849544257a6da02740ed81e11a5a006c6da82df04ad10a61bf84288857127c9e444299b821ea47eb441bad4a103cb609126881f0ad453e408f803e17f4047440780624cba0a1c041080d03160a1872d0189101e010943e87ef23441fb432590a61844203832506021abc26b94b70cba5ccc3bd8b24880f112410388d10dee078c19443f796320fdc20383250d7e1ac42188c2c880f486c20386190dd9101e3578431296d0fde36182a887b31fbc1fb43d588fa193c9e08bc0874f3ad41834397840a0854903843286fb059c6e9806e8657144490d431d90ae103a18dc18f09cd0c6630a92328557093cba042a9ac1608ca122c2450a3d0a1688d8f7483ab18e41c981d4838f059c085419da63e0a1203fc4f900fd065e08d8318830f00b415a835b2b9d060e1be87f50532065a0bbcd712ba504463318a66821310ac2138429171503be2c085850a9e014c9a340eb81ca04449e5943a81730ce415291548137009c0e5819c80df026c03784d1215d01be04d806f09ae42e2037c09b00de13647f8406f81723d74b0590b7091201bc83690ad05725aaa05cc09b0172130485940b980de41b485682b90c0e0234339848b2812298420c971480df42b415c802b00de3d74b0590b7085e0c6c1958919122e306495489751312000c19c82c280df42b4015844b00de0e9c05c90b70c2e1c3c3348637216212041cb40b9857200ac217832b14e5026e0c38ff101de42bc015809b2172181c85682b90305026e07582c90136082c85b409b81d6130c85981771eba1a540c38ff101de42bc01590b51a4e10bc4dd891d110e026c154907e813702344dd891d110e071c489891f244a1804015862d009a02e4b138e9d24a63744421810902de1da4367809b0cee19ec25842a990be422c50f90ac81df03acbc980eb261642e407790b70bfa061c7f883d51eba007c0c1c1871fe242d407590ad0ece07c43f389f108360aec84540ef830603ae0758437030e3fc415490af01de5e9483642a9830e3fc483690b509a642e40ec84bf216503be83682b70552) (q (ReplayFast.packedGroup 6 0x184c3ca80950f360e8412f82e5061a350414c82ab059d03863ca879b00aa184c18b836305ca4d0204fc0550c2605d404f8f1704b20b9c9a182e505c206ec1f981a702ce038417682a881c30eacb05813c813f582c0ba8055056604d43cd8233013e0b9418697450532005c19b81d502d64c041bb409f8c261e540ba865d012a04d43cd80550306038410a810301fe03ec16f82e704b20a641c987af2f1a03e42a98ed5013d03e602a82b3046605ac1768e592e12127405581090c8e03e40fe8ac915c62a9c4e6883d0d9a23c404c8ac30ede2a8a07cc05500ce06d4925942f169a03e20c1c05504660bb4309879502ea197404a82b3026a06ec1c983ab2a7e0b8403381830dc605ac0f696872b1e06d20f6c0552fe61cb4119849d01f2037451041838c261e540ba865d012a06ecbf9872d03065e7a0ddc7510e560884bdc4183892e05d602a93c904660bb43098e43302632cc09a8175051a0bac10781bb00aa08cc4de924b051a184c1d58327221e5c9426982ce82eb01549e4823305da184c33486371c86116cc09879b030621e419b875700260674b9181bb02ea4e1a0ddc0550375060e02a93c904660bb43098e43302604d40c181bb80da019a0dac18f00dd060e30986690c6e1e6c02a938707720ddc3ab8ca7033a05d60898b4d233a091209ac9e305760bbc09a82ed26261f7c09ec05500de063c033413581023304a82803726c659b439540f9a31e45848c5918d07aa442a04ac74f2686098a02ac3f50f3e184c02a92630cce146cb734055812a0fd43cf861300aa1d8c09a823f0a36107202ac3f50f3e5b9c3cf8054812b1e7c1fa8613026a146c18983f5026a146c3cf861327f2214407c83cf083a5a6c04a41358f3e5b9a067c2bd0435027ea8b83768137513413b40898f8a3e22033c233054a033c7d381351e8a00ac04484d709823ecc7d58607011a19cc033847b0a1e14bc530929f122606dc3e785c280cf022426b8fb3019e04d47a2809f00cd02260678fa7026a3d140158233054a3ebc0448fb3029e130c04f8fab2fb624747d288870ca102260678fa71f5e04d47a2802b04660a9463b86130d2a181c99784e512262474253870f0136493c431888708f6125c27f850f1f5204f49bc8f831a9a118c9648fad0a7e151ca2a806f039647ec61c897301ce08a43668088827b08cc152865d0f360c5c23f92e91f120b4492440cf89a2127425f8faf019e3eaa09acfa709b613642628fb31f5e3eac30392dd1eea08cc15e8fa51f12061c3f38135189a01bc5898f96819f329c26a84d300de3d147d980270396023411982a51896005443f8fad123e5d2cb91856d00263ca204fc4112331026e30984bf0136466431b8c1f0cd1026e387809b09863eca04dcfa70a5e244c431861330263e0c4c08cb30cd2096431b8fa91a9a4b247d6853f0b0e50f2033c4c11f561c3c30998131f063e9c2978913123e0234ba58f090ce6245c4c4891d110e218c303802b18ee2604659866904b208cc31286370f5e0a944598fa914c24b2c54f957d09d613a402c92c90336088c41e886102ea1dac04f40158262026a007c611100a185c0da80670c2e005414893f3001e5a9a033c015027a184440280cf0c2e17bc38781b527e659ecbe740158c221564b2b80cf0c2e17c42f7806703064fcc00a870f05465f3a0dac2dd0375060e30b861105ba0b3c26c880480cf18e414882ed16824fcc9a881b5002e019c2229492827b0bb41df9350819f18e43e086110bde27ac9b8866d100a3abc30b84d90a2604f2052c2ef03d9024e0c180a5078a274c049814910b22b8c0fb8775019e2a2417682a90f55033e3ba86cf019e1eac32391052bb107de0a4821c814b0524570809313fe024c0b389d315c602940fb8a8904020a943618a9502b2042c1ff8ab5111a166422b4201860207de04982ed02ce29d47d184cf15290296049816715ce07dc54a409393a62b8c0c1809315c608a4b9d8723001a29d454a828315ce1a7c20b93df277a16640528ade81275cec1768a89152a024c2308ae681271b3c1528847036e1e7456f859b28b6115c200809283072b840a4d5fd22ba05220b1c50f149905264ff8f9102ce5f143a0810a819713b46dc40bd859e0c0205ac4e10c36137410040a380960452035c62d016900363848b1908860c1c73e822d017a1c2403581631632110c18383010146111c22282d105c60b947f484db0a3e100c26984c306522a045e686430f020e6c1e1800d046e087c0408a051d7e032c7a0838708be27ec1a38415091a5b4490240cb8102381453d8b891fb102f62218b190e120c1c26b830109a60bfc28f8e410d0e1b8c26190f9088e058c0a485450306032c40086df187501ae05e80bb00d509060f89104846f0f641a840bf878a02fa10cc4450481058e3818eb505162c6410c823706a6078c21682710f822e140b1851e846f19b4116c4d305fd086621683c90c221bdc17f84dd14610806bc581f083ef10640fb41ed80c252646c3406180c20c94b3340618d5e1b0c18087a90fde01820d2c26d05060694a288742834b0a0c13683a7088a0f0c36183010b7e170428f84db09861abc0d2938e838b58a490993eb181a49da063c859018d06a642c8218832b0dac100416f82de02fc7d1416f95c602fc17c810b14d627bc5b040bf95c601a457182f9045a) (ReplayFast.packedGroup 6 0x8448b5405780ae0122043c42b2356053c26d914d00ee4f9c88a4079875201e40294085810e452a03ed281123a2304305802f2b524452004c0092326003439e810b085646ac03e911528fa106c26284d901bd01f60049193001a4714085842b23564a0448b8989123a221c48988e3249e182c0178037023e10bc0108085237a0a940f7809d015604cc0c787d70fa20aec8a580ed2af63b8cabb87c5293e45ac1ed80e5037e1b3c18a807d17fd063e9408917131255f40bec4c1236d04ce8e2810b0e7a46fc40282ad03e25842004c10b085646ac9408913244a182c0178359026605f48df80852b62072c8e2914310d61f8400485e71cae33041da826b226505f6090813387521cf4214412182660484085413396320e4207bc3a90e7a3704b0380f6824310ac8d5811f250254548de891322d6218c39c814d163233040408275226611ec22491b0823f04c40c78fc1023e06448c9411f885646ac0428037001a471404e81ef0a5e46c4489893f086d018e88a96ab00c63b5a08dd1150c1e561c823411786f23704090409d885604ca03bc00d0139015e01a811b00ae01dc95240d381a64454079c2a527cd034ead882c705764c4c8e290471826452a04ec0c3070d018e0198f9280a737040de4049a08e054488a91c50836012425f8051890e46aa024d45d1176262445f8885116e247c3048029236e076404686732596312c78492ad0d525d2c111819b0d9a074ca6b922a8047445415e80f31f82008c58c84d501864db408b91ab238a07840ed80490646014c8998d6b2d56445430491930066092c02888b722d64894471838304ca0a0416883d32a3d014688a82a50c12103c0798fc10046092c45b922516320a9404e803b1a5a4db40f081db00a60c8c8d8913316720b4454782fc8067103c04e9115054a0ce4019803b0146464c19e835722d6471c69683e3249605f408f936d14ca034c9c9806300a2441a019c339081e4454152810b183a0d541b083e32326471c39780332bfe047a019c2a506aa464c0fe913306c2471c19c84d5235607dc01941fd872a1d220fdc37b28e100ce09c84450d2a13648df84071226489449f81fb05a213148db80331f82013413482650bce0e041c281f3237907ee36e809d1b760a7c181833f163a441a0fbc72f272617bc1bd8762822f00ec12b40d785ba0e7406b409189aa4f9c8d5403380660b5c8c94033857a2c64019815104862c5419c8c1d07c6024206fd1c5236e46fc58c80ab238e02143f081f7222a247448b803111822624091957d22960a9406f88ff0215037e9b680f300963f043069192810b2c6482389df021600bc01e8e892502244c48e8919123e22744ba936f058e13148e291b70ce6045c00584af2e9613648df87e1233e21ac2b987470d9a1c5442180988017002c04292ab01bd045e39e8359022e3a9c8c941f7968e4a041a791148247048c99741ed8462519c95841d58542460a075c4a701d506ee1b58eca836b08947ee41af9fa6478c24691ca834708cc28c95b326c90676006823281df0034077418381820eaa0bcc00d018505d68df9115238a46dc0ec904682e300640088c63051e0c1a0b5cb19060905a6b11810a82bb059c23b806e827b1594a7d41358a5e4bfc7a240899f663e9c0448f44824f5a142284125883e1ddc04a80f48213034c1b68760820b010cbf040fb8a2600341fb966681f30e5c74340f3823605a2077c14f0465035e04e80d681c3111c22283cb05be0efc20240d7857a1b7417e8a41088e091a06ac1b714dd034654a83b71581030638780939632024a04ac0c1012a52da060cd1f012b1c3c04a409f82ce065a04ac09f012a03cc17b8092813f0254182812501e61e543cd86130182145c2898cb30cd2035c22d8637013e134c1ec86832fa203840898acc813f184c04a80f3013e0c1406085130cd2116c3cd80d701aa034407c80552e46444c07740f9ae462cbc13d40ef994e05743ec40d1812a0c1430980f30182144c33486370a0a1e6c06b851701aa04943ca812701a213943f8819d2fa203bc0708113129d03463cd80c1012a0c1407980d50c26144c06b85050a2e203cab284c1059e034498980f90eae2ecc25e40f9824a015407c40c18f36030430986690c6e1e5465992cf012a0c1408281ae81830254182809f01e6184c32e814f1e2e0cb412c80c10e5e4824110836b2f9d03061f6850908fd027e04a80f30f2a1e6c02a809f0cba597439782212fda0b3406080fb060a1424084947b041a57344ed97ce82130dbc1d98179074903ee3ca80550f3603eca4340f380aa03ca07dc7950f3601549fa83b304664b9c101947a8183015406088d30125030604a879500aa027c32e965d06d61e6c39797ed059a0884be782fc813f01543ca80950f36184c9e49813046654ec1d2820d040a05f40bc809f0eae0c841b692e7060a0304afc97cd01f3065c070c1a30aca28e204fc0550c26604c334953b0f36035c43c87c10fb102563ca879b00aa184c04f80f904b20a6404a93c9302619a4ad782331c8654ec1d28637040a0854175828d10f21d5c3e6846d0489025604f80e1012903e69a182e52d69038602a879502e23144119865d01b60324a0281fb05ca0e4a04ac09f2c1619740708055046602540a786130e5e0884bf69343059e082ca95409580aa08cc0a7865d01c2)))) (q (q (ReplayFast.packedGroup 6 0x4d2c68f8fb908f612747db802b1c3e020c94f89130e2a1c5c41e924f01321b3cabb40bf817e038c15d8f8b00423e9404a80971f864b747a38617013a1b9c97c8fc5049e2c640608a8d060a10ec37780a705a203fc0fa9577268e2b2446a8fb90fc2246c7df8e1f019713447db40bf81c60aec7c580971f864b747a3809d0dce185c58c98130906127424b80c11f6e3ee41098304814f0aec39f409d812e3f0c96e8f4701c60a9415d824f1f1619d494783191f6d026e15d8f8a812f0b24071409196320c1a01fc3650a460f4c771803f1f15021e00681cd01ae3dc2042c4c51f7502060858355162a13547db400989aa134c26884bf1e8e3f0c0048fbe80fb02547e240378dce00dc05f816702dd011617c832b006f0be4384803705ea018c03e8dc7071a0114446809b0539011601b82f500fa111402288bd0b763b82022c70900c6371c1c68045109e07ec9c9829d0806596a022c6d3008a0ba409c965a80fb1444b29851100fa00dc031851900721e5c3a78755279227c40b386d51c0a08d47b4407d8a2200dc3ab9652806f1c3c17c87091d5e213c28c807d010237540c48559010a0dfc119803726c64b3466094050589021604087091d5e0bd417c8f63243e018c010838d14e9020617c82f50e123abc7b187bb0f7a06c419583cd031a5b9c28d8bf280fb0be417a87091d5e018c42785190dfe02040b39735075e356457585bf0ab22ccc3d1807c81030be417a87091d5e018c21c8f630346487c91e838d0a2a58e203ec2f905ea1c2411983cd071a063459b406389b2018a03cc3d1079e4c6c0f440638e12201428c85110102018c60f85112df5018e08c84d500f21c3c03483cd109e140c03185110e1201f42f6966f163a1f0402684df08ea051c5d3407d80f201a442787092cde12e203cc5110eae06b2031c709109e018c36c84d505ea01a414c83d109160d9c3ad8b1d0136513409580cf26360f3a031c2f10655013628a804d05f2013461683c300af2c6490d404d957a013428a8ace809b175c6168777009a0ea43879578809b212c3738503009a2f8c083806d29d501460b38168809b2b8c28c89e4805f2c640a7802f0102097438483052c5201260a78709001a2b8c34a84d30d821b0c35984df018e2a1c4e8823b2b1900be17282e305da0afc58c81c3029e003436086b3005e0714020c7090a020ca2017c14f0e121a5432f802f15a2134c6b5402f8d861c24571814f054a1a5419c802f157a2b2c4e88ab32d1208bc366835d270e5b3a017c4d309ae379c7368f7b035e022c46340238e122c640ce814f057e1b0c26b802305da39040178035ab0a077a017cb19001a06740a786c309ae008c15f8e410e12147ca398bf5047256acb90838905d65abc69a4023829e1c24571800d0d2a0c144688023150e27445678ad50d9e516c9ae859b28ae2b7a011c00d11a2008c2b28a8b01ca1c2457186cf001a1a5496f821708ce223c065899915e620f4a7f40238aca2752008c71d0e420172004c1d91f7500060178023232600348e28001222a00d40284001809246fc011919316320084000955b238e0f5c0044001806a5a1400091331f8201340119193004200348e2802f006a46ac0158b190a5e244c02b8861025201041528ef12e6a094ca3682550216004417085ef025e0a848b583e5073203842198246808300bc7e080352356008c8c9800d238a14bc000913300ae244c015804d10c2181c020815314c1015e0178049237e02340be40418046464c017810b0082022c6c1914a8083042c0208035235600bc0119193001a47142978913000244cc02680210056181c53080d510c100060119193004201248df8001260a17b44d4926b03ba059a000c0571f8200bc42f914b0046464c0068ef1006a46ac8e28e8902165a1404586070002298202bc02323260084a8295e70012471a024c0352356008c8c9800d238a00bc03191c71c26452c024802100ae042c03bc2bb2e69018e02b810b0092008c64b91928093008c8c98057021600bc055800d0091015e0119193001a471401780352356015c243911480af015c8e38023232600348e2802f006a46ac0558599055a1f1404240578046464c00691c5005e00d48d593351232256c055859902a2139415687c522961a4405381f10e7a00243f0880500fa5ca42d680210ada175c51493ad08421dfc5274035805e12fc26880ab0046464c00680bb02e900be82384c5005e13548d5402f8046464c2409115005e0242019c04b26d900be0119193001a4714017848100662c5488a402f89b200bc0858b1913be46fc0119193001a471406f83730146034c01a402fa37e452c0119193001a47148db8e89005e4cbc4898917123e2624a938c6b0aea15cc06f8057054a2e3c7c94057a49e025c30386732b0255f414489a30d9a1f6c078922b013226644c9893b25e223d4a0182db29ce1c7c22e4023804606440854053811a04c4a409500806b112cb428062804700d41d48057238a014c024911500463e4c26a91ab2f4a3f02029d3130752014a02bcf0d222a015c23d84d32356136c03b96aa80af136c88a8f4b2356183c03b9047228e22fc48d811a806b4f2421591ab1632021c8e28607006a277c9899047238e00ac07b812122d646fc0699438806b445402b82a5085600d40f78df700f246aca048339067a) (q (ReplayFast.packedGroup 6 0x10206bc84d100503561978dbd0661007e5718441121a242c447893b13222b5c019940b0d9a51849eb96a9003e2b9c046859b197214f4ba540d3877a139203cc3670eae01e40b540cf9ba62e9408540cb941e014205fcb1903a9029e58c80a680932c6402440419632010201acb190069002e58c800a817b2c640b840bb963202f2051cb190431018658c8060813f2c640d2409d963204b204dcb19065101b658c806c81332c644e2409796320fa2043cb190875021658c89ec81072c648c14081963211ba03ecb190ddd01d658c954880d72c6468d405f96324862025cb190a3d00fe58c89dc80772c644e340339632274a018cb1913c100b658c89d4801f604c04a800e801300c47db800909a63f0a004c00900764c4c016400980623edc01d80bb1f4a0024000879300663efc34a8fc5100a1ea477b402d805a00cc7b481f113fd00ee0188fb7097e3eec0168f4700663efc0ec8f768067032c018c44b00125a1401980311eee00fc7e2803b0216012c0168f470056002400083151f3204440358f84807f00ec085802d1e8e00cc0068fc3266a245c4c4891510ce012c0188f770056002400086010e7a371c15282bb1f164cb4bae87c514361ba437581cb00be18a4a78403b80623ddc01d8621007d00ee7e2802d1e8e00cc0068fc3266a24644ba891d110e012c0188f770056050c7de871925763efc260803b1f75012e0168f47006600347e180311eee00ac00480010c024cd448b89890f161e443c38fc50c4200fc0858dc7054a0aec7c5932d2eba1f1450d86e90396017a01fc03300624c147bb403b8042059c286923c806700c47bb803300760dd40cb403b80663e940188f771f8a00ec7cc8369032d00ce04f802d1e8e0024000802b027624744438233006600c47bb81b7007d00ee1a0803a807f54e404d403b805a3d1c00480010c021e34a9083e7134900ce0188f77005a3d1c15280331f160ac47e184c31f7600ec7de803f2e06042a01fc02d1e8e002400097af0262244c2bc803e807700b47a380311eee00cc7c582b11f86130c7dd82a51f4a002400086010076244c48f8c6b0ada5c0c085804b09ae3da40f28f9906d64fba025c10b1f8a5454b498f98807f135c7df403b805a3d1c015800900021804225812680673e940188f77005a3d1c01580090002217c0b28f84806300b41218031039a05e47a0403188960024b4296aa805b00cc7bb84db1f8600ec15e8f8b09b23efc26a8fb700963f1401882a5005a2c3401f8122809700c43f08122807f0ce42b0403b81062c6403e961d09aa3edc004800100663ddc3018031010211444899225007e0ce401d802d021601d41b083491f4a3f147cc81ad0095020e03e803f0672045203ec03f067201f4051823280fb00cc7bb803f067200b4085836109263f1201fc009006613547db9685007d00ee288847b09b63f0c0198f771632136426284d51f7e3eec7db8bc112262464912895b007e0ce401d807502163e941b083491f8a3e64025814d2c3a3ef40db856f19be15742d2404b801200045e492091f0a0e04316834d04cd00ee019847b09aa3edc01f83391eee2f0448e88c10062136c00480010c0600b458c803b01463e94bea8249067a3f144e78f9902124daa01fced71eed00ce04c8009000212047d28b1913be042c26c84d51f7e3edc0198c6d1f8900ce3c68082805b012c2408f770096003458c802d021600cc4e7803e805b3ddc025800d1f861e0c0048001005a01f40438f8509aa18b493d8fb680fb002403e80090002012c0068fc30bfa1e0c7bb96331172219c0dc8fb9005a2b1c32a8f85010a5e0c7c5408580120004025800d1f8617f43c18f772c6622e443381b91f7222dc927862d1f0a58a416889a30109012e00480011f4a012c7e284d51f6e025c7bb83570062526c45f891b0315025e58c89df0216025c04cd36f1f85025e7d2804b1f8a13547db878309b23efc041c7e11cad012e0258f77058e012c6708f768097012c01fc03f0103002403ec4d52d09012e1218fa500d22c6415284db139e0244391948d010100fe26a96ab1f6d00260258009093a3edc02a8fc5001a3f0c01f847b01063ddc58c8d672d56042c15281e71ee1012e004849d092e020c0258f76807f002424e849701063ddc01f804b9f4a025c03e403f80963d1c004849d1f6e11ec0418f77001a01543878fc3039a3f14297947d2812244c085834b0ae2493c01f8f9880973d1c004849d1f6e11ec0418f7716320304331865d01222d4414b8fc28013020c7bb804b00123eda025c04b012a3f140418f77013a02647d2409d9e8e020c7bb800d090e3f0a025c0951f8a020c7bb80311a3e1c3c060878301323e9404882a5168a3e64586833906c2042c025969481330d5c58a40979f6e044c92c40838e1e025c06080832e164ec499586171632026414396e50cd218dc089843b12ce014204cc0970f06020cb858f472762042c9958fb7275e004c0b6847b092e053c7dc8fc31c3e244c43180951f8a0c547cc8a0701323e1408881911f49026623d8d4d1f7a1ce429c409781065c2c7a3932b1f6e4ebc009816d0c2e4d2c9bc866d0cce15c47dc8f8508f6053c31280591f86387c48988631a9a1194ade8fbc8107191c63f833900423e9404e86e701c60a9404a92dd012e0aec7e28f471f863e2c3c78675017e) (ReplayFast.packedGroup 6 0xfc2ce93b880031f040228757007200040aa8ba4800300e43ab81c7008a00e404c967d013623d448288fb12d21efc0008ae315c24f8401896ef2755000602280390f82026c04c88fb1276240c453875525d618943df87ef0fe21f3c373806311b6000404e803117522f645eb96ef14862024ba189e92382067c0ad84a70ce6023458d85fd0d4e034c17892b30a06261400485250081027604d88f5120a02649ed8ae08133026c47a89050f8201143ab80390a2a026405a8ae302aa4f8204dc75525d61ef43df87c10fe21ebc022875700722134057809d02ce02d40aa810b0152026c1ef83090a2a59a42ee820501fe3cea022c045012502be3e08757007202bc05ac167019d02be3ab803902ce175c3df87c10f5e055408580a901360f7c184813f0eaa4bac01c8a5b145a0404aa2901c8153056451b409d97b2297c0b3813e813710c4a518a5c80fb289c0da8b5e80cf00bc999405580aa019a001c0031fcd01ee3848ca080eb01f404840579ee60a12028c2b9026d01065449403179d00be287802380a21c24017818100ea015c15f86b30d82008c04a804103c6104a011c05705960b2403a93c900a200bc0c0817f042a001c384802304f2190c31e809a80af015c03ac07f0e12053c028802f03020854006807b03421b140768232805f01d40a7802f001a027403a805100fe1c240a78007001a02bc7438b0f015256c41bf40af80ea053c006823300a202bc2a58b7300e902be03f870900ea053c028802f000e0034b958551161e02a4ad8979106fd02a6077807580a201d4ba485550ef248bc02b4075a792003403a8233001a1acc36081c480eb01d40b993c9000e02a402b40758e12003403a81e30f510106648804080eb01443ba93c9000e003404a87510f56216403a819d01530b24165802280eb197c08480de805f001c028800d00ea0afc16482cb029e1acc9e480b5015e00bc061802301521ea4b9586432fed02a605484cb240d030e017800700ea0b24165814f016a4f24057800d00a21acc36092a1057e1c2404a981306fe010461380f90aa6132c054402f80ea0b2c0068007029e4f2436086b305920afc0288709018600bc04a98131a6e4c72017c0750596001c0a793c9005d030e39a8e5b0826190c31b802280eb001c03a973b2cfe067203dc619001a2a12028c00700fe1c2403d8a05029e4f2422d805080f7035403d807f0e12053c06197050e12024c98b407b818e01ec06a40c780fe030c30c80c70eb9035661d80c3018f1c2404940c38e1205ac07087090986012c0bc8a80815f0364581407f8d861c2400683f701210146165802f859200ba020c00d05920de4003402581262c6a00ec709001a0182009c0c30039001e009814f000e003422c4013800e1c243368013000e18443848051001a078cad781a902d601040254013800e0144384800d0a1e004c26680f48027001c3849410800f01fc0098051001a1ea40038e7d1a1d001e003870902d5004eaea8051001a004c87f400780fe4f24006823300fe02bc02884d304b600343d480130e120a9417682bf0596009487f8117153a2a6c50c824d117e246c06386c3000d031e3d48bb109be052c94a8b57233653d47d840af8592067203fc05100f700343764051801a01ec9e480f109a60144024807b1cfa21646164051801a004c02486190e1206843ea807b2792025457a807f00a2137c27b844e80a328f4028407f80921c2473e804b00f7053c18f8049001a0fda024c70901221b0c3b080950e1205ac03d86190e1206840248091029e038a03dc00d1e46215c22740498026003494a86190092053c3598d5307464fac10282150ec2053c384800d00f60254791809a80f7215c07b404980261c240068ead140a0424a9d4013abaa012400983330be217dc2fa92090e12003403f87a91dce01ec19d407f815e0124009833324120cbc384807f029e30b2057c04900260ccc39985f10bea482419781f30e12003428780f5015e06841f8820d0aa62fca057c04900260ccc904800d0e6603d428785f10bee07cc63a8851040a160c5f9407f940a024426b954080270034009814f01f5004e0098017009209e42f9974504e607cc06a8709001a4f24119828d01c61aac006807f063a075a03fc7a917e5004e08980132e2e041c15282bf009200340a281132792005c00c801303e61c2408a81190466137c93a807f05d605ac46886c10d6602bc0638c3a8233051408993c9002e01240f9800d023246640b98e872a05046608980490e12060c33641158282003408993c900922a9418d806e8227053c083c00d01f70a9c11940498092041c287814f0e12003407d85f5140a49c4b7340fb81f6044c04a84252961044e78394b6820f0384024c10700910426384809101fe48ba083c00d020e107c280863f17e5041e0068125250503de26b85dc809303dc384800d00ae1b0402498130c6a54bc1068205042a0e2c9418ee70135012636086b301ee1c2400687a9020e012407f964d24ee30ea024c25d0d821acc9e4800d05da07140244107801a54bc57440f7a7921c240068619012a1cbc07b81a10ebe4cdc7918939084a067491780ff2a5e1aec0a5816a81ff09bc0b540f7801a03c6361823280af003402b40edacc60612071d561009500be017802281c3053c03a40df89862f32020c6e30206))) (q (ReplayFast.packedGroup 6 0xb74bde4007800e3e9c00584d31f65002e0038fa7003a004c03780071f4e002c7ba80271f5600347d68025112a02e400a400d800e3e9c0058f750156003c7da80551f6200347c184d10021003e0138fab0026003c0374027800e12fc7d34013800e3e9c015800b1eea004cbb98f968027001c7d3800b1eea188c0098fb50e36009cbda8fb0804f001c7d3800b1eea13440098fb50d2a5cdc3398b9d1e8a2e7c01389a0802719cc0058f75173a3d140038fa700aa0c2c1ba9773018a3ec47d4802f1f2e3eb42fe862b12661c94457400b8d2a001c7d382432e32004c7a2802900160024018806f020a134425f8f971f5e3eac1a195ce8063001c7d380250012001c7d38187005500be0038fa709a25f7c25f8faf1f5a54047d5402b897e3eaa012c4d11f5d002e121800b05e63ed40098f4500521a54b8c80071f4e134425f973704fe3eaa005c0071f4e010c7da8243152e002c0048fb100263d1434a82432e323ae445d8989000e3e9c30487e3097e499c7d5401d89aa3d12009c00709aa3e9a005c33924ae015a003c00b1f66135c0058fb3000e0ce426d801d1eea004c586401d9f5e00947da800b1f6600bc26d8f452fa62474443802b00f60072017c00b00fe3eca003c00b000e3eca012c0251f5e002c26b8fb2804b009400584db1f6500960058fb302f201547d886011e8a561c48e8887005600760048a1f1f11002e00e800b1f6900760188f45003a0ae4004400b80164c4c017401d80623d1401580251f5e4cbc48b89891232256c4ba86952e6e27042f492bb001200740e785630b5900c60058b9d005f3dd400482b527cd009626c84c11f5619cc005844b1e8a009499a8fb5122e009e4c48026804b4c4c01240278382002200ec44b1e8a0ae4273844b003a181c09a891713123d1400593131f6a0ae448c897505860ce403b400b8896009c0058031089600ba018c85f0039002e013806f1f4e181c60f80311f6a01547d8800b1e8a007404b82bb001251bc24782b906725cec326805a80630024013806f1f4e01440188f44805f009c0178031a5ba002a017c02700de3e9c0178fb52502246448b8975131200241af82c3055e217c7c4402f98da009e7ba8027056a0022013cf751f4e01bc586835b0011002e7d3800b1eea03cc119400b9f063ec43168fa70c0e2e74163803d11d213140378cd119c20ce47d58fb50ce64cbc489891d123e22cc44e871b0e32002c7cb8fad22825d2a012c6951f4e3dd48a293e6803b00947d38f451f120ac433a801d1f6a01547d8808b0c0e1a5499a928f265a02247548913122e1bac0e481bf0396493c4c49577143603943da888a804b3e9c00e8fb500aa3ec430380251226122409a402580de00747da8f451f12022c158924f05120f4c7328f972a62002200ecf451f123e9c34a802700de00947ba801d183e0b4405d40279e8a3e9c0288008804b5dcc7cb8bdf00110076abb88d512362d1a008cfaf1e8a031403781cb018a01bc013885f1f1206ec00495971f2d00367a2825d001a01bc0138b2f09a2124425f8faf1f523eac0e58059011a19cc00780531f6a3eb40ca8f9703a20022007c17b0011003631685fd09a21a54597977308f6124425f8f971f523eaca6486731f5a03146008fb500121c6c15c92b280030004007800d05a601846dc80c1012202940b5400d801e00345d5800d001e0f1400088050b320ea42dd813d15c1003e000800f005e019c2ac8bf6801f000404f801d1b0e20142ac96570f821eec3de801127925264acd81b1014603041e3809102d6003c05e84d1009613640538103066a059c02387708023000400e85bb100900063aa875700722134022800116a60044018802514862e9420a8041023900c601d85990062000442680110eae011419f893900720eac1be895302b900ee3ab80450002012406b40318eae01140008049109a5072012c15500821212008c757000e000442696d9008a1d3c3aa93430daa2b8c54486db0d8e00e43c187cf004a00ec008967d15c2502c042889111c2576437880cd179e4f5c42e85fd0ce639fc4c386a8802300ec01280450e9e1d549a186d515c62a2436d801100622f3c11180e5007e043c61488890332066c49b8ba917ae4f5c2d884c6807f1d3c3aa8045002200c436d8bcf0076088c9a18a890eae001c05585bb0a1e08f45e584e500e603aa008c0250eae00e4008816700d6042a008c03b004a1d3c3aa86d515c601149a193e3121a229c54480e90db61b1c5a9873d00224b8c0598b27283e11ac5da4011a7c624149789319135e0394112890d114e055c49d888f121e2124b69897125624f5c42e959f009e19d405880ad011e2194050876b0f6e0c3c008872680770094022874f0eaa1b5457186db007200ec5218a552772373c0b18a5e804b1d3c3aa86d515c64d0c5448b53008a00e4012803b148608bc0aa88490812121401f941f14bd00fe3b685da804b01143a7875526861b545718a890eae2d4c01c840b082a2e940188025283e00fc57040419272091c41a82952e7900fe3b68226800301143ab80390fe21f043f787bf0002289c01f8b5f16fa2d9c1fc804116fe14540b38ae30216212403e890d111e240c03181cb0a1e2dbc039810c80c70fe40cc87dd0afa02ac253823d09c90106022875700022d9c01c8a270f822d7c1fc87bf16fa) (q (ReplayFast.packedGroup 5 0x119c01181a701ba0054b4f828d137a208c40c8825001e3c5c16781110f4600a498994a480130a4c1cf80110015001e00481b700025b9c3c1971b00422b0411593e11216264423d84ff00362bcc016800715b1006e010822b1092007c01981ed15ad002656083b7152a52d40c88193043a042c004815f02c21fcc00d400584fa0a3498c8a88800300140004019a20a4eaa000c0012dcd001e00c80248007017c56085d70046003457493c9202e01b46168001241600ac2cc802f000e00c41e395ab00120dcc001403187822a542068008805f03741d480d10fbe56ac130952f2862114cbb988f680572b044df93b9075203443ef83fb2c862ad2014c0131c4a0052012c6cd2455007601284668033039c3668849045e109c48689051216223c49d8991256213c4a6c80710c561a7434b94890caa1ec44bc805d10c61dac232400fa66e0254a4c40058b7610f43618af9047a00144ac82bd09c90016428843d0d86200c3dd87bd289a59bc57c941f0e161404287823d2f8a16fc00c81e90bf20014065971f08e2003a00cc8510bba081c21e86c3289a59bc280850f2f8a000400c801d0cbe00aa00cc43d2f8a1b0c38588511006000444f80290bda177410382050f7a59bc16780c901b60064104942d15b900a63de8028805708142aa8bf280071f9c3f28002801b0a94009400b801a002a014c00d00f1007e006801e804f003401a4025801a024a010c00d15c500760068086803300340404017801a01d200ac00d02d5004e048800d8a220032008c24f04a208242fc400d801a06b2007d3c909bd00360068027078a00da006c70f0a2a003c268800d000200443d48ca7003a2b34a4e9105085639ba008c00d0002003c38786ff0a06215428a8013078e566c57482991a4a2e0480e400d80021c3c00784d10a2a003400a83a915d212541b981f1087d003e012870f0a06145400687090dce003c00882f1000200541d4802108fa482c56682cf2d0a5d1c3f381eb036609f44df8ccb15b25bdc5454011a6fe2b34013800f004200943878515001a07ac0d982b7202d003e9e48c1f001e1c3c26f8010801f1bfc42a85030cbe4f2460f83c7002600043bb800f1be62f1c1ee83e50d1e484493e801901fa0bc405f400f8cbe11cc8668d17002e019416083e5001d00969e4870f002a00940088001004a1c3c28a870903f200a469283c724ee2ba2014c70f0a2a07fa013c70f002900969e480010e1e14540068709002a2ba424a8373159a07e42688241016d005628a8014803b00340f84015afae2ba2009ca1507a1004602683c6801f003438482cf01050036288851500d230b2005c16b0122) (ReplayFast.packedGroup 3 0xc57080010ace0072001c50f00025c6c0a495e88003000400195fd00090006001850f0002000c2808026800b119c2b48841000700040018ae11582001c1db83bb07622a542338033158208ac0108849220a176c9dc8963169a05dc978800500122abc9ff89f480130c84a20820d07d5001e560822b00425ab44868969003200ca001c023158200340008021000e000c01684f314f22b1406e80092f86242448288ed25e20014a8894c5059e06ac1848321104a093c00b8aab04ba0e3a004c1a728f6599401183a900124cfa001c0030026001c000958b0ace)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41469 : (runProg 6 (evenMask 217) (s41469,get4 s41469 0) p41469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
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
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h42 h44 h76 h84 h88 h94 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4225 u20 20) u42 42) u84 84) u106 106)
  have u81 := (R (R (R (R Z4226 u20 20) u42 42) u84 84) u106 106)
  have u33 := (R (R (R (R Z4227 u20 20) u42 42) u84 84) u106 106)
  have u97 := (R (R (R (R Z4228 u20 20) u42 42) u84 84) u106 106)
  have u12 := (R (R (R (R (R Z4930 u20 20) u42 42) u76 76) u84 84) u106 106)
  have good : Claims4 f s41469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3226 u94 94),Z6902,(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R (R Z5069 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1507,Z5785,Z1507,Z1507⟩,⟨(R u49 Z2544 49),Z6319,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3375,(R Z7057 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1038,(R (R Z5209 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1822,(R Z5986 u94 94),Z1822,Z1822⟩,⟨(R u113 Z2727 113),(R Z6511 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3604,(R Z7216 u94 94),(R u79 Z344 79)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5329,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6091,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u104 Z2897 104),Z6627,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z557 79),Z3799,Z7628,(R u79 Z557 79)⟩,⟨Z1341,(R (R Z5569 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2327,(R Z6192 u94 94),Z2327,Z2327⟩,⟨(R u127 Z3063 127),Z6763,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3252 127),Z6959,(R u1 Z37 1)⟩,⟨(R u15 (R u12 Z759 12) 15),Z5103,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1525,(R (R Z5842 u42 42) u106 106),Z1525,Z1525⟩,⟨(R u113 Z2576 113),(R Z6407 u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3451,Z7099,(R u65 Z232 65)⟩,⟨(R Z1074 u81 81),(R (R Z5235 u20 20) u84 84),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1860,Z6016,Z1860,Z1860⟩,⟨(R Z2774 u38 38),Z6536,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3644,Z7262,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1262,Z5372,Z1262,Z1262⟩,⟨Z2083,Z6118,Z2083,Z2083⟩,⟨(R u49 Z2929 49),Z6695,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z643,Z3845,Z7685,Z643⟩,⟨Z1389,(R (R Z5637 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2364,Z6222,Z2364,Z2364⟩,⟨Z3115,Z6816,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3268 63),(R Z6982 u94 94),(R u65 Z69 65)⟩,⟨(R Z810 u76 76),Z5140,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1630 u24 24),Z5868,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2635 113),Z6444,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z276,Z3496,(R Z7120 u94 94),Z276⟩,⟨Z1108,(R (R (R (R Z5261 u20 20) u42 42) u84 84) u106 106),Z1108,Z1108⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6038,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u102 Z2798 102),Z6566,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z440 65),Z3699,Z7422,(R u65 Z440 65)⟩,⟨Z1292,Z5414,Z1292,Z1292⟩,⟨(R u44 Z2191 44),Z6136,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2983,Z6716,Z2983,Z2983⟩⟩,⟨⟨Z683,Z3885,(R Z7728 u94 94),Z683⟩,⟨Z1424,Z5694,Z1424,Z1424⟩,⟨(R u102 Z2394 102),(R Z6252 u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3154 127),(R Z6836 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3317,Z7032,(R u65 Z118 65)⟩,⟨Z935,(R (R Z5176 u42 42) u106 106),Z935,Z935⟩,⟨(R Z1787 u33 33),Z5959,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2687,Z6482,Z2687,Z2687⟩⟩,⟨⟨Z300,Z3543,Z7144,Z300⟩,⟨(R u88 Z1159 88),(R (R (R (R Z5294 u20 20) u42 42) u84 84) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u102 Z1969 102),Z6062,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2850 127),Z6596,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z502,Z3756,(R Z7567 u94 94),Z502⟩,⟨Z1308,Z5528,Z1308,Z1308⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6165,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R Z3014 u106 106),Z6738,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z708,(R (R Z4852 u42 42) u106 106),Z7768,Z708⟩,⟨Z1471,Z5749,Z1471,Z1471⟩,⟨(R u49 Z2510 49),Z6288,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3194,Z6880,Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3232 63),Z6913,(R u1 Z9 1)⟩,⟨(R u79 Z745 79),Z5074,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1511,(R (R Z5819 u42 42) u106 106),Z1511,Z1511⟩,⟨(R u49 Z2548 49),Z6335,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3392,Z7069,(R u1 Z199 1)⟩,⟨(R Z1048 u17 17),(R (R (R (R Z5215 u20 20) u42 42) u84 84) u106 106),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u44 Z1832 44),Z5991,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2738 113),(R Z6521 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z354,Z3616,Z7226,Z354⟩,⟨Z1235,Z5341,Z1235,Z1235⟩,⟨(R u104 Z2063 104),Z6096,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6662,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u12 Z576 12),Z3813,Z7632,(R u12 Z576 12)⟩,⟨Z1350,Z5583,Z1350,Z1350⟩,⟨Z2339,Z6198,Z2339,Z2339⟩,⟨Z3082,Z6781,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3256 127),Z6967,(R u1 Z41 1)⟩,⟨(R u15 (R u12 Z763 12) 15),Z5114,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5846 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),Z6412,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z244,Z3458,Z7105,Z244⟩,⟨Z1082,(R (R (R (R Z5240 u20 20) u42 42) u84 84) u106 106),Z1082,Z1082⟩,⟨Z1885,Z6022,Z1885,Z1885⟩,⟨(R Z2778 u38 38),Z6546,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z406,Z3651,Z7291,Z406⟩,⟨Z1268,Z5392,Z1268,Z1268⟩,⟨(R (R Z2104 u33 33) u42 42),Z6122,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u113 Z2940 113),Z6700,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z648 79),Z3854,(R Z7693 u94 94),(R u79 Z648 79)⟩,⟨Z1394,(R (R Z5656 u42 42) u106 106),Z1394,Z1394⟩,⟨(R Z2372 u38 38),Z6227,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3121 u108 108),Z6820,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3273 63),(R Z6990 u94 94),Z88⟩,⟨(R (R Z887 u17 17) u20 20),Z5147,(R (R Z887 u17 17) u20 20),(R (R Z887 u17 17) u20 20)⟩,⟨(R Z1655 u94 94),Z5890,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2652,(R Z6451 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u102 Z283 102),Z3503,(R Z7126 u94 94),(R u102 Z283 102)⟩,⟨(R u88 Z1115 88),(R (R Z5267 u20 20) u84 84),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u102 Z1957 102),Z6043,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2808 63),Z6571,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3726,(R Z7440 u94 94),(R u65 Z449 65)⟩,⟨Z1296,Z5442,Z1296,Z1296⟩,⟨Z2205,Z6146,Z2205,Z2205⟩,⟨(R Z2989 u42 42),Z6721,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z688,(R (R Z4768 u20 20) u84 84),(R Z7732 u94 94),Z688⟩,⟨(R Z1442 u84 84),Z5707,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6260,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3165 127),Z6840,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3321,Z7036,(R u65 Z129 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z5193 u20 20) u84 84),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1796,Z5964,Z1796,Z1796⟩,⟨(R Z2696 u84 84),Z6488,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u15 Z314 15),Z3560,Z7162,(R u15 Z314 15)⟩,⟨Z1171,(R (R Z5299 u20 20) u84 84),Z1171,Z1171⟩,⟨Z1989,Z6067,Z1989,Z1989⟩,⟨Z2860,Z6607,Z2860,Z2860⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3762,(R Z7584 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1322,Z5538,Z1322,Z1322⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6170,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u63 Z3025 63),Z6744,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4883 u42 42) u106 106),Z7796,(R Z718 u94 94)⟩,⟨Z1493,Z5764,Z1493,Z1493⟩,⟨(R u49 Z2518 49),Z6298,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3199,Z6884,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3238 63),Z6922,(R u65 Z20 65)⟩,⟨(R u79 Z749 79),Z5078,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1515,Z5823,Z1515,Z1515⟩,⟨(R u113 Z2568 113),Z6342,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3399,Z7073,(R u1 Z207 1)⟩,⟨Z1053,(R (R Z5224 u20 20) u84 84),Z1053,Z1053⟩,⟨(R u104 Z1845 104),Z5996,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2745 113),(R Z6526 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3620,(R Z7238 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1247,Z5353,Z1247,Z1247⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6102,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6667,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z3823,(R Z7639 u94 94),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1364,(R (R Z5601 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2343,Z6203,Z2343,Z2343⟩,⟨(R u44 Z3088 44),Z6790,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3260 127),(R Z6971 u94 94),(R u1 Z45 1)⟩,⟨(R u15 Z767 15),Z5127,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5850 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z6418,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z258,Z3464,Z7109,Z258⟩,⟨Z1086,(R (R Z5247 u20 20) u84 84),Z1086,Z1086⟩,⟨(R (R Z1896 u33 33) u38 38),Z6027,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2788,Z6555,Z2788,Z2788⟩⟩,⟨⟨(R u1 Z415 1),Z3666,(R Z7343 u94 94),(R u1 Z415 1)⟩,⟨(R Z1283 u81 81),(R (R Z5399 u42 42) u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2109 u33 33),(R Z6126 u94 94),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u113 Z2952 113),Z6706,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z659 79),Z3873,(R Z7702 u94 94),(R u79 Z659 79)⟩,⟨(R u12 Z1400 12),(R (R Z5665 u42 42) u106 106),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2377,Z6232,Z2377,Z2377⟩,⟨(R u63 Z3125 63),Z6826,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 Z3293 127),Z6997,(R u1 Z100 1)⟩,⟨Z908,Z5153,Z908,Z908⟩,⟨(R (R Z1735 u33 33) u38 38),Z5922,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R Z2669 u20 20),Z6459,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z287,Z3521,Z7131,Z287⟩,⟨Z1129,(R (R Z5274 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6052,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z2826 63),Z6586,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z459,Z3738,Z7445,Z459⟩,⟨Z1300,Z5509,Z1300,Z1300⟩,⟨(R Z2237 u108 108),Z6155,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2995,Z6729,Z2995,Z2995⟩⟩,⟨⟨Z693,(R (R Z4774 u20 20) u84 84),Z7744,Z693⟩,⟨(R (R Z1446 u76 76) u84 84),Z5727,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6270,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3182,Z6847,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3327,Z7043,(R u12 Z146 12)⟩,⟨Z963,(R (R Z5197 u20 20) u84 84),Z963,Z963⟩,⟨(R Z1812 u97 97),Z5978,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2700,(R Z6495 u94 94),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z320 15),Z3578,Z7171,(R u15 Z320 15)⟩,⟨(R u88 Z1212 88),(R (R Z5308 u20 20) u84 84),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R Z2002 u40 40),Z6072,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6616,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3769,Z7589,(R u15 (R u12 Z519 12) 15)⟩,⟨Z1329,Z5545,Z1329,Z1329⟩,⟨Z2302,Z6176,Z2302,Z2302⟩,⟨(R u127 Z3045 127),Z6749,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5057 u20 20) u84 84),Z7842,(R Z722 u94 94)⟩,⟨(R Z1497 u94 94),(R (R Z5770 u42 42) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2527 113),(R Z6308 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3209,Z6889,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3248 127),Z6936,(R u65 Z28 65)⟩,⟨(R u79 Z753 79),Z5084,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1519,(R (R Z5838 u42 42) u106 106),Z1519,Z1519⟩,⟨(R u113 Z2572 113),Z6348,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3417,Z7080,(R u65 Z221 65)⟩,⟨Z1064,(R (R Z5231 u20 20) u84 84),Z1064,Z1064⟩,⟨(R u104 Z1851 104),Z6007,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2757,(R Z6531 u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3637,(R Z7247 u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1256 u17 17),Z5365,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6107,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2920 49),Z6690,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z621 15),Z3831,Z7643,(R u15 Z621 15)⟩,⟨Z1371,Z5628,Z1371,Z1371⟩,⟨Z2348,Z6212,Z2348,Z2348⟩,⟨Z3106,(R Z6807 u94 94),Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3264,Z6978,(R u65 Z65 65)⟩,⟨(R u79 Z788 79),Z5134,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1618,Z5857,Z1618,Z1618⟩,⟨(R u113 Z2624 113),Z6436,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3489,Z7116,(R Z270 u38 38)⟩,⟨Z1096,(R (R Z5255 u20 20) u84 84),Z1096,Z1096⟩,⟨(R u102 Z1906 102),Z6032,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2794,Z6560,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z426 1),Z3684,Z7394,(R u1 Z426 1)⟩,⟨Z1288,Z5406,Z1288,Z1288⟩,⟨(R (R Z2133 u97 97) u106 106),Z6131,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u113 Z2958 113),Z6711,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z676,Z3879,(R Z7710 u94 94),Z676⟩,⟨(R u12 Z1410 12),Z5686,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2384,Z6244,Z2384,Z2384⟩,⟨(R u63 Z3140 63),(R Z6830 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3297 127),Z7006,(R u1 Z104 1)⟩,⟨(R (R Z914 u81 81) u84 84),Z5171,(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨(R Z2673 u20 20),Z6470,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u102 Z291 102),Z3536,Z7136,(R u102 Z291 102)⟩,⟨(R Z1153 u24 24),(R (R Z5288 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6056,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2841 127),Z6591,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u12 Z471 12),Z3745,Z7458,(R u12 Z471 12)⟩,⟨Z1304,Z5520,Z1304,Z1304⟩,⟨(R u44 Z2247 44),Z6160,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3006,Z6733,Z3006,Z3006⟩⟩,⟨⟨Z697,(R (R Z4783 u20 20) u84 84),Z7764,Z697⟩,⟨Z1455,(R (R Z5734 u42 42) u106 106),Z1455,Z1455⟩,⟨(R u44 Z2467 44),Z6280,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3190,Z6860,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3353,Z7052,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5204 u20 20) u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1817 u97 97),Z5982,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2713 49),(R Z6500 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3593,Z7198,(R u79 Z335 79)⟩,⟨(R u88 Z1223 88),Z5314,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u104 Z2010 104),Z6086,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2888 104),Z6622,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z550 79),Z3793,Z7596,(R u79 Z550 79)⟩,⟨(R Z1336 u94 94),Z5562,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2313,Z6187,Z2313,Z2313⟩,⟨(R u127 Z3056 127),Z6754,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5062 u20 20) u84 84),Z7852,(R u15 Z730 15)⟩,⟨Z1503,Z5775,Z1503,Z1503⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6314,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3217,Z6897,Z3217,Z3217⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3227 u94 94),Z6905,(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R (R Z5070 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1508,Z5788,Z1508,Z1508⟩,⟨(R u49 Z2545 49),Z6320,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3376,Z7058,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1044 u17 17),(R (R Z5210 u20 20) u84 84),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u44 Z1826 44),(R Z5987 u94 94),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2731 113),(R Z6512 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3613,Z7217,(R u79 Z346 79)⟩,⟨(R u88 Z1232 88),(R (R Z5333 u42 42) u106 106),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6092,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u88 Z2898 88),Z6628,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z562 u76 76),Z3800,Z7629,(R Z562 u76 76)⟩,⟨Z1343,(R (R Z5571 u42 42) u106 106),Z1343,Z1343⟩,⟨Z2328,Z6194,Z2328,Z2328⟩,⟨Z3071,Z6767,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3253 127),(R Z6960 u94 94),(R u1 Z38 1)⟩,⟨(R u15 Z760 15),Z5104,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1526,(R (R Z5843 u42 42) u106 106),Z1526,Z1526⟩,⟨(R u113 Z2577 113),(R Z6408 u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3452,Z7101,(R u65 Z237 65)⟩,⟨(R Z1075 u81 81),(R (R Z5236 u20 20) u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 Z1863 104),Z6018,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2775,Z6538,Z2775,Z2775⟩⟩,⟨⟨(R u104 Z397 104),Z3645,Z7288,(R u104 Z397 104)⟩,⟨Z1264,(R (R Z5375 u42 42) u106 106),Z1264,Z1264⟩,⟨Z2096,Z6119,Z2096,Z2096⟩,⟨(R u49 Z2930 49),Z6696,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z645 79),Z3847,Z7687,(R u79 Z645 79)⟩,⟨Z1390,Z5652,Z1390,Z1390⟩,⟨(R (R Z2369 u38 38) u42 42),Z6223,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3118 u108 108),Z6817,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3269 63),(R Z6984 u94 94),(R u65 Z70 65)⟩,⟨Z864,(R (R Z5141 u42 42) u106 106),Z864,Z864⟩,⟨(R Z1631 u24 24),Z5869,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),Z6446,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3498,(R Z7122 u94 94),(R u102 Z277 102)⟩,⟨Z1109,(R (R Z5262 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6039,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u102 Z2799 102),Z6567,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3701,(R Z7423 u94 94),(R u65 Z441 65)⟩,⟨Z1293,Z5417,Z1293,Z1293⟩,⟨(R u44 Z2192 44),Z6138,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R Z2986 u42 42),Z6718,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z684,Z3886,(R Z7729 u94 94),Z684⟩,⟨Z1427,Z5698,Z1427,Z1427⟩,⟨(R Z2397 u106 106),Z6254,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3162 127),(R Z6837 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3318,Z7033,(R u65 Z126 65)⟩,⟨Z937,(R (R Z5177 u42 42) u106 106),Z937,Z937⟩,⟨(R Z1788 u33 33),Z5960,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2690,Z6483,Z2690,Z2690⟩⟩,⟨⟨(R u15 Z305 15),Z3553,Z7149,(R u15 Z305 15)⟩,⟨(R u88 Z1161 88),(R (R (R (R Z5295 u20 20) u42 42) u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u102 Z1970 102),Z6063,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2852 127),Z6598,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z506 u76 76),Z3758,Z7577,(R Z506 u76 76)⟩,⟨Z1316,Z5531,Z1316,Z1316⟩,⟨(R u44 Z2259 44),Z6166,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3015 u106 106),Z6739,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z710,Z4855,Z7791,Z710⟩,⟨Z1490,(R (R Z5761 u42 42) u106 106),Z1490,Z1490⟩,⟨(R u49 Z2511 49),Z6290,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3195,Z6881,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3234 63),Z6914,(R u1 Z12 1)⟩,⟨(R u79 Z746 79),Z5075,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1512,(R (R Z5820 u42 42) u106 106),Z1512,Z1512⟩,⟨(R u49 Z2549 49),Z6336,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3393,Z7070,(R u1 Z200 1)⟩,⟨(R Z1049 u17 17),(R (R Z5218 u20 20) u84 84),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u44 Z1833 44),Z5992,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2739 113),(R Z6522 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z364,Z3617,(R Z7227 u94 94),Z364⟩,⟨Z1236,Z5350,Z1236,Z1236⟩,⟨(R u104 Z2064 104),Z6098,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2902 104),Z6663,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z3814,(R Z7633 u94 94),(R u44 (R u12 Z578 12) 44)⟩,⟨Z1355,Z5587,Z1355,Z1355⟩,⟨Z2340,Z6199,Z2340,Z2340⟩,⟨(R u44 Z3085 44),(R Z6782 u94 94),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3257 127),Z6968,(R u1 Z42 1)⟩,⟨(R u15 (R u12 Z764 12) 15),Z5115,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5847 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z6414,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z247,Z3460,Z7106,Z247⟩,⟨Z1083,(R (R Z5243 u20 20) u84 84),Z1083,Z1083⟩,⟨(R (R Z1892 u33 33) u38 38),Z6023,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R Z2779 u38 38),Z6547,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z408 1),Z3661,Z7292,(R u1 Z408 1)⟩,⟨Z1273,Z5393,Z1273,Z1273⟩,⟨(R (R Z2105 u33 33) u42 42),Z6123,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u113 Z2943 113),Z6702,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z656 79),Z3861,(R Z7694 u94 94),(R u79 Z656 79)⟩,⟨Z1395,Z5659,Z1395,Z1395⟩,⟨(R (R Z2373 u38 38) u42 42),Z6228,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3122 u108 108),Z6821,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u63 Z3274 63),(R Z6991 u94 94),(R u1 Z90 1)⟩,⟨(R (R Z888 u17 17) u20 20),Z5149,(R (R Z888 u17 17) u20 20),(R (R Z888 u17 17) u20 20)⟩,⟨Z1712,Z5891,Z1712,Z1712⟩,⟨Z2653,(R Z6452 u94 94),Z2653,Z2653⟩⟩,⟨⟨Z284,Z3505,(R Z7127 u94 94),Z284⟩,⟨(R u88 Z1118 88),(R (R Z5269 u20 20) u84 84),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u102 Z1958 102),Z6044,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2811 63),Z6572,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3729,(R Z7441 u94 94),(R u65 Z450 65)⟩,⟨Z1297,(R (R Z5457 u42 42) u106 106),Z1297,Z1297⟩,⟨Z2229,Z6147,Z2229,Z2229⟩,⟨(R Z2990 u42 42),Z6722,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z689,(R (R Z4770 u20 20) u84 84),Z7737,Z689⟩,⟨(R Z1443 u76 76),(R (R Z5710 u42 42) u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6262,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3166 127),Z6844,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3324,Z7040,(R u65 Z130 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5194 u20 20) u84 84),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1799,Z5966,Z1799,Z1799⟩,⟨(R Z2697 u84 84),Z6490,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u15 Z315 15),Z3561,Z7168,(R u15 Z315 15)⟩,⟨Z1181,(R (R Z5302 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1990,Z6068,Z1990,Z1990⟩,⟨Z2870,Z6608,Z2870,Z2870⟩⟩,⟨⟨(R Z510 u106 106),Z3763,(R Z7585 u94 94),(R Z510 u106 106)⟩,⟨Z1323,Z5540,Z1323,Z1323⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6172,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R u63 Z3030 63),Z6745,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z719,(R (R Z4884 u42 42) u106 106),Z7813,Z719⟩,⟨(R Z1494 u94 94),Z5767,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6300,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3200,Z6885,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3239 63),Z6931,(R u65 Z21 65)⟩,⟨(R u79 Z750 79),Z5080,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1516,Z5824,Z1516,Z1516⟩,⟨(R u113 Z2569 113),Z6344,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3403,Z7074,(R u1 Z211 1)⟩,⟨Z1057,(R (R Z5225 u20 20) u84 84),Z1057,Z1057⟩,⟨Z1847,Z5998,Z1847,Z1847⟩,⟨Z2750,(R Z6527 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3632,(R Z7244 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1248,Z5355,Z1248,Z1248⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6103,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2912,Z6668,Z2912,Z2912⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z3826,(R Z7640 u94 94),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1366,Z5606,Z1366,Z1366⟩,⟨Z2344,Z6204,Z2344,Z2344⟩,⟨(R u44 Z3091 44),Z6791,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3261 127),Z6972,(R u65 Z62 65)⟩,⟨(R u15 Z768 15),Z5128,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5851 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z6420,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z261,Z3465,Z7110,Z261⟩,⟨Z1093,(R (R Z5248 u20 20) u84 84),Z1093,Z1093⟩,⟨(R Z1897 u33 33),Z6028,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u102 Z2789 102),Z6556,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u1 Z420 1),Z3668,(R Z7350 u94 94),(R u1 Z420 1)⟩,⟨(R Z1285 u81 81),(R (R Z5400 u42 42) u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2121,(R Z6127 u94 94),Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z6707,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z660 79),Z3874,(R Z7704 u94 94),(R u79 Z660 79)⟩,⟨Z1401,Z5671,Z1401,Z1401⟩,⟨Z2378,Z6234,Z2378,Z2378⟩,⟨(R u63 Z3127 63),Z6827,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 Z3294 127),Z6998,(R u1 Z101 1)⟩,⟨(R (R Z911 u81 81) u84 84),Z5156,(R (R Z911 u81 81) u84 84),(R (R Z911 u81 81) u84 84)⟩,⟨(R (R Z1736 u33 33) u42 42),Z5938,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R Z2670 u20 20),Z6460,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u102 Z288 102),Z3522,Z7133,(R u102 Z288 102)⟩,⟨Z1141,(R (R Z5275 u20 20) u84 84),Z1141,Z1141⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6053,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2834 127),Z6587,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u12 Z460 12),Z3739,Z7449,(R u12 Z460 12)⟩,⟨Z1301,Z5510,Z1301,Z1301⟩,⟨(R Z2238 u108 108),Z6156,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2998,Z6730,Z2998,Z2998⟩⟩,⟨⟨Z694,(R (R (R (R Z4777 u20 20) u42 42) u84 84) u106 106),Z7746,Z694⟩,⟨Z1447,Z5731,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6272,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3183,Z6852,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3328,Z7045,(R u12 Z159 12)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5198 u20 20) u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1813 u97 97),Z5979,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u49 Z2706 49),(R Z6496 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3585,Z7172,(R u79 Z328 79)⟩,⟨(R u88 Z1216 88),(R (R Z5309 u20 20) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2003,Z6078,Z2003,Z2003⟩,⟨(R (R Z2884 u24 24) u40 40),Z6618,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z524 15),Z3771,Z7591,(R u15 Z524 15)⟩,⟨Z1330,Z5547,Z1330,Z1330⟩,⟨Z2303,Z6182,Z2303,Z2303⟩,⟨(R u127 Z3049 127),Z6751,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5059 u20 20) u84 84),Z7849,(R Z723 u94 94)⟩,⟨Z1499,(R (R Z5772 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6310,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3211,(R Z6890 u94 94),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u127 Z3249 127),Z6943,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z754 79),Z5086,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1520,(R (R Z5839 u42 42) u106 106),Z1520,Z1520⟩,⟨(R u113 Z2573 113),Z6402,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3418,Z7081,(R u65 Z225 65)⟩,⟨(R Z1070 u81 81),(R (R Z5232 u20 20) u84 84),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1854,Z6008,Z1854,Z1854⟩,⟨Z2762,(R Z6532 u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u88 Z391 88),Z3639,Z7248,(R u88 Z391 88)⟩,⟨(R Z1257 u17 17),(R (R Z5366 u42 42) u106 106),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u104 Z2073 104),Z6108,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u49 Z2921 49),Z6691,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z622 15),Z3832,Z7649,(R u15 Z622 15)⟩,⟨Z1375,(R (R Z5632 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2351,Z6218,Z2351,Z2351⟩,⟨Z3108,Z6808,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z3265 63),Z6979,(R u65 Z66 65)⟩,⟨(R u79 Z792 79),Z5136,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1619,Z5858,Z1619,Z1619⟩,⟨(R u113 Z2632 113),Z6438,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3491,Z7117,(R Z272 u38 38)⟩,⟨(R u88 Z1103 88),(R (R Z5257 u20 20) u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z1911,Z6034,Z1911,Z1911⟩,⟨(R u102 Z2795 102),Z6562,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z429,Z3686,Z7397,Z429⟩,⟨Z1289,Z5408,Z1289,Z1289⟩,⟨(R (R Z2134 u97 97) u106 106),Z6132,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z2961,Z6712,Z2961,Z2961⟩⟩,⟨⟨Z677,Z3880,(R Z7711 u94 94),Z677⟩,⟨(R u12 Z1413 12),(R (R Z5687 u42 42) u106 106),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u102 Z2388 102),Z6246,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3151 127),(R Z6831 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3299 127),Z7013,(R u65 Z115 65)⟩,⟨(R Z915 u81 81),(R (R Z5172 u42 42) u106 106),(R Z915 u81 81),(R Z915 u81 81)⟩,⟨Z1770,Z5955,Z1770,Z1770⟩,⟨Z2678,Z6472,Z2678,Z2678⟩⟩,⟨⟨(R u102 Z292 102),Z3538,Z7137,(R u102 Z292 102)⟩,⟨(R Z1154 u24 24),(R (R Z5291 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6058 u94 94),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2846 127),Z6592,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z476,Z3746,Z7467,Z476⟩,⟨Z1305,Z5521,Z1305,Z1305⟩,⟨(R u44 Z2248 44),Z6162,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3009,Z6735,Z3009,Z3009⟩⟩,⟨⟨Z702,Z4798,Z7765,Z702⟩,⟨Z1464,(R (R Z5736 u42 42) u106 106),Z1464,Z1464⟩,⟨(R Z2478 u40 40),Z6282,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3191,Z6862,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3357,Z7053,(R Z189 u76 76)⟩,⟨(R Z969 u81 81),(R (R Z5205 u20 20) u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1818,Z5983,Z1818,Z1818⟩,⟨(R u49 Z2717 49),(R Z6503 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3595,Z7199,(R u79 Z340 79)⟩,⟨(R u88 Z1224 88),Z5315,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u104 Z2013 104),Z6087,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u88 Z2889 88),Z6623,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z551 79),Z3794,Z7604,(R u79 Z551 79)⟩,⟨(R Z1337 u94 94),(R (R Z5566 u42 42) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2318,Z6188,Z2318,Z2318⟩,⟨(R u127 Z3057 127),Z6755,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5063 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1504,Z5777,Z1504,Z1504⟩,⟨Z2541,Z6315,Z2541,Z2541⟩,⟨Z3220,Z6898,Z3220,Z3220⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3228 u94 94),(R Z6906 u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R (R Z5071 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1509,(R (R Z5817 u42 42) u106 106),Z1509,Z1509⟩,⟨(R u49 Z2546 49),Z6328,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z194,Z3378,Z7066,Z194⟩,⟨(R Z1045 u17 17),(R (R Z5211 u20 20) u84 84),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u44 Z1827 44),(R Z5988 u94 94),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2732 113),(R Z6519 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z349,Z3614,Z7223,Z349⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5339,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6094,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u104 Z2899 104),Z6659,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u12 Z567 12),Z3810,Z7630,(R u12 Z567 12)⟩,⟨Z1345,Z5573,Z1345,Z1345⟩,⟨Z2331,Z6195,Z2331,Z2331⟩,⟨Z3073,(R Z6768 u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3254 127),Z6961,(R u1 Z39 1)⟩,⟨(R u15 Z761 15),Z5105,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1553,(R (R Z5844 u42 42) u106 106),Z1553,Z1553⟩,⟨Z2594,Z6410,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z238 65),Z3455,Z7103,(R u65 Z238 65)⟩,⟨Z1076,(R (R Z5237 u20 20) u84 84),Z1076,Z1076⟩,⟨(R Z1868 u108 108),Z6019,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2776 u38 38),Z6539,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3647,Z7289,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1265,Z5381,Z1265,Z1265⟩,⟨Z2099,Z6120,Z2099,Z2099⟩,⟨(R u49 Z2932 49),Z6698,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z646 79),Z3848,(R Z7688 u94 94),(R u79 Z646 79)⟩,⟨Z1392,Z5653,Z1392,Z1392⟩,⟨(R (R Z2370 u38 38) u42 42),Z6224,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3119,(R Z6818 u94 94),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3271 63),(R Z6988 u94 94),(R u65 Z71 65)⟩,⟨(R (R Z885 u17 17) u20 20),Z5144,(R (R Z885 u17 17) u20 20),(R (R Z885 u17 17) u20 20)⟩,⟨(R u88 Z1649 88),Z5871,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2645,Z6448,Z2645,Z2645⟩⟩,⟨⟨Z281,Z3500,(R Z7124 u94 94),Z281⟩,⟨Z1112,(R (R Z5264 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6040,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2801,Z6568,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z446 65),Z3703,Z7432,(R u65 Z446 65)⟩,⟨Z1294,Z5418,Z1294,Z1294⟩,⟨(R u44 Z2193 44),Z6139,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2987,Z6719,Z2987,Z2987⟩⟩,⟨⟨Z685,Z4757,(R Z7730 u94 94),Z685⟩,⟨Z1433,Z5701,Z1433,Z1433⟩,⟨Z2401,Z6255,Z2401,Z2401⟩,⟨(R u127 Z3163 127),(R Z6838 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3319,Z7034,(R u65 Z127 65)⟩,⟨(R (R Z938 u17 17) u20 20),Z5189,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R Z1789 u33 33),Z5962,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2694,Z6484,Z2694,Z2694⟩⟩,⟨⟨(R u15 Z308 15),Z3557,Z7150,(R u15 Z308 15)⟩,⟨(R u88 Z1162 88),(R (R (R (R Z5296 u20 20) u42 42) u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u102 Z1975 102),Z6064,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2855,Z6599,Z2855,Z2855⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3759,(R Z7578 u94 94),(R (R Z507 u76 76) u106 106)⟩,⟨Z1317,Z5532,Z1317,Z1317⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6167,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R Z3016 u106 106),Z6740,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z712,(R (R Z4861 u42 42) u106 106),Z7792,Z712⟩,⟨Z1491,Z5762,Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6291,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3196,Z6882,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u63 Z3235 63),Z6915,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z747 79),Z5076,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1513,(R (R Z5821 u42 42) u106 106),Z1513,Z1513⟩,⟨(R u49 Z2550 49),Z6338,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3395,(R Z7071 u94 94),(R u1 Z201 1)⟩,⟨Z1051,(R (R Z5222 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1834,Z5994,Z1834,Z1834⟩,⟨(R u113 Z2743 113),(R Z6524 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3618,Z7235,(R (R Z376 u24 24) u40 40)⟩,⟨Z1239,Z5351,Z1239,Z1239⟩,⟨(R u104 Z2065 104),Z6099,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u88 Z2903 88),Z6664,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u12 Z579 12),Z3816,(R Z7634 u94 94),(R u12 Z579 12)⟩,⟨Z1356,(R (R Z5591 u42 42) u106 106),Z1356,Z1356⟩,⟨Z2341,Z6200,Z2341,Z2341⟩,⟨Z3086,Z6783,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3258 127),Z6969,(R u1 Z43 1)⟩,⟨(R u15 (R u12 Z765 12) 15),(R (R Z5120 u42 42) u106 106),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5848 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6415,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z249,Z3462,(R Z7107 u94 94),Z249⟩,⟨Z1084,(R (R Z5245 u20 20) u84 84),Z1084,Z1084⟩,⟨(R (R Z1893 u33 33) u38 38),Z6024,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2781,Z6548,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z411 1),Z3663,(R Z7321 u94 94),(R u1 Z411 1)⟩,⟨Z1280,(R (R Z5397 u42 42) u106 106),Z1280,Z1280⟩,⟨(R (R Z2107 u33 33) u42 42),Z6124,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u113 Z2946 113),Z6703,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z657 79),Z3866,(R Z7695 u94 94),(R u79 Z657 79)⟩,⟨(R u12 Z1397 12),Z5661,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6230,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R Z3123 u108 108),Z6823,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3291 127),Z6992,(R u1 Z91 1)⟩,⟨(R Z889 u17 17),(R (R Z5150 u42 42) u106 106),(R Z889 u17 17),(R Z889 u17 17)⟩,⟨(R (R (R Z1733 u33 33) u38 38) u42 42),Z5915,(R (R (R Z1733 u33 33) u38 38) u42 42),(R (R (R Z1733 u33 33) u38 38) u42 42)⟩,⟨Z2664,Z6454,Z2664,Z2664⟩⟩,⟨⟨Z285,Z3506,Z7128,Z285⟩,⟨Z1121,(R (R (R (R Z5270 u20 20) u42 42) u84 84) u106 106),Z1121,Z1121⟩,⟨(R u102 Z1959 102),Z6050,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2814 63),Z6579,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3733,(R Z7442 u94 94),(R u65 Z452 65)⟩,⟨Z1298,Z5463,Z1298,Z1298⟩,⟨Z2230,Z6148,Z2230,Z2230⟩,⟨(R Z2991 u42 42),Z6727,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z690,(R (R Z4771 u20 20) u84 84),Z7738,Z690⟩,⟨(R (R Z1444 u76 76) u84 84),Z5716,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6263,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3175,Z6845,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z139,Z3325,Z7041,Z139⟩,⟨Z960,(R (R Z5195 u20 20) u84 84),Z960,Z960⟩,⟨Z1808,Z5968,Z1808,Z1808⟩,⟨(R Z2698 u84 84),Z6492,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u15 Z317 15),Z3575,Z7169,(R u15 Z317 15)⟩,⟨(R u88 Z1210 88),(R (R Z5306 u20 20) u84 84),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R Z1999 u40 40),Z6070,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2881 u24 24),Z6614,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3765,(R Z7586 u94 94),(R (R Z511 u76 76) u106 106)⟩,⟨Z1324,Z5541,Z1324,Z1324⟩,⟨Z2295,Z6174,Z2295,Z2295⟩,⟨(R u63 Z3031 63),Z6746,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4885 u42 42) u106 106),Z7816,(R Z720 u94 94)⟩,⟨(R Z1495 u94 94),(R (R Z5768 u42 42) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2525 113),Z6302,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3201,Z6886,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3244 63),Z6934,(R u65 Z24 65)⟩,⟨(R u79 Z751 79),(R (R Z5081 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1517,Z5828,Z1517,Z1517⟩,⟨(R u113 Z2570 113),Z6346,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3412,Z7078,(R u1 Z212 1)⟩,⟨Z1058,(R (R (R (R Z5228 u20 20) u42 42) u84 84) u106 106),Z1058,Z1058⟩,⟨Z1848,Z5999,Z1848,Z1848⟩,⟨Z2753,(R Z6528 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u88 Z382 88),Z3633,(R Z7245 u94 94),(R u88 Z382 88)⟩,⟨Z1251,(R (R Z5356 u42 42) u106 106),Z1251,Z1251⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6104,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2914 49),Z6670,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z618,Z3829,(R Z7641 u94 94),Z618⟩,⟨Z1369,(R (R Z5610 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2345,Z6210,Z2345,Z2345⟩,⟨Z3099,Z6792,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3262 127),Z6974,(R u65 Z63 65)⟩,⟨(R u79 Z786 79),Z5130,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5852 u42 42) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z6428,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z268,Z3467,Z7114,Z268⟩,⟨Z1094,(R (R (R (R Z5251 u20 20) u42 42) u84 84) u106 106),Z1094,Z1094⟩,⟨(R u102 Z1899 102),Z6030,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2790,Z6558,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z423 1),Z3670,(R Z7352 u94 94),(R u1 Z423 1)⟩,⟨(R Z1286 u81 81),(R (R Z5401 u42 42) u106 106),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z6128 u94 94),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u113 Z2955 113),Z6708,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z669,Z3875,(R Z7708 u94 94),Z669⟩,⟨(R u12 Z1404 12),(R (R Z5680 u42 42) u106 106),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u102 Z2382 102),Z6236,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3128 63),Z6828,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 Z3295 127),Z6999,(R u1 Z102 1)⟩,⟨(R (R Z912 u81 81) u84 84),(R (R Z5165 u42 42) u106 106),(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),Z5942,(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,⟨(R Z2671 u20 20),Z6463,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u102 Z289 102),Z3524,Z7134,(R u102 Z289 102)⟩,⟨Z1142,(R (R Z5276 u20 20) u84 84),Z1142,Z1142⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6054,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2837 127),Z6588,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u12 Z462 12),Z3741,Z7450,(R u12 Z462 12)⟩,⟨Z1302,(R (R Z5514 u42 42) u106 106),Z1302,Z1302⟩,⟨(R Z2240 u108 108),Z6158,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3002,Z6731,Z3002,Z3002⟩⟩,⟨⟨Z695,(R (R Z4780 u20 20) u84 84),Z7747,Z695⟩,⟨Z1452,(R (R Z5732 u42 42) u106 106),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6278,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3186,Z6853,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3351,Z7049,(R Z164 u20 20)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R (R (R Z5201 u20 20) u42 42) u84 84) u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z1814 u97 97),Z5980,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u49 Z2707 49),(R Z6498 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3589,Z7190,(R u79 Z331 79)⟩,⟨(R u88 Z1217 88),(R (R Z5312 u20 20) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u104 Z2004 104),Z6079,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6619,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z525 15),Z3773,Z7593,(R u15 Z525 15)⟩,⟨Z1334,Z5550,Z1334,Z1334⟩,⟨Z2304,Z6184,Z2304,Z2304⟩,⟨(R u127 Z3050 127),Z6752,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5060 u20 20) u84 84),Z7850,(R u15 Z726 15)⟩,⟨Z1501,(R (R Z5773 u42 42) u106 106),Z1501,Z1501⟩,⟨(R u113 Z2531 113),Z6311,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3214,Z6891,Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u127 Z3250 127),Z6944,Z35⟩,⟨(R u79 Z755 79),Z5087,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1521,(R (R Z5840 u42 42) u106 106),Z1521,Z1521⟩,⟨(R u113 Z2574 113),Z6404,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3420,(R Z7096 u94 94),(R u65 Z226 65)⟩,⟨(R Z1071 u81 81),(R (R Z5233 u20 20) u84 84),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u104 Z1856 104),Z6014,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2764,Z6534,Z2764,Z2764⟩⟩,⟨⟨(R u104 Z392 104),Z3641,Z7254,(R u104 Z392 104)⟩,⟨(R Z1259 u17 17),Z5369,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u104 Z2074 104),Z6110,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u49 Z2926 49),Z6692,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z630 15),Z3841,Z7683,(R u15 Z630 15)⟩,⟨Z1376,(R (R Z5634 u42 42) u106 106),Z1376,Z1376⟩,⟨Z2352,Z6219,Z2352,Z2352⟩,⟨Z3110,Z6814,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 Z3266 63),Z6980,(R u65 Z67 65)⟩,⟨(R u79 Z793 79),Z5137,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1628 u24 24),Z5860,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),Z6440,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3493,(R Z7118 u94 94),(R Z273 u38 38)⟩,⟨(R u88 Z1105 88),(R (R Z5258 u20 20) u84 84),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z1923 u97 97),Z6035,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u102 Z2796 102),Z6563,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3688,(R Z7412 u94 94),(R u65 Z434 65)⟩,⟨Z1290,Z5411,Z1290,Z1290⟩,⟨(R Z2135 u97 97),Z6134,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2965,Z6713,Z2965,Z2965⟩⟩,⟨⟨Z678,Z3881,(R Z7720 u94 94),Z678⟩,⟨(R Z1416 u20 20),(R (R Z5689 u42 42) u106 106),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u102 Z2389 102),Z6248,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3152 127),(R Z6833 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3300 127),Z7015,(R u65 Z116 65)⟩,⟨Z917,(R (R Z5173 u42 42) u106 106),Z917,Z917⟩,⟨Z1783,Z5956,Z1783,Z1783⟩,⟨Z2681,Z6479,Z2681,Z2681⟩⟩,⟨⟨(R u102 Z293 102),Z3540,Z7142,(R u102 Z293 102)⟩,⟨(R u88 Z1156 88),(R (R (R (R Z5292 u20 20) u42 42) u84 84) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u102 Z1967 102),(R Z6059 u94 94),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2847 127),Z6594,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z484 u42 42),Z3747,Z7484,(R Z484 u42 42)⟩,⟨Z1306,Z5522,Z1306,Z1306⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6163,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R Z3012 u106 106),Z6736,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z704,(R (R Z4819 u42 42) u106 106),Z7766,Z704⟩,⟨Z1465,(R (R Z5737 u42 42) u106 106),Z1465,Z1465⟩,⟨(R Z2503 u108 108),Z6283,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3192,Z6878,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3359,Z7055,(R Z190 u84 84)⟩,⟨Z1023,(R (R Z5206 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u44 Z1820 44),Z5984,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2718 49),(R Z6504 u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3596,Z7200,(R u79 Z341 79)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5316,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2029,Z6088,Z2029,Z2029⟩,⟨(R u88 Z2892 88),Z6624,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z555 79),Z3795,Z7611,(R u79 Z555 79)⟩,⟨(R Z1339 u94 94),(R (R Z5567 u42 42) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2319,(R Z6190 u94 94),Z2319,Z2319⟩,⟨(R u127 Z3061 127),Z6761,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5065 u20 20) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1505,Z5779,Z1505,Z1505⟩,⟨(R u49 Z2542 49),Z6316,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3224,Z6899,Z3224,Z3224⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3229 u94 94),Z6907,(R u1 Z8 1)⟩,⟨(R u79 Z744 79),(R (R Z5072 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1510,(R (R Z5818 u42 42) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z6334,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3380,Z7067,(R u1 Z195 1)⟩,⟨(R Z1046 u17 17),(R (R Z5212 u20 20) u84 84),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1828,Z5990,Z1828,Z1828⟩,⟨(R u113 Z2733 113),(R Z6520 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z353,Z3615,Z7224,Z353⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5340,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u104 Z2062 104),Z6095,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u88 Z2900 88),Z6660,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z3811,Z7631,(R u44 (R u12 Z574 12) 44)⟩,⟨Z1349,Z5577,Z1349,Z1349⟩,⟨Z2338,Z6196,Z2338,Z2338⟩,⟨(R u44 Z3079 44),Z6769,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3255 127),Z6963,(R u1 Z40 1)⟩,⟨(R u15 Z762 15),(R (R Z5108 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5845 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),Z6411,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3456,Z7104,(R u65 Z239 65)⟩,⟨Z1081,(R (R Z5239 u20 20) u84 84),Z1081,Z1081⟩,⟨Z1871,Z6020,Z1871,Z1871⟩,⟨(R Z2777 u38 38),Z6540,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3649,Z7290,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1267,(R (R Z5390 u42 42) u106 106),Z1267,Z1267⟩,⟨Z2102,Z6121,Z2102,Z2102⟩,⟨Z2935,Z6699,Z2935,Z2935⟩⟩,⟨⟨(R u79 Z647 79),Z3849,(R Z7689 u94 94),(R u79 Z647 79)⟩,⟨Z1393,Z5655,Z1393,Z1393⟩,⟨(R Z2371 u42 42),Z6226,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R Z3120 u108 108),Z6819,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨Z87,(R u63 Z3272 63),(R Z6989 u94 94),Z87⟩,⟨(R (R Z886 u17 17) u20 20),Z5146,(R (R Z886 u17 17) u20 20),(R (R Z886 u17 17) u20 20)⟩,⟨(R u88 Z1650 88),Z5879,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2647,(R Z6450 u94 94),Z2647,Z2647⟩⟩,⟨⟨(R u102 Z282 102),Z3501,(R Z7125 u94 94),(R u102 Z282 102)⟩,⟨(R u88 Z1114 88),(R (R Z5266 u20 20) u84 84),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u102 Z1955 102),Z6042,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2806,Z6570,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z447 65),Z3725,(R Z7434 u94 94),(R u65 Z447 65)⟩,⟨Z1295,(R (R Z5424 u42 42) u106 106),Z1295,Z1295⟩,⟨(R u44 Z2198 44),Z6140,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2988 u42 42),(R Z6720 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z686,(R (R Z4761 u42 42) u106 106),(R Z7731 u94 94),Z686⟩,⟨(R (R Z1441 u76 76) u84 84),Z5704,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6256,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3164 127),Z6839,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3320,Z7035,(R u65 Z128 65)⟩,⟨(R (R Z939 u17 17) u20 20),Z5192,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R Z1791 u33 33),Z5963,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2695 u84 84),Z6486,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z309 15),Z3559,Z7151,(R u15 Z309 15)⟩,⟨(R u88 Z1165 88),(R (R (R (R Z5297 u20 20) u42 42) u84 84) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1977,Z6066,Z1977,Z1977⟩,⟨Z2859,Z6600,Z2859,Z2859⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3761,(R Z7580 u94 94),(R (R Z508 u76 76) u106 106)⟩,⟨Z1318,(R (R Z5535 u42 42) u106 106),Z1318,Z1318⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6168,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R Z3017 u106 106),Z6742,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z715,Z4879,Z7795,Z715⟩,⟨Z1492,Z5763,Z1492,Z1492⟩,⟨(R u49 Z2515 49),Z6292,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3197,Z6883,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3237 63),Z6916,(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z5077,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1514,(R (R Z5822 u42 42) u106 106),Z1514,Z1514⟩,⟨(R u49 Z2551 49),Z6340,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3397,Z7072,(R u1 Z206 1)⟩,⟨Z1052,(R (R Z5223 u20 20) u84 84),Z1052,Z1052⟩,⟨(R u44 Z1838 44),Z5995,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2744 113),(R Z6525 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3619,Z7237,(R (R Z377 u24 24) u40 40)⟩,⟨Z1242,Z5352,Z1242,Z1242⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6100,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6666,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z3817,(R Z7637 u94 94),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1362,Z5597,Z1362,Z1362⟩,⟨Z2342,Z6202,Z2342,Z2342⟩,⟨(R u44 Z3087 44),Z6784,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3259 127),Z6970,(R u1 Z44 1)⟩,⟨(R u15 Z766 15),Z5126,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5849 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2609 49),Z6416,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z255,Z3463,Z7108,Z255⟩,⟨Z1085,(R (R Z5246 u20 20) u84 84),Z1085,Z1085⟩,⟨(R (R Z1894 u33 33) u38 38),Z6026,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u102 Z2787 102),Z6554,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3665,Z7331,(R u1 Z414 1)⟩,⟨(R Z1282 u81 81),(R (R Z5398 u42 42) u106 106),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z6125 u94 94),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u113 Z2947 113),Z6704,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z658 79),Z3868,(R Z7696 u94 94),(R u79 Z658 79)⟩,⟨Z1398,Z5662,Z1398,Z1398⟩,⟨(R u102 Z2376 102),Z6231,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3124,Z6825,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3292 127),Z6993,(R u1 Z92 1)⟩,⟨Z907,Z5152,Z907,Z907⟩,⟨(R (R (R Z1734 u33 33) u38 38) u42 42),Z5918,(R (R (R Z1734 u33 33) u38 38) u42 42),(R (R (R Z1734 u33 33) u38 38) u42 42)⟩,⟨Z2668,Z6456,Z2668,Z2668⟩⟩,⟨⟨(R u102 Z286 102),Z3517,Z7129,(R u102 Z286 102)⟩,⟨(R Z1127 u94 94),(R (R Z5273 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u102 Z1960 102),Z6051,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2815 63),Z6580,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z455,Z3737,Z7444,Z455⟩,⟨Z1299,(R (R Z5490 u42 42) u106 106),Z1299,Z1299⟩,⟨(R Z2236 u108 108),Z6154,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2992,Z6728,Z2992,Z2992⟩⟩,⟨⟨Z691,(R (R Z4773 u20 20) u84 84),Z7740,Z691⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5725 u42 42) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6264,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3177,Z6846,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z141,Z3326,(R Z7042 u94 94),Z141⟩,⟨Z961,(R (R Z5196 u20 20) u84 84),Z961,Z961⟩,⟨Z1811,Z5970,Z1811,Z1811⟩,⟨(R Z2699 u84 84),(R Z6494 u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u15 Z318 15),Z3577,Z7170,(R u15 Z318 15)⟩,⟨(R u88 Z1211 88),(R (R Z5307 u20 20) u84 84),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2001 u40 40),Z6071,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6615,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3767,(R Z7587 u94 94),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1328,(R (R Z5544 u42 42) u106 106),Z1328,Z1328⟩,⟨Z2300,Z6175,Z2300,Z2300⟩,⟨(R u63 Z3037 63),Z6747,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4888 u42 42) u106 106),Z7817,(R Z721 u94 94)⟩,⟨(R Z1496 u94 94),(R (R Z5769 u42 42) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2526 113),(R Z6306 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3208,Z6888,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3247 63),(R Z6935 u94 94),(R u65 Z25 65)⟩,⟨(R u79 Z752 79),Z5083,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1518,Z5829,Z1518,Z1518⟩,⟨(R u113 Z2571 113),Z6347,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3415,Z7079,(R u1 Z213 1)⟩,⟨Z1063,(R (R Z5229 u20 20) u84 84),Z1063,Z1063⟩,⟨(R u104 Z1850 104),Z6000,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2755,(R Z6530 u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u104 Z386 104),Z3635,(R Z7246 u94 94),(R u104 Z386 104)⟩,⟨Z1254,Z5361,Z1254,Z1254⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6106,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u49 Z2917 49),Z6672,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z619 15),Z3830,(R Z7642 u94 94),(R u15 Z619 15)⟩,⟨Z1370,(R (R Z5625 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2347,Z6211,Z2347,Z2347⟩,⟨Z3101,Z6806,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3263 127),Z6976,(R u65 Z64 65)⟩,⟨(R u79 Z787 79),(R (R Z5131 u42 42) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1606,Z5853,Z1606,Z1606⟩,⟨(R u113 Z2623 113),Z6434,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3488,Z7115,(R Z269 u38 38)⟩,⟨Z1095,(R (R Z5254 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u102 Z1905 102),Z6031,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2793 102),Z6559,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z424 1),Z3680,Z7361,(R u1 Z424 1)⟩,⟨(R Z1287 u81 81),Z5404,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6130,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u113 Z2956 113),Z6710,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z671,Z3878,(R Z7709 u94 94),Z671⟩,⟨(R u12 Z1406 12),Z5683,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u102 Z2383 102),Z6242,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3137 63),(R Z6829 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3296 127),Z7000,(R u1 Z103 1)⟩,⟨(R (R Z913 u81 81) u84 84),Z5168,(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,⟨(R (R Z1762 u97 97) u106 106),Z5950,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R Z2672 u20 20),Z6464,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z290,Z3525,Z7135,Z290⟩,⟨(R Z1151 u24 24),(R (R (R (R Z5285 u20 20) u42 42) u84 84) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6055,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2840 127),Z6590,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z465,Z3742,Z7452,Z465⟩,⟨Z1303,Z5519,Z1303,Z1303⟩,⟨Z2241,Z6159,Z2241,Z2241⟩,⟨Z3004,Z6732,Z3004,Z3004⟩⟩,⟨⟨Z696,(R (R Z4782 u20 20) u84 84),Z7763,Z696⟩,⟨Z1454,(R (R Z5733 u42 42) u106 106),Z1454,Z1454⟩,⟨Z2454,Z6279,Z2454,Z2454⟩,⟨Z3188,Z6855,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z174,Z3352,Z7050,Z174⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5202 u20 20) u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1815 u97 97),Z5981,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2712 49),(R Z6499 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3591,(R Z7191 u94 94),(R u79 Z334 79)⟩,⟨(R u88 Z1222 88),Z5313,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u104 Z2009 104),Z6080,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2886,Z6620,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z531 15),Z3774,Z7595,(R u15 Z531 15)⟩,⟨(R Z1335 u94 94),(R (R Z5559 u42 42) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2312,Z6186,Z2312,Z2312⟩,⟨(R u127 Z3051 127),(R Z6753 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5061 u20 20) u84 84),Z7851,(R u15 Z728 15)⟩,⟨Z1502,Z5774,Z1502,Z1502⟩,⟨(R u113 Z2534 113),Z6312,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3215,Z6893,Z3215,Z3215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u127 Z3251 127),Z6945,(R u1 Z36 1)⟩,⟨(R u79 Z757 79),Z5102,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1522,(R (R Z5841 u42 42) u106 106),Z1522,Z1522⟩,⟨(R u113 Z2575 113),(R Z6406 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3446,Z7097,(R u65 Z227 65)⟩,⟨(R Z1072 u81 81),(R (R Z5234 u20 20) u84 84),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u104 Z1857 104),Z6015,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2768,Z6535,Z2768,Z2768⟩⟩,⟨⟨(R u88 Z393 88),Z3642,Z7256,(R u88 Z393 88)⟩,⟨(R Z1260 u17 17),Z5371,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u104 Z2081 104),Z6112,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u49 Z2927 49),Z6694,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z634 15),Z3842,Z7684,(R u15 Z634 15)⟩,⟨Z1388,(R (R Z5636 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2358,Z6220,Z2358,Z2358⟩,⟨Z3112,Z6815,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3267 63),Z6981,(R u65 Z68 65)⟩,⟨(R u79 Z794 79),Z5138,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1629,Z5865,Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z6442,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z275,Z3495,(R Z7119 u94 94),Z275⟩,⟨(R u88 Z1106 88),(R (R Z5260 u20 20) u84 84),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6036,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2797,Z6564,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z437 65),Z3697,Z7413,(R u65 Z437 65)⟩,⟨Z1291,Z5413,Z1291,Z1291⟩,⟨Z2189,Z6135,Z2189,Z2189⟩,⟨Z2972,Z6714,Z2972,Z2972⟩⟩,⟨⟨Z682,Z3884,(R Z7727 u94 94),Z682⟩,⟨Z1421,(R (R Z5692 u42 42) u106 106),Z1421,Z1421⟩,⟨Z2390,(R Z6250 u94 94),Z2390,Z2390⟩,⟨(R u127 Z3153 127),(R Z6835 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3316,Z7031,(R u65 Z117 65)⟩,⟨Z934,(R (R Z5174 u42 42) u106 106),Z934,Z934⟩,⟨(R Z1786 u33 33),Z5958,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2684,Z6480,Z2684,Z2684⟩⟩,⟨⟨Z294,Z3542,Z7143,Z294⟩,⟨(R u88 Z1158 88),(R (R (R (R Z5293 u20 20) u42 42) u84 84) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u102 Z1968 102),(R Z6060 u94 94),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2849 127),Z6595,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z491,Z3749,Z7485,Z491⟩,⟨Z1307,(R (R Z5525 u42 42) u106 106),Z1307,Z1307⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6164,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3013,(R Z6737 u94 94),Z3013,Z3013⟩⟩,⟨⟨Z706,Z4822,Z7767,Z706⟩,⟨Z1470,Z5743,Z1470,Z1470⟩,⟨(R u49 Z2509 49),Z6286,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3193,Z6879,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3372,Z7056,(R (R Z191 u76 76) u84 84)⟩,⟨Z1025,(R (R Z5207 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1821,(R Z5985 u94 94),Z1821,Z1821⟩,⟨(R u49 Z2719 49),(R Z6510 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3602,Z7215,(R u79 Z343 79)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5327,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6090,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6626,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z556 79),Z3797,Z7627,(R u79 Z556 79)⟩,⟨(R Z1340 u94 94),(R (R Z5568 u42 42) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2326,(R Z6191 u94 94),Z2326,Z2326⟩,⟨(R u127 Z3062 127),Z6762,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R (R Z5066 u20 20) u42 42) u84 84) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1506,Z5784,Z1506,Z1506⟩,⟨(R u49 Z2543 49),Z6318,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3225 u94 94),Z6900,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41469 ok41469)
