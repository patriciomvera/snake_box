import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s33164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113262784528400) (lf 8560054953404329705510) (lf 57349)) (node (lf 129753983303844) (lf 119853210615824) (lf 129753983303844) (lf 129753983303844)) (node (lf 64327135043605) (lf 1135001672419639340) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 8117369107938839773192) (lf 16712130791) (lf 16712130791))) (node (node (lf 900812293645844612) (lf 900812295390167080) (lf 120952453562416) (lf 900812293645844612)) (node (lf 94902964506261946789871642) (lf 116553870311448) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718491165) (lf 7822347338732888768584) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023663) (lf 8707628891700623392780) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 107214866743354) (lf 114361155321906) (lf 3691192343)) (node (lf 1646665) (lf 1116994970222805020) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1044912086343999500) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 8560027921910960783380) (lf 3375413) (lf 3375413))) (node (node (lf 8486285992611741450374) (lf 138546786828304) (lf 127556637229126) (lf 8486285992611741450374)) (node (lf 51132458639373) (lf 9298059825442386935848) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135037413930598572) (lf 5460866824533992112136) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3244381) (lf 747687702123823140) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1597579) (lf 107213926793240) (lf 1044926379994873894) (lf 1597579)) (node (lf 15973343398) (lf 138546786828312) (lf 15973343398) (lf 15973343398)) (node (lf 1098995421161226388) (lf 7822347324439237607470) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775554793) (lf 8117504215927661133832) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 24740957921293) (lf 783720904101576748) (lf 13288128560) (lf 24740957921293)) (node (lf 68723570860061) (lf 136347495694360) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585337444088922204) (lf 963886874261880908) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3326217) (lf 9002812825677532119052) (lf 3326217) (lf 3326217))) (node (node (lf 51129237069837) (lf 138551552344140) (lf 936859778536783932) (lf 51129237069837)) (node (lf 110514274869385) (lf 116554675683356) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500754985) (lf 990882084351082532) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195205) (lf 1044916484390125588) (lf 3195205) (lf 3195205))) (node (node (lf 128104447402149) (lf 837764092583575568) (lf 115462680232016) (lf 128104447402149)) (node (lf 130855844044998) (lf 981877084186689576) (lf 130855844044998) (lf 130855844044998)) (node (lf 130857723298000) (lf 666607514862911496) (lf 130857723298000) (lf 130857723298000)) (node (lf 3228009) (lf 936838887815643172) (lf 3228009) (lf 3228009)))) (node (node (node (lf 10000343173) (lf 13087014936) (lf 9003056034351061729318) (lf 10000343173)) (node (lf 1089971177395601554) (lf 927836086473162776) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357961242) (lf 900819987475267638) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 666609714691473420) (lf 16846250171) (lf 16846250171))) (node (node (lf 26939175854089) (lf 94564442988588) (lf 14093533232) (lf 26939175854089)) (node (lf 1728707) (lf 783720896249823260) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 9298276019115222040654) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 108861046964236) (lf 3375389) (lf 3375389))) (node (node (lf 303139) (lf 119859854442586) (lf 1098999263142838332) (lf 303139)) (node (lf 58829174317131) (lf 7600833269868454576168) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712016041) (lf 111057050353724) (lf 16712016041) (lf 16712016041)) (node (lf 3260747) (lf 7674728321559367811092) (lf 3260747) (lf 3260747))) (node (node (lf 102815948431499) (lf 1116988373152940048) (lf 134156257230956) (lf 102815948431499)) (node (lf 12396644407632502259728) (lf 7379517379178834346028) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16309182643) (lf 90169080578056) (lf 16309182643) (lf 16309182643)) (node (lf 3449251) (lf 891802890870947876) (lf 3449251) (lf 3449251)))) (node (node (node (lf 108862792335495) (lf 13086851100) (lf 8560172049193664806954) (lf 108862792335495)) (node (lf 1499191) (lf 100060658843672) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 1116994970222952506) (lf 53332555816989) (lf 53332555816989)) (node (lf 1139548161054703836) (lf 8560027917512914272268) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1220629) (lf 1116988376039227438) (lf 990889780730888242) (lf 1220629)) (node (lf 43435608825863) (lf 95663954444316) (lf 43435608825863) (lf 43435608825863)) (node (lf 7315693637) (lf 945830694914506760) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 129751768203276) (lf 3326245) (lf 3326245))) (node (node (lf 774711505958748292) (lf 119852807421968) (lf 8117513256112264724548) (lf 774711505958748292)) (node (lf 51132727140427) (lf 819747496258879528) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846250155) (lf 945866978798223434) (lf 16846250155) (lf 16846250155)) (node (lf 3227987) (lf 8117504222524730900500) (lf 3227987) (lf 3227987))) (node (node (lf 59926403964941) (lf 1135017065582231568) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361377491) (lf 94564443062316) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028053) (lf 9002758780282980319240) (lf 139104933028053) (lf 139104933028053)) (node (lf 10938941456) (lf 8707773020082839044132) (lf 10938941456) (lf 10938941456))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939531280) (lf 882796790993518630) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 1135043453861691408) (lf 1433647) (lf 1433647)) (node (lf 134705007206611) (lf 9150404811357684154414) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880247) (lf 9127297032) (lf 16577880247) (lf 16577880247))) (node (node (lf 2885787659) (lf 107213658619944) (lf 891820483057057840) (lf 2885787659)) (node (lf 94905178124557991190806554) (lf 954876376337989656) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103053766869) (lf 9150539933640156676168) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034785) (lf 891789696731316236) (lf 8658034785) (lf 8658034785))) (node (node (lf 1261021641035644936) (lf 109964249628744) (lf 127555295051826) (lf 1261021641035644936)) (node (lf 57729796874311) (lf 1117002666804314140) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 882786897200971796) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 8560036929110215540756) (lf 3359031) (lf 3359031))) (node (node (lf 26940786663461) (lf 837761893560287248) (lf 114362765934666) (lf 26940786663461)) (node (lf 100344827939109294114897932) (lf 92365419806760) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958119) (lf 630578717843881992) (lf 1958119) (lf 1958119)) (node (lf 3408225) (lf 8117315080136474017828) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 107214597963800) (lf 8560172046994641551398) (lf 1089541)) (node (lf 26941189333009) (lf 837761893560287256) (lf 26941189333009) (lf 26941189333009)) (node (lf 12618104422856248672278) (lf 7896161322331974303790) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905708437736) (lf 115457848393736) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 81000834017446539126980612) (lf 837764099630121004) (lf 936859778536783920) (lf 81000834017446539126980612)) (node (lf 68723570745373) (lf 783718697226534940) (lf 68723570745373) (lf 68723570745373)) (node (lf 876645) (lf 1135023662652096588) (lf 876645) (lf 876645)) (node (lf 3375377) (lf 9395732492) (lf 3375377) (lf 3375377))) (node (node (lf 51131384569869) (lf 1117005970372755534) (lf 1062960569982206012) (lf 51131384569869)) (node (lf 128107132035269) (lf 1117010363385823260) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 11409285162) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342661) (lf 7305712375291212873748) (lf 3342661) (lf 3342661))) (node (node (lf 11342749833) (lf 954857684640038928) (lf 134154378182736) (lf 11342749833)) (node (lf 53331750412365) (lf 9298275998224501112872) (lf 53331750412365) (lf 53331750412365)) (node (lf 15839592656) (lf 81372987424776) (lf 15839592656) (lf 15839592656)) (node (lf 3195245) (lf 1062939679261065252) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11074117765) (lf 138546787147800) (lf 990885382684278826) (lf 11074117765)) (node (lf 4094058517) (lf 94564442800152) (lf 4094058517) (lf 4094058517)) (node (lf 138003542139091) (lf 1116992771199696950) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366109) (lf 81373255860236) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 44533509398537) (lf 1135001675037114412) (lf 15570108464) (lf 44533509398537)) (node (lf 97926090784102505085681668) (lf 94563100622876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 1135023662652194900) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 8117477196528920117260) (lf 3490077) (lf 3490077))) (node (node (lf 1351843) (lf 138549404860512) (lf 8117459212916736180292) (lf 1351843)) (node (lf 99740291179273090748661770) (lf 774711501327269928) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 120952655151164) (lf 1925227) (lf 1925227)) (node (lf 3359055) (lf 8707745989688981749780) (lf 3359055) (lf 3359055))) (node (node (lf 8633859947400709554314) (lf 954863182198259728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033618231379) (lf 9150404810258172526636) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389566579) (lf 9002749773083725561864) (lf 8389566579) (lf 8389566579)) (node (lf 3219847) (lf 1044925280483246116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271621) (lf 6442737692) (lf 129753781469226) (lf 13745036271621)) (node (lf 11437512784544503480342) (lf 102259682131992) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 68725718605901) (lf 963872581281824826) (lf 68725718605901) (lf 68725718605901)) (node (lf 139104597410012) (lf 747674507984289804) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1677893637) (lf 878304194132918326) (lf 8117450195821876772914) (lf 1677893637)) (node (lf 98531217821732469624815622) (lf 900819985864507420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1062924286098661384) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 9003001976861882023948) (lf 3326247) (lf 3326247))) (node (node (lf 1026915284114751620) (lf 92361661317136) (lf 129755526299716) (lf 1026915284114751620)) (node (lf 59928551710789) (lf 7822257249148155150376) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 1062960569982378058) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391829) (lf 9002956945263654748180) (lf 3391829) (lf 3391829))) (node (node (lf 33538393350157) (lf 119852807847952) (lf 33538393350157) (lf 33538393350157)) (node (lf 8929206032956583854226) (lf 927836087681400876) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863588) (lf 8707628889501600137224) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 92369915805712) (lf 120957285662756) (lf 92369915805712) (lf 92369915805712))))) (node (node (node (node (lf 1335429) (lf 138549404860432) (lf 945847186716229670) (lf 1335429)) (node (lf 25841409253391) (lf 100059182235672) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319253) (lf 7822320302841473335342) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150697582724241866934) (lf 1098953083654209544) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11476770955) (lf 92369916264488) (lf 13153894448) (lf 11476770955)) (node (lf 16778748082) (lf 963886874261880856) (lf 16778748082) (lf 16778748082)) (node (lf 138553297944788) (lf 1117002666804510792) (lf 138553297944788) (lf 138553297944788)) (node (lf 3227907) (lf 990868890009862156) (lf 3227907) (lf 3227907))) (node (node (lf 153933305774088) (lf 109964249792584) (lf 9003001997752602951730) (lf 153933305774088)) (node (lf 44535120437257) (lf 117653516156956) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 990873288258060308) (lf 15638257831) (lf 15638257831)) (node (lf 3522871) (lf 8117333085738890510356) (lf 3522871) (lf 3522871))) (node (node (lf 57727649128487) (lf 954855485616750608) (lf 8117513259410799607882) (lf 57727649128487)) (node (lf 100949364644900102929432590) (lf 927833888658145320) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 7674476113383164837896) (lf 16040943791) (lf 16040943791)) (node (lf 3514795) (lf 765702100633337892) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 10939367448) (lf 114360350015526) (lf 4630585349)) (node (lf 1369121227708629008) (lf 92365419511832) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14430126278) (lf 963865984212058158) (lf 14430126278) (lf 14430126278)) (node (lf 8255135803) (lf 134149546344456) (lf 8255135803) (lf 8255135803))) (node (node (lf 94567463469188) (lf 94568939356204) (lf 1044946171204288560) (lf 94567463469188)) (node (lf 1597507) (lf 92364077334556) (lf 1597507) (lf 1597507)) (node (lf 942115) (lf 136347495694412) (lf 942115) (lf 942115)) (node (lf 3490065) (lf 1098955282677465100) (lf 3490065) (lf 3490065))) (node (node (lf 10478164998020038606860) (lf 116561319559252) (lf 14093533244) (lf 10478164998020038606860)) (node (lf 1044949476249747652) (lf 136347495694364) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257865) (lf 111057050353712) (lf 15638257865) (lf 15638257865)) (node (lf 3260743) (lf 8117369114535909539860) (lf 3260743) (lf 3260743))) (node (node (lf 1044928033423917192) (lf 1116987273641295888) (lf 134154512400466) (lf 1044928033423917192)) (node (lf 53331750412305) (lf 783720898263105580) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 9002677715489687502856) (lf 16577896691) (lf 16577896691)) (node (lf 3342701) (lf 7305712384087305895972) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13221798021) (lf 94568939094044) (lf 801734196187250730) (lf 13221798021)) (node (lf 7852154901) (lf 837765192095219736) (lf 7852154901) (lf 7852154901)) (node (lf 120960977617098) (lf 981884780768084022) (lf 120960977617098) (lf 120960977617098)) (node (lf 114852675792889672658419804) (lf 9002677717688710758412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10035389090457605734408) (lf 107214061273134) (lf 1062970465587003440) (lf 10035389090457605734408)) (node (lf 117111478853765) (lf 981879282806915100) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 1117012562409160794) (lf 1597603) (lf 1597603)) (node (lf 3440927) (lf 114358605185036) (lf 3440927) (lf 3440927))) (node (node (lf 1351717) (lf 92361661284368) (lf 8560199085085080240196) (lf 1351717)) (node (lf 120410416439435) (lf 783718699239850024) (lf 120410416439435) (lf 120410416439435)) (node (lf 7181262891) (lf 13154115652) (lf 7181262891) (lf 7181262891)) (node (lf 3490127) (lf 9002902902068126203924) (lf 3490127) (lf 3490127))) (node (node (lf 26941055131685) (lf 102261024309264) (lf 26941055131685) (lf 26941055131685)) (node (lf 102158438002440724053245970) (lf 900814488574951468) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121131093) (lf 747672308961034248) (lf 8121131093) (lf 8121131093)) (node (lf 3506557) (lf 8117450188125295378468) (lf 3506557) (lf 3506557)))) (node (node (node (lf 40134926082057) (lf 136352529055772) (lf 882803388063301680) (lf 40134926082057)) (node (lf 135252212596902) (lf 1135009369000722456) (lf 135252212596902) (lf 135252212596902)) (node (lf 68725987057749) (lf 9298276008120105762874) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056863) (lf 8707610877302113878028) (lf 1056863) (lf 1056863))) (node (node (lf 10000416900) (lf 981891933365026870) (lf 8117459203021131530290) (lf 10000416900)) (node (lf 113812943986823) (lf 963870381587218460) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638241445) (lf 76972189679628) (lf 15638241445) (lf 15638241445)) (node (lf 3326251) (lf 738671705970737172) (lf 3326251) (lf 3326251))) (node (node (lf 88859811120682653817520134) (lf 102258473926672) (lf 9003002007648207601732) (lf 88859811120682653817520134)) (node (lf 59928551710733) (lf 9297996775047603634216) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788191944845393964) (lf 1044950569250971730) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3424599) (lf 134150351650836) (lf 3424599) (lf 3424599))) (node (node (lf 59926403915789) (lf 954876376337989648) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045651) (lf 9150539918246993887276) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982748884) (lf 936823494652854280) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 95668450738192) (lf 8560280132286187012132) (lf 95668450738192) (lf 95668450738192))))) (node (node (node (node (lf 1335431) (lf 107213658325016) (lf 1098969576328527910) (lf 1335431)) (node (lf 131403384971431) (lf 113254932381720) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470204565) (lf 981880382318805038) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693423836756623476) (lf 8560172030501967134728) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 15944059559947) (lf 1116985074618228776) (lf 1098986069003108400) (lf 15944059559947)) (node (lf 4094124061) (lf 1135023662652096536) (lf 4094124061) (lf 4094124061)) (node (lf 778327) (lf 981897974504865868) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 801717703512834060) (lf 3350935) (lf 3350935))) (node (node (lf 6107144219) (lf 119859854393420) (lf 13153894460) (lf 6107144219)) (node (lf 12101532530700077023240) (lf 138546787221532) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577781927) (lf 909817291058266148) (lf 16577781927) (lf 16577781927)) (node (lf 3522875) (lf 882786895388868628) (lf 3522875) (lf 3522875))) (node (node (lf 57727112224777) (lf 1116985074618007568) (lf 134153975529546) (lf 57727112224777)) (node (lf 131405532717255) (lf 9150539916047970631720) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040960233) (lf 8707493781512778776584) (lf 16040960233) (lf 16040960233)) (node (lf 3309923) (lf 90163980402724) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2483200005) (lf 116561319460888) (lf 129753513033766) (lf 2483200005)) (node (lf 133603213631667) (lf 819749693805658136) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 9298276001523035996206) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 9003056017858387312648) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154255887) (lf 963864889196724268) (lf 990906273405468720) (lf 3154255887)) (node (lf 680003) (lf 981877083783626780) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 963883576398102606) (lf 1990885) (lf 1990885)) (node (lf 3473689) (lf 8117450174931155845132) (lf 3473689) (lf 3473689))) (node (node (lf 778267) (lf 117658683703382) (lf 15838576700) (lf 778267)) (node (lf 1044949476249747592) (lf 6715389554328785485864) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638241481) (lf 120952655151152) (lf 15638241481) (lf 15638241481)) (node (lf 3457353) (lf 9932603412) (lf 3457353) (lf 3457353))) (node (node (lf 90068884532266470469812234) (lf 900815587817930768) (lf 129757136912476) (lf 90068884532266470469812234)) (node (lf 53331750363153) (lf 8043564137036567134252) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880275) (lf 6567779555349635563528) (lf 16577880275) (lf 16577880275)) (node (lf 3252619) (lf 8117369123332002562084) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 107214597963804) (lf 1044928579018129450) (lf 4765048839)) (node (lf 7852040213) (lf 95663954444312) (lf 7852040213) (lf 7852040213)) (node (lf 1810525) (lf 900822186498523194) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 7453223273088327909388) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013707411) (lf 954870335063883822) (lf 1099008059235991600) (lf 12013707411)) (node (lf 8412670170696942895236) (lf 819750793317302300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 666607518017028104) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 9002947933666353479692) (lf 3178789) (lf 3178789))) (node (node (lf 88255274378863047984037892) (lf 102258473893904) (lf 8117504248913009967172) (lf 88255274378863047984037892)) (node (lf 1053955576127045770) (lf 783718700582027304) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726059) (lf 909835982755938374) (lf 15906726059) (lf 15906726059)) (node (lf 3260753) (lf 8560199058696801173524) (lf 3260753) (lf 3260753))) (node (node (lf 33538124898341) (lf 954873077803057168) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092925651) (lf 927836086473424940) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028083) (lf 91268592222216) (lf 139104933028083) (lf 139104933028083)) (node (lf 3408255) (lf 108862657576996) (lf 3408255) (lf 3408255)))) (node (node (node (lf 110512261111941) (lf 878296496611885096) (lf 107756703416368) (lf 110512261111941)) (node (lf 2039977) (lf 109957605818392) (lf 2039977) (lf 2039977)) (node (lf 68725987057693) (lf 981894675969966152) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 7231889365801174908940) (lf 974943) (lf 974943))) (node (node (lf 116558232961156) (lf 900827140340645946) (lf 8117477217419641045042) (lf 116558232961156)) (node (lf 8486466157489772093634) (lf 1135007169977434140) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443547845) (lf 909804096918732812) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 7453223277486374420500) (lf 3506479) (lf 3506479))) (node (node (lf 100617059360903) (lf 116553869918224) (lf 8117477228414757322822) (lf 100617059360903)) (node (lf 59929625501773) (lf 7896107275837910876200) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906726061) (lf 15838576735) (lf 15906726061) (lf 15906726061)) (node (lf 3359067) (lf 8707908119275567382548) (lf 3359067) (lf 3359067))) (node (node (lf 130303739125925) (lf 116554675683344) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135158293) (lf 981879283209945132) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 1062924286098276360) (lf 8121147479) (lf 8121147479)) (node (lf 107214866432016) (lf 9003056033251550101540) (lf 107214866432016) (lf 107214866432016)))))) (node (node (node (node (node (lf 90117) (lf 116561319460880) (lf 8707628905994274553894) (lf 90117)) (node (lf 1062944631225090188) (lf 1135026961187029008) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308438262509879316) (lf 9298276000423524368428) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130775) (lf 8707664918298619166728) (lf 16712130775) (lf 16712130775))) (node (node (lf 109962438189190) (lf 900827139132686376) (lf 127550328635440) (lf 109962438189190)) (node (lf 94905178124558541550665770) (lf 6443073560) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 105181121531399715726983244) (lf 7896134315027861192776) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16779231470) (lf 9002776796880513089548) (lf 16779231470) (lf 16779231470))) (node (node (lf 5838675991) (lf 1116999922454822970) (lf 8117504239017405317170) (lf 5838675991)) (node (lf 44535120453701) (lf 109956263641116) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 1062926485121916940) (lf 7449944167) (lf 7449944167)) (node (lf 3391797) (lf 9002749779680795328532) (lf 3391797) (lf 3391797))) (node (node (lf 8486322021408760414342) (lf 774711497837576208) (lf 129755660517446) (lf 8486322021408760414342)) (node (lf 59928551661581) (lf 927833887450169384) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 6051162634893771505672) (lf 1957999) (lf 1957999)) (node (lf 3277149) (lf 7231871364596804927524) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1335443) (lf 95660598911000) (lf 1062940778772791334) (lf 1335443)) (node (lf 130853629149350) (lf 774711497837576216) (lf 130853629149350) (lf 130853629149350)) (node (lf 9003002017000365523092) (lf 927837187193028654) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130805) (lf 8560226073697495678984) (lf 16712130805) (lf 16712130805))) (node (node (lf 42333143965709) (lf 878297596391964716) (lf 990900775847247920) (lf 42333143965709)) (node (lf 4094009373) (lf 138546787385368) (lf 4094009373) (lf 4094009373)) (node (lf 12987084341976450695248) (lf 981901273039798348) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178765) (lf 882782497342455820) (lf 3178765) (lf 3178765))) (node (node (lf 33537050976269) (lf 963883583041880142) (lf 945866977925742652) (lf 33537050976269)) (node (lf 128107132035271) (lf 1117009263874179100) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 882796792805621798) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227973) (lf 1062930883168043028) (lf 3227973) (lf 3227973))) (node (node (lf 11342766217) (lf 900814488306286608) (lf 120960238452816) (lf 11342766217)) (node (lf 130855776895174) (lf 9150566937645734903848) (lf 130855776895174) (lf 130855776895174)) (node (lf 15973843176) (lf 6567707497755597504520) (lf 15973843176) (lf 15973843176)) (node (lf 3309929) (lf 11006246948) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074084997) (lf 136350381572120) (lf 93462515286058) (lf 11074084997)) (node (lf 1089973376418857106) (lf 954857684640038936) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357895706) (lf 9298059833138968330294) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 7231790286609372577804) (lf 16846119099) (lf 16846119099))) (node (node (lf 26939175837705) (lf 107213927219244) (lf 990907372917112880) (lf 26939175837705)) (node (lf 1613893) (lf 819749693805658140) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 963886874932985940) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 7674755338759085572108) (lf 3391773) (lf 3391773))) (node (node (lf 319523) (lf 1117012567442522202) (lf 1062977062656868412) (lf 319523)) (node (lf 43435877294091) (lf 7822194198753371848744) (lf 43435877294091) (lf 43435877294091)) (node (lf 15638012073) (lf 114355585286204) (lf 15638012073) (lf 15638012073)) (node (lf 3293515) (lf 7748515297854340235284) (lf 3293515) (lf 3293515))) (node (node (lf 129205167038635) (lf 1135002771930857488) (lf 8707908158857985982556) (lf 129205167038635)) (node (lf 14027448521) (lf 819749695282135084) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056519836713138) (lf 8117306057544056471560) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3473785) (lf 909817289648865316) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122313) (lf 113262784528412) (lf 8707746001783609655338) (lf 1122313)) (node (lf 11437260579116744491030) (lf 954863182198259736) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 51133398294605) (lf 1135009369000869946) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105000128748) (lf 9002749775282748817420) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1946329107) (lf 1116999921649516590) (lf 1098976173398392882) (lf 1946329107)) (node (lf 98531217821735768226848834) (lf 1116988373152940060) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693605) (lf 9127583752) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 134149814779916) (lf 3162407) (lf 3162407))) (node (node (lf 1026915284316102818) (lf 6442647568) (lf 9002956971651933814852) (lf 1026915284316102818)) (node (lf 59928820162635) (lf 9297978760649094119464) (lf 59928820162635) (lf 59928820162635)) (node (lf 15772246187) (lf 13556768842) (lf 15772246187) (lf 15772246187)) (node (lf 3277139) (lf 9002947938064399990804) (lf 3277139) (lf 3277139))) (node (node (lf 33538393350181) (lf 113254932774928) (lf 33538393350181) (lf 33538393350181)) (node (lf 120410953375891) (lf 1116987273641558060) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641205973) (lf 765686707470549000) (lf 136905641205973) (lf 136905641205973)) (node (lf 13086425104) (lf 114360215797796) (lf 13086425104) (lf 13086425104))))) (node (node (node (node (lf 1106053) (lf 13087014928) (lf 891803990382477350) (lf 1106053)) (node (lf 26941189349415) (lf 92361661317144) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330785941) (lf 9297978763947629002798) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 990866690986704904) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033271307) (lf 927848736896958504) (lf 909834881834975280) (lf 5033271307)) (node (lf 138001260109995) (lf 113256140750872) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297944788) (lf 9298113886230101524552) (lf 138553297944788) (lf 138553297944788)) (node (lf 3162371) (lf 909804095509233676) (lf 3162371) (lf 3162371))) (node (node (lf 1261021641035644936) (lf 927851487487967304) (lf 129754318340146) (lf 1261021641035644936)) (node (lf 44535120453641) (lf 1135017065582231580) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 909808494965243924) (lf 16040927463) (lf 16040927463)) (node (lf 3408183) (lf 765693303735009300) (lf 3408183) (lf 3408183))) (node (node (lf 22542605918217) (lf 900812289282998288) (lf 8117504252211544850506) (lf 22542605918217)) (node (lf 1695823) (lf 1116985074618302504) (lf 1695823) (lf 1695823)) (node (lf 1958095) (lf 6567671468958578475016) (lf 1958095) (lf 1958095)) (node (lf 3440993) (lf 8560036937906308562980) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 107214866432024) (lf 108862791794726) (lf 872488965)) (node (lf 26941055115281) (lf 900812289282998296) (lf 26941055115281) (lf 26941055115281)) (node (lf 12618104422856248573974) (lf 954858784957300782) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 120955406614536) (lf 2056315) (lf 2056315))) (node (node (lf 81000834017453136196747268) (lf 878304193461829676) (lf 945866977925742640) (lf 81000834017453136196747268)) (node (lf 516155) (lf 819747494782369820) (lf 516155) (lf 516155)) (node (lf 942181) (lf 117654187327564) (lf 942181) (lf 942181)) (node (lf 3408145) (lf 990868890009960460) (lf 3408145) (lf 3408145))) (node (node (lf 10478020865789331144716) (lf 1135020368882270286) (lf 1098989367538040892) (lf 10478020865789331144716)) (node (lf 114912455598217) (lf 119853210615836) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751456828358694338600) (lf 990885382885965866) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162439) (lf 7453286327881157722132) (lf 3162439) (lf 3162439))) (node (node (lf 15637749925) (lf 963864884028997648) (lf 8707854109065387671632) (lf 15637749925)) (node (lf 44535523155985) (lf 6715398563727063498796) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679251) (lf 8117233999950018412552) (lf 7852679251) (lf 7852679251)) (node (lf 3244397) (lf 1098968476816900132) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221601413) (lf 138551552344088) (lf 1044928579018031146) (lf 13221601413)) (node (lf 7852236851) (lf 1116987273641295896) (lf 7852236851) (lf 7852236851)) (node (lf 138003542139083) (lf 1135007169977614390) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 8117234002149041668108) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10035389073414974177288) (lf 1135014320024813612) (lf 15838576688) (lf 10035389073414974177288)) (node (lf 97926681079912863791333380) (lf 927836086473162780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 981902372954128470) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 8560199054298754662412) (lf 3522845) (lf 3522845))) (node (node (lf 1368227) (lf 138551552344160) (lf 7674755369545411149892) (lf 1368227)) (node (lf 99740291233316286277107722) (lf 9150359772062875484200) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742795) (lf 891820484734795844) (lf 7315742795) (lf 7315742795)) (node (lf 3408207) (lf 9002893894868871446548) (lf 3408207) (lf 3408207))) (node (node (lf 8633913990596238000266) (lf 100062001020944) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 63227757748243) (lf 9297978762848117375020) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867093) (lf 6272640657369000624136) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375485) (lf 1098968476816998436) (lf 3375485) (lf 3375485)))) (node (node (node (lf 22541666230281) (lf 10939531292) (lf 134151828045866) (lf 22541666230281)) (node (lf 12282388647) (lf 954865381221548056) (lf 12282388647) (lf 12282388647)) (node (lf 51133398229021) (lf 981886979791339578) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056891) (lf 7674593209172499939340) (lf 1056891) (lf 1056891))) (node (node (lf 5704458261) (lf 900827140072210486) (lf 8707746006181656166450) (lf 5704458261)) (node (lf 98531217821735768159698950) (lf 100060658843676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906709733) (lf 666609717040283660) (lf 15906709733) (lf 15906709733)) (node (lf 3162411) (lf 8707908114877520871436) (lf 3162411) (lf 3162411))) (node (node (lf 1368103) (lf 94560953008144) (lf 134153572876356) (lf 1368103)) (node (lf 42336231399437) (lf 8043618178033072422952) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845590604) (lf 13959422032) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3424597) (lf 120956211920916) (lf 3424597) (lf 3424597))) (node (node (lf 59927477755949) (lf 6443073552) (lf 59927477755949) (lf 59927477755949)) (node (lf 8929206034056095482002) (lf 9150512896649229615148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 74770817613832) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 107213658325008) (lf 127554355527716) (lf 107213658325008) (lf 107213658325008))))) (node (node (node (node (lf 1597573) (lf 138551552344080) (lf 11140464678) (lf 1597573)) (node (lf 91277957943850287122169870) (lf 102258473926680) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206597) (lf 9150485876150976970798) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 7674728314962298044424) (lf 2039929) (lf 2039929))) (node (node (lf 13624254603) (lf 107213658783784) (lf 990899676335603760) (lf 13624254603)) (node (lf 16778748074) (lf 981901273039798296) (lf 16778748074) (lf 16778748074)) (node (lf 16913244372) (lf 1135017065582428232) (lf 16913244372) (lf 16913244372)) (node (lf 3285391) (lf 1044912086343614476) (lf 3285391) (lf 3285391))) (node (node (lf 1946378259) (lf 1135017068199903304) (lf 9003056040948131495986) (lf 1946378259)) (node (lf 57729259970569) (lf 119852807847964) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1062930883168428052) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 9002776801278559600660) (lf 3359035) (lf 3359035))) (node (node (lf 57727112241161) (lf 963862685005709328) (lf 120959835799626) (lf 57727112241161)) (node (lf 114912858300615) (lf 9150512894450206359592) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 76974940848136) (lf 16040911055) (lf 16040911055)) (node (lf 3539297) (lf 7674611236765148987428) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409392645) (lf 13086851096) (lf 8560226090190170095654) (lf 1409392645)) (node (lf 1466419) (lf 1116985074618007576) (lf 1466419) (lf 1466419)) (node (lf 16510542034) (lf 9298122879135705120814) (lf 16510542034) (lf 16510542034)) (node (lf 16980599027) (lf 8560280116893024223240) (lf 16980599027) (lf 16980599027))) (node (node (lf 11543879818) (lf 107213927055404) (lf 1062960569982206000) (lf 11543879818)) (node (lf 565315) (lf 927833887449874460) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 138546787385420) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375385) (lf 7453367388276404027404) (lf 3375385) (lf 3375385))) (node (node (lf 10478164998020038557708) (lf 1117009268907638868) (lf 1098993765584617532) (lf 10478164998020038557708)) (node (lf 936859236700815496) (lf 138546787385372) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257833) (lf 114355585286192) (lf 15638257833) (lf 15638257833)) (node (lf 3293511) (lf 8560090972305744085012) (lf 3293511) (lf 3293511))) (node (node (lf 1400875) (lf 1135001672419213328) (lf 9003002015344788996178) (lf 1400875)) (node (lf 53331750395977) (lf 7600842279266732589100) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846332147) (lf 6125057697579801018376) (lf 16846332147) (lf 16846332147)) (node (lf 3285391) (lf 7453286336677250744356) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 107213926793244) (lf 97867943788586) (lf 7231862348606289805445)) (node (lf 4093943829) (lf 95662612267032) (lf 4093943829) (lf 4093943829)) (node (lf 137453719216338) (lf 1116992771199860790) (lf 137453719216338) (lf 137453719216338)) (node (lf 114852675792889672658288700) (lf 738667307924226060) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1812111379) (lf 927837191689322542) (lf 1098999263142838320) (lf 1812111379)) (node (lf 1026937276696404162) (lf 94564442800156) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8929278100447367282850) (lf 1135026961187078234) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 8117504218126684389388) (lf 3473695) (lf 3473695))) (node (node (lf 3020234789) (lf 94560952975376) (lf 8707773037675025088580) (lf 3020234789)) (node (lf 129207314768011) (lf 7600842277067709333544) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040960235) (lf 990899676537126980) (lf 16040960235) (lf 16040960235)) (node (lf 3178833) (lf 7674755343157132083220) (lf 3178833) (lf 3178833))) (node (node (lf 33538393350187) (lf 1116994970222805008) (lf 33538393350187) (lf 33538393350187)) (node (lf 102158438020455122562727954) (lf 7822320301741961707564) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389566565) (lf 7231871349203642138632) (lf 8389566565) (lf 8389566565)) (node (lf 3539325) (lf 8560172045895129923620) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760605864921497911300) (lf 138549404860444) (lf 945853783786012720) (lf 79791760605864921497911300)) (node (lf 1499305) (lf 109956263641112) (lf 1499305) (lf 1499305)) (node (lf 53332555767837) (lf 927851479636213832) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056831) (lf 9002758782482003574796) (lf 1056831) (lf 1056831))) (node (node (lf 116558232961156) (lf 107214598307894) (lf 9002902918560800620594) (lf 116558232961156)) (node (lf 127008023060679) (lf 981884780365135900) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 801717705861644300) (lf 16443613413) (lf 16443613413)) (node (lf 3440941) (lf 6567779561946705330196) (lf 3440941) (lf 3440941))) (node (node (lf 96218610196615) (lf 109955994845200) (lf 8707908145663846449220) (lf 96218610196615)) (node (lf 51132727140421) (lf 900812289551695912) (lf 51132727140421) (lf 51132727140421)) (node (lf 110016824868412175078228012) (lf 1062964968028889170) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3473751) (lf 8560280123490093989908) (lf 3473751) (lf 3473751))) (node (node (lf 59927477723149) (lf 113256140750864) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995624981) (lf 9298113870836938735660) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 9127198728) (lf 2023543) (lf 2023543)) (node (lf 100066497314832) (lf 8707854084876131860516) (lf 100066497314832) (lf 100066497314832))))) (node (node (node (node (lf 1597575) (lf 94560953065496) (lf 801731997163995174) (lf 1597575)) (node (lf 11745444006) (lf 116553869918232) (lf 11745444006) (lf 11745444006)) (node (lf 1098999269653364932) (lf 95663954690094) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1693419988264583272) (lf 108860778528776) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 42332338626571) (lf 1116999921246863400) (lf 909835981346619440) (lf 42332338626571)) (node (lf 8389107771) (lf 117654187327512) (lf 8389107771) (lf 8389107771)) (node (lf 778319) (lf 113256140750924) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 7231925394598193938444) (lf 3178761) (lf 3178761))) (node (node (lf 6107389979) (lf 10939531340) (lf 990899676335603772) (lf 6107389979)) (node (lf 12101532530700077006856) (lf 113256140750876) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15503777959) (lf 936838888822538276) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 936830091722620948) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128457) (lf 1134999473395925008) (lf 8707854105766852788298) (lf 57727649128457)) (node (lf 1071971074416656582) (lf 9298113868637915480104) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040960209) (lf 9002641686692668473352) (lf 16040960209) (lf 16040960209)) (node (lf 3342691) (lf 882795691481890852) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630683653) (lf 117658683621400) (lf 134151559610406) (lf 4630683653)) (node (lf 133603213598867) (lf 837764092583575576) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 837769592691966006) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 9003074032256896827400) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301739535) (lf 981891932693938220) (lf 1044949469739221040) (lf 5301739535)) (node (lf 1614019) (lf 92365419511836) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 981897974907617358) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 8560172032700990390284) (lf 3490073) (lf 3490073))) (node (node (lf 188431) (lf 117660831187030) (lf 16375513148) (lf 188431)) (node (lf 1044949476249731208) (lf 6862963506918730334248) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638241449) (lf 882803389875388466) (lf 15638241449) (lf 15638241449)) (node (lf 3162443) (lf 990873288056471572) (lf 3162443) (lf 3162443))) (node (node (lf 102816082665643) (lf 95662612267024) (lf 134155183489116) (lf 102816082665643)) (node (lf 12396644407632502292552) (lf 783720899605282860) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577880243) (lf 738665109706276872) (lf 16577880243) (lf 16577880243)) (node (lf 3375481) (lf 8560090981101837107236) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11208302727) (lf 102265520603164) (lf 1062942977796046890) (lf 11208302727)) (node (lf 1387141673934684180) (lf 1116988373152940056) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 53332555817045) (lf 9150485882748046737466) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245789) (lf 7674584201973245181964) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161191059) (lf 981891932828155950) (lf 882803388063383602) (lf 14161191059)) (node (lf 1026937276495052932) (lf 95662612267036) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 738665112055087112) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 8560235083095773691916) (lf 3195173) (lf 3195173))) (node (node (lf 95119098552453) (lf 5100470288) (lf 8560226106682844512324) (lf 95119098552453)) (node (lf 1053962173196812426) (lf 9150368779262130241576) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943819) (lf 13288333382) (lf 16040943819) (lf 16040943819)) (node (lf 3293521) (lf 8707773011286746021908) (lf 3293521) (lf 3293521))) (node (node (lf 24741897609229) (lf 963880277192015888) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361361107) (lf 954857684640301100) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641320661) (lf 8117315064743311228936) (lf 136905641320661) (lf 136905641320661)) (node (lf 3441023) (lf 111061680865316) (lf 3441023) (lf 3441023)))) (node (node (node (lf 92368171745412) (lf 783718705078321192) (lf 111055640952880) (lf 92368171745412)) (node (lf 16644489384) (lf 1117002666804314136) (lf 16644489384) (lf 16644489384)) (node (lf 68725718556749) (lf 109957605851208) (lf 68725718556749) (lf 68725718556749)) (node (lf 115457138689183988937637950) (lf 7674611223571009454092) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14228299908) (lf 107214866579514) (lf 8560199075189475590194) (lf 14228299908)) (node (lf 8486430125394151096454) (lf 900822184887795740) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 945832893937762316) (lf 16443547813) (lf 16443547813)) (node (lf 3211569) (lf 7674584206371291693076) (lf 3211569) (lf 3211569))) (node (node (lf 127005875364007) (lf 119852807454736) (lf 114362497499206) (lf 127005875364007)) (node (lf 51132727140365) (lf 8043681228427855724584) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484325) (lf 16375513183) (lf 16980484325) (lf 16980484325)) (node (lf 3391835) (lf 9003056024455457079316) (lf 3391835) (lf 3391835))) (node (node (lf 130303739125901) (lf 1117009263874179088) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327672045637) (lf 9150566939844758159404) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 1098953083654111240) (lf 8121147447) (lf 8121147447)) (node (lf 109962102112272) (lf 9003074047650059616292) (lf 109962102112272) (lf 109962102112272)))))) (node (node (node (node (node (lf 155653) (lf 117660831105040) (lf 801731996492890150) (lf 155653)) (node (lf 129753983303820) (lf 136347495694352) (lf 129753983303820) (lf 129753983303820)) (node (lf 12544308438262509764628) (lf 7822239238048180518958) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130743) (lf 9002812823478508863496) (lf 16712130743) (lf 16712130743))) (node (node (lf 109962438189188) (lf 92364077334563) (lf 129749620326448) (lf 109962438189188)) (node (lf 94905178124558541550665754) (lf 136347495530520) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105180088500219139439820828) (lf 927851480844189768) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8658067577) (lf 76969840869388) (lf 8658067577) (lf 8658067577))) (node (node (lf 3691175955) (lf 1135009371618508858) (lf 115460666966066) (lf 3691175955)) (node (lf 57729259987013) (lf 954873077803057180) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 738671709124853780) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 747678905225494548) (lf 3424565) (lf 3424565))) (node (node (lf 8486322024707295297670) (lf 783718697226534928) (lf 134153707094086) (lf 8486322024707295297670)) (node (lf 59929625468941) (lf 954855485617045544) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 6124949611188743929864) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 7674593222366639472676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 95668450738200) (lf 7674728331454972461094) (lf 1597587)) (node (lf 26941189365801) (lf 783718697226534936) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098999269653250196) (lf 9150512897748741242926) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130793) (lf 8707800026287440527368) (lf 16712130793) (lf 16712130793))) (node (node (lf 42334217707533) (lf 819749701120606252) (lf 1044943972181000240) (lf 42334217707533)) (node (lf 8389107757) (lf 1135043453861691416) (lf 8389107757) (lf 8389107757)) (node (lf 1585337444088922192) (lf 116554675683404) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3293453) (lf 909804095509331980) (lf 3293453) (lf 3293453))) (node (node (lf 51129237020685) (lf 113260637192270) (lf 13556596796) (lf 51129237020685)) (node (lf 114912455614601) (lf 1135023662652096540) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757368004680) (lf 11140849702) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260741) (lf 1098959680723877908) (lf 3260741) (lf 3260741))) (node (node (lf 15637749927) (lf 94563100622864) (lf 127557308317776) (lf 15637749927)) (node (lf 1712209) (lf 1116985074618466344) (lf 1712209) (lf 1712209)) (node (lf 15973843152) (lf 666607515668217864) (lf 15973843152) (lf 15973843152)) (node (lf 3342697) (lf 990882084149395492) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221568645) (lf 136352529055768) (lf 936842186350526506) (lf 13221568645)) (node (lf 8929061901273685835922) (lf 963864884028997656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825607806998102042) (lf 954863182198439990) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9298289549712696230074) (lf 7453151215494289850380) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 44531361882121) (lf 1116987276527599660) (lf 1098993765584617520) (lf 44531361882121)) (node (lf 46734412161093) (lf 837764092583575580) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 981901273442500692) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 7748542315054057996300) (lf 3440925) (lf 3440925))) (node (node (lf 352291) (lf 1135026965952036954) (lf 1099005860212703292) (lf 352291)) (node (lf 99740291233317385855918146) (lf 7895981175048344272936) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136904835670185) (lf 115455096930364) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342667) (lf 107762072190996) (lf 3342667) (lf 3342667))) (node (node (lf 6862972516324592599178) (lf 900819985864507408) (lf 9003056064037875679324) (lf 6862972516324592599178)) (node (lf 14027440328) (lf 7822239236948668891180) (lf 14027440328) (lf 14027440328)) (node (lf 2007157) (lf 8560027915313891016712) (lf 2007157) (lf 2007157)) (node (lf 3506553) (lf 11006345252) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13745036271623) (lf 116561319460892) (lf 114360618450986) (lf 13745036271623)) (node (lf 11437512784544503578662) (lf 100062001020952) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 68725718605909) (lf 927843784262795322) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105000128732) (lf 6272640659568023879692) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1946361877) (lf 1135002774548742190) (lf 7748515314347014651954) (lf 1946361877)) (node (lf 98530627489893313900199942) (lf 1135002771930857500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564549) (lf 990866691188293640) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 8560280119092047478796) (lf 3211559) (lf 3211559))) (node (node (lf 8412490009117514285188) (lf 136347495104528) (lf 120959433146436) (lf 8412490009117514285188)) (node (lf 44535388921869) (lf 7379535391378320605224) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 990902975072010314) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342675) (lf 115458653700116) (lf 3342675) (lf 3342675))) (node (node (lf 26941055082509) (lf 116553870311440) (lf 26941055082509) (lf 26941055082509)) (node (lf 8929206034056162730178) (lf 1135001672419475500) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664461525) (lf 93467615510536) (lf 139104664461525) (lf 139104664461525)) (node (lf 10938974224) (lf 8560226089090658467876) (lf 10938974224) (lf 10938974224))))) (node (node (node (node (lf 1138821) (lf 136350381572112) (lf 909818389160394790) (lf 1138821)) (node (lf 26941189349391) (lf 94560953008152) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704470319301) (lf 837765194645454894) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 1044909887320457224) (lf 16577781943) (lf 16577781943))) (node (node (lf 5033385995) (lf 963877533915988008) (lf 936856480001851440) (lf 5033385995)) (node (lf 12550815914) (lf 1117005965339246616) (lf 12550815914) (lf 12550815914)) (node (lf 14832845012) (lf 963880277863219272) (lf 14832845012) (lf 14832845012)) (node (lf 3187075) (lf 936825693676109836) (lf 3187075) (lf 3187075))) (node (node (lf 153933305790484) (lf 981894683016511560) (lf 134152364916786) (lf 153933305790484)) (node (lf 57729259986953) (lf 113254932774940) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 945837291984273428) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 6567806583544469602324) (lf 3424567) (lf 3424567))) (node (node (lf 57727112241189) (lf 92364077334544) (lf 8560226109981379395658) (lf 57727112241189)) (node (lf 44535523139655) (lf 1134999473396219944) (lf 44535523139655) (lf 44535523139655)) (node (lf 1958063) (lf 630578718649188360) (lf 1958063) (lf 1958063)) (node (lf 3473761) (lf 9002758795676143108132) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409359877) (lf 109962102112280) (lf 111061815083046) (lf 1409359877)) (node (lf 1369121227842879528) (lf 92364077334552) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 135804116164807) (lf 9150539919346505515054) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 127552476479496) (lf 8389615707) (lf 8389615707))) (node (node (lf 94567463469188) (lf 900814494413422636) (lf 13556596784) (lf 94567463469188)) (node (lf 516151) (lf 837761893560287260) (lf 516151) (lf 516151)) (node (lf 876647) (lf 119853210615884) (lf 876647) (lf 876647)) (node (lf 3440913) (lf 1044912086343712780) (lf 3440913) (lf 3440913))) (node (node (lf 10478164980977407000588) (lf 981901280086278228) (lf 990906273405468732) (lf 10478164980977407000588)) (node (lf 128106595131529) (lf 1117012562409111580) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757233557544) (lf 6375833648) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3211591) (lf 7674647256766074994708) (lf 3211591) (lf 3211591))) (node (node (lf 128104447385737) (lf 981879282806915088) (lf 120960372670546) (lf 128104447385737)) (node (lf 53331750412361) (lf 6862972516317008347180) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679219) (lf 8559955857719852957704) (lf 7852679219) (lf 7852679219)) (node (lf 3260781) (lf 801730897652367396) (lf 3260781) (lf 3260781)))) (node (node (node (lf 11074183301) (lf 92369915805724) (lf 1062942977795948586) (lf 11074183301)) (node (lf 3422855189) (lf 1135001672419213336) (lf 3422855189) (lf 3422855189)) (node (lf 138003407855819) (lf 927841585239539766) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 8559955859918876213260) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10035389090457605750796) (lf 819750800632234030) (lf 16375513136) (lf 10035389090457605750796)) (node (lf 97926681115941660810297348) (lf 954857684640038940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1117010363385905238) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 8707773006888699510796) (lf 3359007) (lf 3359007))) (node (node (lf 1400995) (lf 1135043458626453624) (lf 111063828348996) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 9297933724652820332584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 909834883244310596) (lf 7315742763) (lf 7315742763)) (node (lf 3440975) (lf 7453376399873705295892) (lf 3440975) (lf 3440975))) (node (node (lf 8633913991695749628042) (lf 1116992771199516688) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 837764095133827116) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389599349) (lf 747672308155727880) (lf 8389599349) (lf 8389599349)) (node (lf 3391869) (lf 7453367401470543560740) (lf 3391869) (lf 3391869)))) (node (node (node (lf 40133852274697) (lf 6442999836) (lf 8707908131370195288106) (lf 40133852274697)) (node (lf 16577388723) (lf 102261024309272) (lf 16577388723) (lf 16577388723)) (node (lf 68725718605853) (lf 1116994970223116346) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 91268860657676) (lf 1056887) (lf 1056887))) (node (node (lf 1946329093) (lf 927848737836482614) (lf 9002893911361545863218) (lf 1946329093)) (node (lf 118211393167559) (lf 927841584031383580) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443580645) (lf 738667311078342668) (lf 16443580645) (lf 16443580645)) (node (lf 3195179) (lf 6125057704176870785044) (lf 3195179) (lf 3195179))) (node (node (lf 30239724216359) (lf 95660598853648) (lf 8560280149878373056580) (lf 30239724216359)) (node (lf 59929625469003) (lf 837761896110571560) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788191944845590572) (lf 14093639762) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3539285) (lf 127553281785876) (lf 3539285) (lf 3539285))) (node (node (lf 59926672416781) (lf 136347495530512) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 9298086849239174463532) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 882780298319101960) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 94568939094032) (lf 129753378816036) (lf 94568939094032) (lf 94568939094032))))) (node (node (node (node (lf 1138823) (lf 13086457880) (lf 990883183661023270) (lf 1138823)) (node (lf 91277957943850287122137102) (lf 109955994845208) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330671253) (lf 927837185985052718) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926621122665) (lf 107761266884616) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13624500363) (lf 1116985074618007587) (lf 1044942872669356080) (lf 13624500363)) (node (lf 137451504287914) (lf 116554675683352) (lf 137451504287914) (lf 137451504287914)) (node (lf 794719) (lf 9298276015816687157320) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 1062926485121531916) (lf 3293443) (lf 3293443))) (node (node (lf 1946378251) (lf 116561319460940) (lf 909834881834975292) (lf 1946378251)) (node (lf 57729796874249) (lf 6443073564) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 90166329212964) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 801722100888240148) (lf 3391803) (lf 3391803))) (node (node (lf 26940786647049) (lf 981877083783626768) (lf 127556905664586) (lf 26940786647049)) (node (lf 131405666967755) (lf 8043735271623384268840) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040911023) (lf 8117197971152999383048) (lf 16040911023) (lf 16040911023)) (node (lf 3162467) (lf 93469494558756) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483134469) (lf 113262784528408) (lf 120957419880486) (lf 2483134469)) (node (lf 3959873587) (lf 1134999473395925016) (lf 3959873587) (lf 3959873587)) (node (lf 16510542022) (lf 1116988373153349678) (lf 16510542022) (lf 16510542022)) (node (lf 16980599019) (lf 9003001974662858768392) (lf 16980599019) (lf 16980599019))) (node (node (lf 94567463469188) (lf 927848737165393964) (lf 1098989367538040880) (lf 94567463469188)) (node (lf 581699) (lf 954855485616750620) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1135043453861691468) (lf 1892581) (lf 1892581)) (node (lf 3408153) (lf 7674728317161321299980) (lf 3408153) (lf 3408153))) (node (node (lf 221207) (lf 1135023667417153620) (lf 14764703804) (lf 221207)) (node (lf 8560226109437932765320) (lf 1135043453861691420) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915977) (lf 115455096930352) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342663) (lf 9002812830075578630164) (lf 3342663) (lf 3342663))) (node (node (lf 32438747504683) (lf 819750793317302288) (lf 8707908153360427843666) (lf 32438747504683)) (node (lf 44535388905489) (lf 7822203208151649861676) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662547) (lf 6272631650169745866760) (lf 16443662547) (lf 16443662547)) (node (lf 3482023) (lf 7674647265562168016932) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 95668450738204) (lf 882798990016872490) (lf 2617319431)) (node (lf 7852236837) (lf 927837185984806936) (lf 7852236837) (lf 7852236837)) (node (lf 137453719216330) (lf 1135007169977778230) (lf 137453719216330) (lf 137453719216330)) (node (lf 114852675792889672121417788) (lf 738667308729532428) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570207763) (lf 954858784151683107) (lf 1062977062656868400) (lf 5570207763)) (node (lf 954873085387358340) (lf 1116987273641295900) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1876069) (lf 9298276025712291807322) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 8560226075896518934540) (lf 3490079) (lf 3490079))) (node (node (lf 3020201989) (lf 95660598820880) (lf 9002920942854914785348) (lf 3020201989)) (node (lf 1053962173398212802) (lf 7822203205952626606120) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846266603) (lf 1044942872669577284) (lf 16846266603) (lf 16846266603)) (node (lf 3211601) (lf 111060607123476) (lf 3211601) (lf 3211601))) (node (node (lf 26941055131661) (lf 109956263641104) (lf 26941055131661) (lf 26941055131661)) (node (lf 102158438020456222074355730) (lf 900814489917128748) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389566549) (lf 7453232278088559411208) (lf 8389566549) (lf 8389566549)) (node (lf 3359103) (lf 8707745998485074772004) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79791760605869319544422404) (lf 138551552344092) (lf 11945787440) (lf 79791760605869319544422404)) (node (lf 2039991) (lf 954873077803057176) (lf 2039991) (lf 2039991)) (node (lf 68725987057741) (lf 954873077803089992) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007735) (lf 765688905688498188) (lf 1007735) (lf 1007735))) (node (node (lf 14228299922) (lf 1116999922186387510) (lf 7748542335944778924082) (lf 14228299922)) (node (lf 118210990497927) (lf 100062001020956) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 76972189777932) (lf 15906676933) (lf 15906676933)) (node (lf 3359023) (lf 7231862348601457147924) (lf 3359023) (lf 3359023))) (node (node (lf 127005338443943) (lf 5100503056) (lf 9003056050843736145988) (lf 127005338443943)) (node (lf 59928820162629) (lf 7600959370658021179432) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944442740780) (lf 14764728412) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3490135) (lf 8707854076080038838292) (lf 3490135) (lf 3490135))) (node (node (lf 90673421238057828838834188) (lf 1117005965339246608) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 64327135158341) (lf 963864884700430380) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147507) (lf 990866690986606600) (lf 8121147507) (lf 8121147507)) (node (lf 107214597963792) (lf 9003001990056021557284) (lf 107214597963792) (lf 107214597963792))))) (node (node (node (node (lf 1204363) (lf 94568939094040) (lf 8560090982201348735014) (lf 1204363)) (node (lf 130853629149350) (lf 6442680344) (lf 130853629149350) (lf 130853629149350)) (node (lf 990909030104334484) (lf 1116988373153185838) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693423836756623464) (lf 111059801817096) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 42333143932939) (lf 1134999476013858856) (lf 936857579513495600) (lf 42333143932939)) (node (lf 33539064438813) (lf 119853210615832) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976450695248) (lf 1117005965339246668) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3211529) (lf 7748434228663000907788) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957988797898440714) (lf 13087014988) (lf 1062957271447273532) (lf 85232590957988797898440714)) (node (lf 114912455614661) (lf 1117005965339246620) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 945846088077295652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 9932505108) (lf 3547567) (lf 3547567))) (node (node (lf 11342766245) (lf 783720896249823248) (lf 9003002010946742485066) (lf 11342766245)) (node (lf 114363102478534) (lf 963862685677174824) (lf 114363102478534) (lf 114363102478534)) (node (lf 16040927441) (lf 6051198663690790535176) (lf 16040927441) (lf 16040927441)) (node (lf 3178857) (lf 891802890870849572) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630814725) (lf 117660831105048) (lf 8560280133385698639910) (lf 4630814725)) (node (lf 837769598262853778) (lf 900814488306286616) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 50033349713947) (lf 900819986133090358) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315707) (lf 6051198665889813790732) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301985295) (lf 94564442800163) (lf 1062963868517138480) (lf 5301985295)) (node (lf 1630403) (lf 1116985074618007580) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1117005965339394126) (lf 1876131) (lf 1876131)) (node (lf 3522841) (lf 8707745985290935238668) (lf 3522841) (lf 3522841))) (node (node (lf 778263) (lf 1135024766928781398) (lf 1044956066809086012) (lf 778263)) (node (lf 1663051) (lf 7379472340983537303592) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 11946156082) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195211) (lf 1098959680723976212) (lf 3195211) (lf 3195211))) (node (node (lf 96218878664843) (lf 954858784151683088) (lf 129757942218856) (lf 96218878664843)) (node (lf 101553310987325458780586000) (lf 9150368781461153497132) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16846315731) (lf 7231862342004387381256) (lf 16846315731) (lf 16846315731)) (node (lf 3408249) (lf 9002812838871671652388) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13355786375) (lf 109964249595932) (lf 1098971775351881770) (lf 13355786375)) (node (lf 1387172460931465236) (lf 1135002771930857496) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 53332555817037) (lf 9298059835337991585850) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067180253) (lf 90169349013516) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161436819) (lf 95668451147822) (lf 909824986230259762) (lf 14161436819)) (node (lf 1630279) (lf 927837185984806940) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 882780300131205128) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 120955675049996) (lf 3227941) (lf 3227941))) (node (node (lf 125905692598437) (lf 113254932348944) (lf 8707800059272789360708) (lf 125905692598437)) (node (lf 8634058124478159274122) (lf 9297942731852075089960) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 990900776048754758) (lf 16040943787) (lf 16040943787)) (node (lf 3162451) (lf 9002920916466635718676) (lf 3162451) (lf 3162451))) (node (node (lf 59926403964965) (lf 109957605818384) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410819158163) (lf 963864884029259820) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664576213) (lf 8560036922513145774088) (lf 139104664576213) (lf 139104664576213)) (node (lf 3539327) (lf 8117477209723059650596) (lf 3539327) (lf 3539327)))) (node (node (node (lf 109960357789828) (lf 878301994170105896) (lf 114354578489392) (lf 109960357789828)) (node (lf 1531963) (lf 1135017065582231576) (lf 1531963) (lf 1531963)) (node (lf 51132995575837) (lf 1117002666804346952) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056439) (lf 93467883945996) (lf 2056439) (lf 2056439))) (node (node (lf 1677910035) (lf 927848738104918074) (lf 9002920932959310135346) (lf 1677910035)) (node (lf 8486466154191170060422) (lf 102259682131996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 9396019212) (lf 15369543845) (lf 15369543845)) (node (lf 3244337) (lf 7748371182666264117268) (lf 3244337) (lf 3244337))) (node (node (lf 6715398561535624495238) (lf 6442680336) (lf 115462009143366) (lf 6715398561535624495238)) (node (lf 59928820162573) (lf 900812290893873192) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676909) (lf 1062970465587028060) (lf 15906676909) (lf 15906676909)) (node (lf 3178845) (lf 9003074038853966594068) (lf 3178845) (lf 3178845))) (node (node (lf 130303739076749) (lf 1135023662652096528) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132995510293) (lf 9298140892434703007788) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 7748434226463977652232) (lf 7986667575) (lf 7986667575)) (node (lf 109964249595920) (lf 765703199339659302) (lf 109964249595920) (lf 109964249595920)))))) (node (node (node (node (node (lf 155655) (lf 119859854393360) (lf 91263492030502) (lf 155655)) (node (lf 129753983254668) (lf 138546787385360) (lf 129753983254668) (lf 129753983254668)) (node (lf 121510330785989) (lf 819750796135940142) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880279) (lf 936823494652952584) (lf 16577880279) (lf 16577880279))) (node (node (lf 1138699) (lf 92364077555752) (lf 134148203708464) (lf 1138699)) (node (lf 94905178124558541550600218) (lf 138546787221528) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 105181121517887267174711324) (lf 954873078608461896) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8658067553) (lf 882782497342357516) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838921751) (lf 1135014320964337722) (lf 120958225186866) (lf 5838921751)) (node (lf 40136939708425) (lf 109957605818396) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 81370236190740) (lf 7047274535) (lf 7047274535)) (node (lf 3506485) (lf 8117315071340380995604) (lf 3506485) (lf 3506485))) (node (node (lf 1384489) (lf 819747494782369808) (lf 8707854103567829532742) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 963862685006004264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958123) (lf 6272523563778688778248) (lf 1958123) (lf 1958123)) (node (lf 3375457) (lf 91270471270436) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7158066364012550996100) (lf 95662008287256) (lf 107763280150566) (lf 7158066364012550996100)) (node (lf 26941189365777) (lf 819747494782369816) (lf 26941189365777) (lf 26941189365777)) (node (lf 1761367) (lf 9298086850338686091310) (lf 1761367) (lf 1761367)) (node (lf 16712114409) (lf 9002947931467330224136) (lf 16712114409) (lf 16712114409))) (node (node (lf 42334217805837) (lf 878301994438541356) (lf 1098987168514752560) (lf 42334217805837)) (node (lf 8389107741) (lf 774711497837576220) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 1117009263874179148) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 936825693676208140) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569877) (lf 113262784675918) (lf 990902974870536252) (lf 51131384569877)) (node (lf 128106595147913) (lf 117654187327516) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757368004648) (lf 882798991828877354) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293509) (lf 7231925398996240449556) (lf 3293509) (lf 3293509))) (node (node (lf 128104447402121) (lf 927836086473162768) (lf 129756331606096) (lf 128104447402121)) (node (lf 44535523156041) (lf 1134999473396383784) (lf 44535523156041) (lf 44535523156041)) (node (lf 15973810384) (lf 7674512142180183867400) (lf 15973810384) (lf 15973810384)) (node (lf 3178861) (lf 1044925280483147812) (lf 3178861) (lf 3178861)))) (node (node (node (lf 10000375941) (lf 138546786885656) (lf 11408900138) (lf 10000375941)) (node (lf 4094058533) (lf 981879282806915096) (lf 4094058533) (lf 4094058533)) (node (lf 121510733439179) (lf 100062001201206) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 7674512144379207122956) (lf 2072701) (lf 2072701))) (node (node (lf 44533509398541) (lf 1116999921515298860) (lf 14764703792) (lf 44533509398541)) (node (lf 97926681115943860034904130) (lf 900814488306286620) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 9298140914424935563348) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 111060070252556) (lf 3473693) (lf 3473693))) (node (node (lf 417827) (lf 136352529055840) (lf 108864805060676) (lf 417827)) (node (lf 99739700883462732043010058) (lf 8043555127638289121320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9150634525732254580904) (lf 778300) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391821) (lf 8117450179329202356244) (lf 3391821) (lf 3391821))) (node (node (lf 8633913991695816810658) (lf 100060658843664) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1728595) (lf 819749696624312364) (lf 1728595) (lf 1728595)) (node (lf 8121131123) (lf 8707601867903835865096) (lf 8121131123) (lf 8121131123)) (node (lf 3187075) (lf 990882084149493796) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133315338247) (lf 117660831105052) (lf 127554758180906) (lf 40133315338247)) (node (lf 11437512784544503578646) (lf 1135007169977434136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398294557) (lf 954865382027067450) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105000063196) (lf 747674507178983436) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 46731190542357) (lf 1135014320159031342) (lf 107764085456946) (lf 46731190542357)) (node (lf 98531217785703672605851654) (lf 837769590141796380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 1044909887320743944) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 8707854071681992327180) (lf 3309863) (lf 3309863))) (node (node (lf 1026913085091496068) (lf 138546786795536) (lf 127556503011396) (lf 1026913085091496068)) (node (lf 51132458688581) (lf 837761894768394280) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 1044946171204460618) (lf 1941613) (lf 1941613)) (node (lf 3375445) (lf 8117513229723985657876) (lf 3375445) (lf 3375445))) (node (node (lf 59926672416805) (lf 117653516156944) (lf 59926672416805) (lf 59926672416805)) (node (lf 8929188018558074372242) (lf 7822347323339725979692) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 8560054936911655288840) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 13086457872) (lf 115459727441956) (lf 13086457872) (lf 13086457872))))) (node (node (node (node (lf 1204357) (lf 136352529055760) (lf 936839987327270950) (lf 1204357)) (node (lf 26941189316623) (lf 95660598853656) (lf 26941189316623) (lf 26941189316623)) (node (lf 117112149942421) (lf 900815588086579246) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 1062924286098374664) (lf 16577650871) (lf 16577650871))) (node (node (lf 5033517067) (lf 981891932425502760) (lf 945863679390810160) (lf 5033517067)) (node (lf 137451504287914) (lf 1135020364117164056) (lf 137451504287914) (lf 137451504287914)) (node (lf 16913244378) (lf 981894676372734024) (lf 16913244378) (lf 16913244378)) (node (lf 3219847) (lf 9395634188) (lf 3219847) (lf 3219847))) (node (node (lf 153933305790472) (lf 109962102308936) (lf 8560280139982768406578) (lf 153933305790472)) (node (lf 57729796874309) (lf 116553870311452) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 9932890132) (lf 15638257863) (lf 15638257863)) (node (lf 3506487) (lf 765693304540315668) (lf 3506487) (lf 3506487))) (node (node (lf 26940786663433) (lf 927833887449874448) (lf 8707800062571324244042) (lf 26940786663433)) (node (lf 100949364644900102929465358) (lf 7822347321140702724136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 7453115184498247565320) (lf 16040943823) (lf 16040943823)) (node (lf 3490145) (lf 765702099828031524) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 109964249595928) (lf 9002920926362240368678) (lf 2483101701)) (node (lf 11215841098488869093392) (lf 954855485616750616) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135254360342726) (lf 9298113871936450363438) (lf 135254360342726) (lf 135254360342726)) (node (lf 8389615675) (lf 129751499767816) (lf 8389615675) (lf 8389615675))) (node (node (lf 9463480452) (lf 900827139401121836) (lf 990902974870536240) (lf 9463480452)) (node (lf 516143) (lf 900812289282998300) (lf 516143) (lf 516143)) (node (lf 942187) (lf 1135026961187029068) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 1062926485121630220) (lf 3457297) (lf 3457297))) (node (node (lf 10478164998020038606868) (lf 116559172075604) (lf 1062963868517138492) (lf 10478164998020038606868)) (node (lf 128107132035209) (lf 1135026961187029020) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016103) (lf 107758515421232) (lf 16712016103) (lf 16712016103)) (node (lf 3227975) (lf 97866467393556) (lf 3227975) (lf 3227975))) (node (node (lf 15637749897) (lf 94564442800144) (lf 129756465823826) (lf 15637749897)) (node (lf 44535523123217) (lf 7379481350381815316524) (lf 44535523123217) (lf 44535523123217)) (node (lf 7718199347) (lf 8707529810309797806088) (lf 7718199347) (lf 7718199347)) (node (lf 3309933) (lf 7231925407792333471780) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13221666949) (lf 107213658325020) (lf 1098971775351783466) (lf 13221666949)) (node (lf 7852154917) (lf 819750793317302296) (lf 7852154917) (lf 7852154917)) (node (lf 1126020867820241098) (lf 963870382258569270) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 68726792364093) (lf 8707529812508821061644) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10035389090457605750792) (lf 837765199141748782) (lf 1044956066809086000) (lf 10035389090457605750792)) (node (lf 97926681115943859833552900) (lf 963864884028997660) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 1135024762163822678) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 9002920912068589207564) (lf 3408159) (lf 3408159))) (node (node (lf 1466531) (lf 1879244816) (lf 8117477227315245695044) (lf 1466531)) (node (lf 129207314800843) (lf 7379481348182792060968) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266891) (lf 936856481008582724) (lf 8255266891) (lf 8255266891)) (node (lf 3457359) (lf 108861583835156) (lf 3457359) (lf 3457359))) (node (node (lf 1417261) (lf 1135007169977434128) (lf 1417261) (lf 1417261)) (node (lf 102157552558725185994768402) (lf 9150422824656682041388) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121131109) (lf 6567788562548890320904) (lf 8121131109) (lf 8121131109)) (node (lf 3416479) (lf 107763145932836) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926016521) (lf 13087014940) (lf 97860561813552) (lf 40134926016521)) (node (lf 16577388711) (lf 1116994970222805016) (lf 16577388711) (lf 16577388711)) (node (lf 53332555767885) (lf 1135009369001033786) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056879) (lf 8560036924712169029644) (lf 1056879) (lf 1056879))) (node (node (lf 5704491029) (lf 963877534855512118) (lf 108863597101106) (lf 5704491029)) (node (lf 127007486189767) (lf 954863182198259740) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241477) (lf 765688908842614796) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 6272631656766815633428) (lf 3309867) (lf 3309867))) (node (node (lf 88859811084653856798556166) (lf 100059182235664) (lf 8707854102468317904964) (lf 88859811084653856798556166)) (node (lf 51132458688525) (lf 9150422822457658785832) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429720636300764741676) (lf 990907373118521426) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3359063) (lf 129752305074196) (lf 3359063) (lf 3359063))) (node (node (lf 59927477723173) (lf 138546787221520) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995625029) (lf 954857685445673004) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135041812513980628) (lf 909801896485978120) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 107213926793232) (lf 134151425392676) (lf 107213926793232) (lf 107213926793232))))) (node (node (node (node (lf 1204359) (lf 92369915805720) (lf 1044926379994775590) (lf 1204359)) (node (lf 91277957943849737030778894) (lf 5100503064) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134705007206549) (lf 954858784151928878) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710259515496) (lf 8117450172732132589576) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1155085) (lf 1116985077504344104) (lf 1062957271447273520) (lf 1155085)) (node (lf 4094124077) (lf 1117009263874179096) (lf 4094124077) (lf 4094124077)) (node (lf 778331) (lf 954876376337989708) (lf 778331) (lf 778331)) (node (lf 3318163) (lf 1098955282677366796) (lf 3318163) (lf 3318163))) (node (node (lf 3959660571) (lf 117660831105100) (lf 936856480001851452) (lf 3959660571)) (node (lf 12101532530700077023300) (lf 136347495530524) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577781959) (lf 882795693293994020) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 81367887380500) (lf 3506491) (lf 3506491))) (node (node (lf 57727649128485) (lf 92365419511824) (lf 129755928952906) (lf 57727649128485)) (node (lf 131405666967751) (lf 954855486422417448) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040714415) (lf 8559919828922833928200) (lf 16040714415) (lf 16040714415)) (node (lf 3195235) (lf 801730896981262372) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630618117) (lf 116559171977240) (lf 127554489745446) (lf 4630618117)) (node (lf 7717969971) (lf 783720896249823256) (lf 7717969971) (lf 7717969971)) (node (lf 135254360342726) (lf 1135002771931267118) (lf 135254360342726) (lf 135254360342726)) (node (lf 16980599003) (lf 8707908112678497615880) (lf 16980599003) (lf 16980599003))) (node (node (lf 11543879812) (lf 954870334929666092) (lf 13959299120) (lf 11543879812)) (node (lf 614467) (lf 963862685005709340) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 954876377143345230) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 107761535320076) (lf 3424537) (lf 3424537))) (node (node (lf 221199) (lf 981902379597906006) (lf 15570108476) (lf 221199)) (node (lf 1044945627757707400) (lf 6420241649148895789096) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712016101) (lf 778288) (lf 16712016101) (lf 16712016101)) (node (lf 3424585) (lf 936830091722719252) (lf 3424585) (lf 3424585))) (node (node (lf 90068884478223274941366282) (lf 837765192095219728) (lf 127558113624156) (lf 90068884478223274941366282)) (node (lf 53331750395921) (lf 7895990184446622285868) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 738665108900970504) (lf 16443662515) (lf 16443662515)) (node (lf 3277173) (lf 97867541135396) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4764803079) (lf 107214061027356) (lf 11408998442) (lf 4764803079)) (node (lf 7852236821) (lf 954858784151683096) (lf 7852236821) (lf 7852236821)) (node (lf 137453652033738) (lf 900822185156345914) (lf 137453652033738) (lf 137453652033738)) (node (lf 114852675792886373586534460) (lf 7231862344203410636812) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5570453523) (lf 954858784151855150) (lf 1099005860212703280) (lf 5570453523)) (node (lf 1026930679425286276) (lf 1135001672419213340) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726437) (lf 1135043453861691488) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 8707800028486463782924) (lf 3522847) (lf 3522847))) (node (node (lf 6778363941) (lf 100059182202896) (lf 114362363281476) (lf 6778363941)) (node (lf 981897982089117834) (lf 8043564134837543878696) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726091) (lf 1062957271447494724) (lf 15906726091) (lf 15906726091)) (node (lf 3244369) (lf 8117477200926966628372) (lf 3244369) (lf 3244369))) (node (node (lf 59926672416811) (lf 927851479636181008) (lf 59926672416811) (lf 59926672416811)) (node (lf 120410953392339) (lf 9150485875051465343020) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 7748380183268449107976) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3383707) (lf 9002893903664964468772) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261111943) (lf 774711505823563816) (lf 1098976173398310960) (lf 110512261111943)) (node (lf 16711606441) (lf 963880277192015896) (lf 16711606441) (lf 16711606441)) (node (lf 53332555702301) (lf 963880277192048712) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007711) (lf 765688906493804556) (lf 1007711) (lf 1007711))) (node (node (lf 116558232961156) (lf 1135014320695902262) (lf 111062620389426) (lf 116558232961156)) (node (lf 127008023109831) (lf 1116992771199516700) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676901) (lf 882782499154460684) (lf 15906676901) (lf 15906676901)) (node (lf 3440943) (lf 7305649324896429572116) (lf 3440943) (lf 3440943))) (node (node (lf 127005875314855) (lf 113254932381712) (lf 111063962566726) (lf 127005875314855)) (node (lf 44535388872717) (lf 7822320299542938452008) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484331) (lf 15570108511) (lf 16980484331) (lf 16980484331)) (node (lf 3539287) (lf 9003001981259928535060) (lf 3539287) (lf 3539287))) (node (node (lf 95119232770189) (lf 1135020364117164048) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 9150548925446248644652) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 1044909887320358920) (lf 8121147495) (lf 8121147495)) (node (lf 102265520603152) (lf 8707908128071660404772) (lf 102265520603152) (lf 102265520603152))))) (node (node (node (node (lf 1335435) (lf 94562496643096) (lf 882796790993616934) (lf 1335435)) (node (lf 15973343402) (lf 136347495137304) (lf 15973343402) (lf 15973343402)) (node (lf 1098999269653364884) (lf 1135002771931103278) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1693423836756607080) (lf 114358336749576) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 15944059559941) (lf 1135014319756378152) (lf 945864778902454320) (lf 15944059559941)) (node (lf 68723570860077) (lf 1117012562409111576) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585320401457348688) (lf 1135020364117164108) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293449) (lf 97865930522636) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 136352529055820) (lf 1098986069003108412) (lf 15944730714125)) (node (lf 128106595147973) (lf 981901273039798300) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 11006631972) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 990873288056373268) (lf 3178821) (lf 3178821))) (node (node (lf 92919941079177) (lf 819749693805658128) (lf 8707908148962381332554) (lf 92919941079177)) (node (lf 130855844045002) (lf 9298122875837170237480) (lf 130855844045002) (lf 130855844045002)) (node (lf 15906709713) (lf 6124985639985762959368) (lf 15906709713) (lf 15906709713)) (node (lf 3211625) (lf 909817289648767012) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9463472261) (lf 119859854393368) (lf 8707908129171172032550) (lf 9463472261)) (node (lf 1089973376620322978) (lf 94563100622872) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 67626072629275) (lf 7896107283534492270646) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846250203) (lf 666609713886167052) (lf 16846250203) (lf 16846250203))) (node (node (lf 26939175854093) (lf 94568939520044) (lf 1098992666072973360) (lf 26939175854093)) (node (lf 1663171) (lf 1134999473395925020) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1135020364117311566) (lf 1925351) (lf 1925351)) (node (lf 3244315) (lf 9002893890470824935436) (lf 3244315) (lf 3244315))) (node (node (lf 10551960982613441822734) (lf 119857706958938) (lf 1062970465587003452) (lf 10551960982613441822734)) (node (lf 50033081294923) (lf 774711499985092648) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016073) (lf 107758515421244) (lf 16712016073) (lf 16712016073)) (node (lf 3244363) (lf 7453367392674450538516) (lf 3244363) (lf 3244363))) (node (node (lf 129204361732267) (lf 95663954444304) (lf 134155988795496) (lf 129204361732267)) (node (lf 12396644407632502292496) (lf 9297942734051098345516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16846315699) (lf 7674584199774221926408) (lf 16846315699) (lf 16846315699)) (node (lf 3424633) (lf 882795691481989156) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13356032135) (lf 10939367452) (lf 107763548586026) (lf 13356032135)) (node (lf 1387172460931350548) (lf 900819985864507416) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 68725987057755) (lf 102261024456762) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 8117306059743079727116) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 115460667506835) (lf 107214061436974) (lf 11945869362) (lf 115460667506835)) (node (lf 47834058006599) (lf 954858784151683100) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 891787499385962504) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 127552744914956) (lf 3309861) (lf 3309861))) (node (node (lf 125905692565637) (lf 116553869885456) (lf 115461874925636) (lf 125905692565637)) (node (lf 44535388921925) (lf 7379517376979811090472) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846250187) (lf 1044943972181205062) (lf 16846250187) (lf 16846250187)) (node (lf 3195219) (lf 114359142055956) (lf 3195219) (lf 3195219))) (node (node (lf 59927477723179) (lf 1117002666804314128) (lf 59927477723179) (lf 59927477723179)) (node (lf 133604958691475) (lf 981879282807177260) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028069) (lf 8707610875103090622472) (lf 139104933028069) (lf 139104933028069)) (node (lf 109964249595939) (lf 8560199067492894195748) (lf 109964249595939) (lf 109964249595939)))) (node (node (node (lf 900812293645844612) (lf 878304193193394216) (lf 491568) (lf 900812293645844612)) (node (lf 33539064487979) (lf 113254932774936) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556701) (lf 1135017065582264392) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 8560054939110678544396) (lf 2056431) (lf 2056431))) (node (node (lf 1677910023) (lf 981891933633462330) (lf 7748569357542543196210) (lf 1677910023)) (node (lf 8486466157489704943750) (lf 102261024309276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041038983332) (lf 990868890211549196) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309873) (lf 90169885884436) (lf 3309873) (lf 3309873))) (node (node (lf 8486322024707362447522) (lf 136347495137296) (lf 120959567364166) (lf 8486322024707362447522)) (node (lf 59929625468997) (lf 9150485872852442087464) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980484269) (lf 1062977062656868447) (lf 16980484269) (lf 16980484269)) (node (lf 3195229) (lf 747687701318516772) (lf 3195229) (lf 3195229))) (node (node (lf 95119165653132) (lf 117654187327504) (lf 95119165653132) (lf 95119165653132)) (node (lf 64327672045589) (lf 1116987273641721900) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 97865662087176) (lf 16712130803) (lf 16712130803)) (node (lf 13086851088) (lf 765703200144965670) (lf 13086851088) (lf 13086851088)))))))
set_option maxRecDepth 524288 in
private def p33164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbfa17dc2bd05f50be615e82f886b30afc1ac435b857e0d6a1f4c2c107d14b3e15e92f8a59b13dc96752b1829a4ac2268c4d125994c5e27d9278a51f05249475247829e491a8f8c04b23e11d0e0278742a62b13b42f453138b1a169a988c03f00f54c3e086930d8f161ade3e086b6a61705f40c18515043d4c2606d80f8a60f163410f46cf8d9e04fa0c0c4b509e24bec0c0530580760b32981c4c10bd11dd63c887748e1b1f0438653018b1a168a0b3c17d02fe002c25a8166a5ff13d416d52fd8aee15ec26952fb80b6017c19b52f980be146c17f42cd85660b3297bc013097602da97ac4c30036498a979cf1f2102048c74852f1a5e20fe41fa8f44a5e33d94200915e87cf0b041f3516187f24582977c4eb0a8d4bb6344847325c61e4c09786cb8e3a1b2a147c639051d129624a84a4a5d7011416c52e98a22151a973c5890b0e134a972c78b0f7f1f043df52e3892a11cc2504d95a5c6365409381291b0136566d581231b294b8e6d28d8d024a382a970c05b25bf010403d52dd89a62f7c928528789fa4a1a8d9cf7722e20fdc8d943e78b820f9a96dc57f0cc54b6630582f308690f9e06e83e6a5af494495f84d2a5ab0cdc19d839305fd4b4e54280a312c94b4615f856309a54b3e02481fd016d4b36261801b03054b2e021805b00f51bc638d86f0a593014416d52c781b60fa2962c013003601ea961d2bf2583016c0c152bf8a32145434152bd8582036c1f352bb8c720a4295cc2c107cd4ade3d1869f8f0a1a7a95ac14b0a2205fa10ac0b904294ace31c8292a563158c04a81caa3971a142e6865282d3052427d81689d034ac47408e7703ae3aba740d1cb03a63a02958ce751d0a077c74a51df83d2477a957c21d0b2316542c884d285930acc16452ad828a02240dc52ab86760cdc1cb82fea553275458180a117a14a9e9539167061a451a953c313060e4602951ca1f12ca028452552a1a5424a8c75c83691dcd4a8e95092a306ce3af2952c31309b60b32951c36d25433b34764837f1d654a7e1bd837706ca453a94ec04d01e137e60cd818f1cdd377e6ef8df9032238da94dc36f06d645ba94cc03725214a5e2d985b7051d4a560a2808f03714a4e2f585b508394a4627082ce8e4f1e14393528f89fa01440b3528d89f617a2945c04902c14a260248168a50f014405b51e78a36479a942c4eb0a222f7a941c2b306ea1384165528189be192c2b9527f97be1a0a93ec6250d0549ee04781b6a4f3052402681669f0706540c78f82a0133e6c0c59008a4ef03741f54267855a099a34ec69d0e4149d627880b6a4e700c4165527184d6479a937d15707063b42936c049016d49ae04983568deb1f5c37a5269892a128c09692678f1249963e786c297bf18d431984d282cb11845ef40b782920592059c0b3001a02da931c14b030149760498358a3cf052c8f3518fa17a0da4854515da31e457492e914aa31f463c1b583691dad463e8c783831d8549862af835906aa007c31d84d2a4bf0464221525d86e20da475a525b81260d6a712c63b07b6114a709ce131c4a0e0c6c85259a4b245741c08ed6a4b30dfc1c28eb4a3573b4c8d5838322b11e3e3c8878ea4af18cc2ec8662a4ab18c408d8284a4a71904928c5870d05493e3218682a49b013c16b524b82ce01440268424a493178433252478b82037412052458b62134c30085eca487142402c82e8a48301cc36d869d8f921a7291fc58d0b4948f602380f0a47718e434152398f561b7291bc76f0fae1aca91ac19902b148ce346871ea463065c0e88158a45f152c2b7522d8a9a07842b7522b859615cc914c7230f571ee43d546eba4521baa39dc73b24531f1c38f52278e761f1c36c52258042003416b5223802a003403e522189ca00ec20082cea43f1664341521d8b7e190c121521b8c1e10ca90cc13f09421b343eb8786a42f0ae42d580d507a5485639d87c70d45484e3108682a423012c16b520f820617e4087861d241b1aec3c887c4a417162c2d252098b1a0882903c63708a503ee278816281eb03ec00780f4810b02440564083810a002c0414575857e481a2b8c575095215c2903c563012a0d628ffc641051d1b8e8ff86e2a40b165c1cf52038b2e08828eec59707451ba60a791dc8d331a6437447338f0a1cca395c7c70e751a36346872aa40305240b351ff8f8e1e723a1c2bb0e8547f63e386eaa3f71cb439e4763829206740b346938d261d8a3cfc50505cd1a3e347879ea3e313bc8f8472d8d1e1cb28fcc4fd23d947de39f87b90ec147d62b991f38e761f1c3d351f185760ca416b474389f2106416d46978d2e1d0a372c6e50f921bb28f7c7c70dc547b60a48168a3d71e34357c7b50d5d0e1e2b480a5070d47a62d284eb0b4d479e02f8182a3cb036412045f1837a087a2f5c5f1097217aa8f1d1e31cea07c482651e383ce07940e88e80a3c33fb47d181ed1cb9477e0f681d520b5477606c85b70481476e1c19114a3b30c141898e1a82b305040ac4e999d3239541278eb0a3af3e64127906ea2670b0415f82bb223e44ac899914106ce475621d8918a3a70ecc1da83a713e547460ce8206a39f012c16d51cd808e03e2016c02d239a00ac0178e3ca39b00b46ce80351b0100b601680330072360a8e5c1f303d6077c73a51c983be07ac0f78f8ea38f471c77083812371471e1c1837f1db9) (ReplayFast.packedGroup 6 0x3dda3a6d3790e994da69b48108a7b71b2c09853d98d921c5a3e9c1170c5e1f4c09853d78d6e1afa9c9c6cb0ca5128e23c84a289671a3c259434b87220e3c282939306954d560dd930a81c7038c9aa53d58d1e1c829e9c09503914f4602592fea79f19040e18292a79b4a6c98c53cb808a0b529e4c57f0b494c7e98f812ca74f039c9d392e2a78f036407b518fa31e42329e2c4c70bd94f0e27d8162a7830bc41d053bf8c6a072a9dec2ed06614eee073812c8ef71dec3c453b9817603329dbc57f247d4ed62c585a6a7671774973538583764e129d8c76f0f0e12929d7c4f10a8d4eb60d99383822e0a849c153ab8202043a366c6af0d991d2e3bd874aa75312949d3d30d02211ec635387b0a74b3a4474383671d154e8e1b59096a743181c341539f867e4e762c2838ea73718f414893998b761a0a109c58504254e5e02691eca72b1a3c36d53938d2e1b429c8d39107020dbc8455391a1260dac857538f8ac207329c6c64105254e2e357878d093d4e269238456a70f11e4343849ca70b4d0c33f8292a70718bc143538188ae491c148537f8ab2071a9bec1e51cf54dee39c878ca6f31dc4215537780da033a9bac06d26e712949b8d30d021d4dbe34787a8a6db012c16a536b80c605ac0d853698d6e1ab29b3c11726cb04c49b1d2650f12127a9b0c6e10e514d7e8f584a4a6bb1bd435444438c620cfc221535b817a0e429acc64308ad4d5e2a185a6a6ab044c09753538afa134a9a8c45708aa0f5c249534f85be4d362fe810708554d2e72d8e7b03a23a329a4c4b904814d1e02380aea68b02ec06553438376087a9a0c6c50d6e0432367d2650d9d1f4e32a86cb8d961f4a99fc05b24c54a96952849ca67b1444931533b89ea0b4a99cc4f702c54cde28d82fca66b190c22a533381ce04ba998c68108694cbe0219200a65b499c098532b822e04c2994d09306ee3a42993c09301694c961ba8e86a64704c4933849ca643010c942531fa4ca1ad298ec58126014c2e2cb821ea5af13bc16952d58d5e1b1a961c6930e4911063168440a54b195494dc79b0f114a668f580ce8de3064c7d346d38de21b4a948c04d250b13c4900527b8dae1e1a939c0090da1498600a807aa4bf162c2d0525985da10d2928c0bb019d492e0218160a4631a1c915c4792631486674990d503c2412a8d5c58d04391c6638c8792a01303742e082429f07052c96b47dd857e4b523edc49524311f66159922a8faf052c9854181829606023eac14b25851f3e0a4924a8f9b3e0c80444a18d1212823e4d25923551f1e1b8929a8f830e0c94c47b980624a923dbc63524a10b6e15f82da842b0abc10a47b582964a123d9c2b325211e7e15992728f23154493d4785892e497a3a8c2b50f3d1c7615f9260869b13749184213855e084a0dcc145037106de0a281b685d30adc1a642e3856a0b8a134c2b505d105c615682688287050c0b8416f828605ba1a4c2b706910996156826484c70ab4131428385560a0a10bc2af042d0b2e15982ca858f0acc16342cf85660b3a1e8c2b907a10b9615a82e485cf0ad417342eb856a0baa1e6c2b907990f5615c83d4879f0ae41e74443892e110a1c7c49b071d1b0e38e86c28e331c7438c47118e3a1c4235ec71d0d7904fe3c8813e8d931e44364471b8f221d42358c7910d611aee3c886ba8dc31c6c37046a78e361a9a350c71b0d4100263c280088eb71e143ad46a58f0a1a923a7c7b50e9d1ce63da87388ed71f043b547058f821c123b8c7c10ee11cde3e087368f371f3c3e6477b8f9e1dea3b4c7cf0ed11d1e3e787468e2b1f3c38a47038f9e1c0a36bc7d70dad1a563eb86948ef31f5c3bc476f8fae1dba3a4c7d70e911c4e3eb87128e131f5c38447998f661eda3c1c7b30f0504763dc811c8f031ee43c047578f721d5a39fc7b90e7d1bf63dc86fc8eab1f243aa46fb8f921bea36ac7c70da91a2e3e3868a8ebb1f1c3ae467b8fba19ea3cbc7d90cf51e563ed867a8daf1f5433d44b38f2e12ca36ac79509651b4e3cd84b28da31e64259413f8daa04fa366c6d3027d1b0e36b813e8d7f1b4409f46958d9a04fa08ec6bf0239002634a80088d231a44004468b8d160022251c49509461e243e786c3022e04bc3e6862f0ca61e1c3eb871304a20a1298dc04f082a4be2144c2ab05110a061558280850b0aac142428785560a1a222c4970889110624b844088531264214442b893210aa1c8c49b07210d1e15b834686970adc1a54345856e0d121e9c2b907a54c6624a84a0893b125424e449f892a127a97fc2bb25fd4bae15d92eaa597067c96552c182964b028e7c2bb239d4b2615d92c8a5a3053496852c785824b1a938c51b24e14a260a49288a517052494552958aa24a52935c2bf24d549de2e09276a4b70afc92d52218566488290ec14f24394956155925481f7052407d525d857e4972921c2b52485493615d924ca4230aec9084161829205820b1c14902c507160a681c4839305340e441c7829a071a16cc2bb05b10b5e15d82d685ab0aec16a52f985760b6a169c2bb05a50d7615f835c86af0afc1ab4355857e0d528f2c14f23c90f9616083e48307052c0c1417f829605fa0c2c14b0309072e0a681ca847b053c11e4241829e09021f5c2c107d505f60a5817c85fb0af417e4245829e091211fc14f047d090e0a78242839b05340e642ff857a)) (q (ReplayFast.packedGroup 6 0x3c0c77d8ef30b56035c0a38ef906b60d641c9843907163bdca6c8505061a015c3af872d05cd051e045854b06e231d41868ef705f60bf41c58427069247dc1e84067896e12d415c875d00ce3c0c77985ab028e035ca6c83d10872109c1ad82fd1df23bdc04580570d15019e26a84b700cd1a96045854b29e5019e0f8819902b21b7c35281411e5e1d7415c80d729b2019c21c835b1ea91a7e6ce8db104aa369234cc00f001a002c34f869904b2370234cce110d3209642d580d51fda0944a7a84b7096a3ed47e0875f0ec21cb439f934906e23ecc1ac839307163ec4a77c505061a015c1735349a9ea3ed425a8c75061a3ec417d94e707163ecc045854b06913f061e883d3084e10e417e835b1f6253bc7d9469984b21a6412b9349032653da34cc4b509aa09642d580d50972095c12086990eca1e941e8842705fa3f04a7cc505061a14a234cc2610d3240bca7bc26b1f014ab62a681e1255953be1b8830d18e950061358182a33318e4331502f8a0e5002708c25904ae395234fcee323821a7c6e482531c211a7e06a84d500520ae4a7a8fef028207c40cc81590db21b7c35280670d3e46a2033c08b06e21a2c054806718e91a7e014819909aa056436f869f0db212e425a902f061a4664a739184a05f1d7406a8199028200a4007800b05720f1c5e994ef00aa015c8c282fb05fa0e4c1cb8427243640bc1e881850b5e4d0c12290fca9df53bc34554f586fa0c5463a54f386e20d22a78c26b048153be63a809b00e51d461868750a9db3db48df82591fd553ae1c182caa9d3183c21b54e7896e12d41c982fb002a0d62a72c2f905fe017419d51f58116152c1b891f50691538e0e0828ca9c34b0c16754df83120562a6ec447258d536e00e80b0a9b3035c2d783d2a9af197ca6ac4f30bdd534e1b4854b0ae553462ab8580a8df13cca3754cfa3de05baa66c54d0add532e00a80b0a91300fca4454c9801e007405754c7859e5316914856ea9870c44a5b54c183e20562a5fd2390add52f603992b70a5152ee2828528a3f747ec1a454b98b6a134aa5bc031059a1a7403954b5840e07fc2ac81cca94b00aca5254b3801647b2a58c4bf0b0152be38686bea95b040ca1694aba41a0432a54c55724b9529e279865f0bcd01d602b8074a94b030c03954a3898e17a2a50c00b002e03daa4fc23f047a130400b8184a93b02440e6452b8ac602540e644b3896614aaa4dd3950a5152662a686d4a92f002c97c5495833a49e2a49c4bf06b152463498730a82350448e98c8507562772a47c51b00be0612a46c53f0c51522e2ab925aa5d70c84975548980fa521e00a80aea90b0e4c2ba42e38a0a0b8aa41c44724b5520604580aaa8ff13e420991cea8fb011416b547b8f5615b2a3cc5b7047d51de27b81fd251151d600e80f6a8e709fc2a692aca8e313b42f6546f8b6a197c2f74269861a141402b8268a8db143c17e546b8b5e035c1e8546988224c22a33c045065a0b5aa32c04525f1518e2da92c6a8c3010ca2fc4fb2401517602d817ca8b70aac31786d6a6c34d840ac5459829a052c10e54578a82168a9ccc5bf273109962fd823504c9195631786548be317c40135455814604c2a29c5dd0bca16429f6c21f044206fc0ba84d2a73b02f49ce53e58d02168a215c5f9020610aa3b9c45f0c5a1a1c9c382a727c91d3e05d93ed094919be05d87730ede1d3c3c383910cde5122a28c64308a54f9e34393e6822b01b41dc93a8813b027408a8130a89f045c3178284a89b1834138544b88ba0cfc1d4918aa7730ec49dc544987721292a23c4790261511608185f90851510e55287d314dd510627482cca5374a6c32b47d385421f4aa1fc4a50e2350dc3888792a87b17ec30b543b88da119c664543982321184996d32d263150de08085fb02e150d6a1a81f103da3e9aa1ace9303ce3982a19cff721aa07947755431824e04a47244bfda8622ff42308ad6a863117c23c8ad0a3c34784a1881f103ce3a3aa18d0cb03ca3b82a17c2a1254950b62fc8618a8570404a0e519ba5421f1c8a78383233550a6081941ca84f465c770836b22d1509623a847708ba2cbaa11c3d7085d5086a10847508f2285aa10ca8708ee28828e3d1c722c94f2e19593caa83f11d423b846f16495076344937293eb507450283a913e950761db83ab19794f062c593c0a3d318f432091e909a5506e03693aa998328241d88cc0a833165c1d054179f323a140ed9042a7bf041c9ef54158122504e2ac81c8a8230ea41db83b313ad4f662db85ec9ca708ac0508e52850f045c3188461050e4f64098540d81460edca06540f81760ec4a06d38723d60332a05c1070bfa04fc387826682f305e411046cd8d9a03329afd35f019d502601f80aca80f0f5c21940c1822e0aac060812b017e030ca02c6bf0d6e0422060c6c50d821adc34a80c10211500e27985e8a80301540a153ff80da043a9f8d24727e208fa9fec12f026a04229fdc0e5025d4fe63168654a7ef1aec3875341a68204ca9fad3d9025d4fce9f98b31090232c29f9c47908ea2c5a9f8c5bf08a54fbe020807ca7db0e3c9f5c74f0f1919ee083867aa7d3036411e53e7a6324f9694d86528cf7126415585fd046a099c388867aa7c702ec05c8c24a54b1a1c9524173844205cc0bc827aa7c30b0415f8450a7bf17f413353dd802e03c29bcc5d501de) (ReplayFast.packedGroup 6 0x54d67f681d71f291a7602a869c8dc7141ca9a86e30a5153ce6d18dc8a86b17440758f70a3b31734a7984a4823b17eca1a40e99c5a476470a40d38b9a1a1405d849b0c321f143dd86bb0e3604fca2d86d7021a043c1c780d3011a18b407280e900ca047434855cb8bf6040434484a50f16572635b870d0f7e572233dc62f0cf55726ac7810d04a21862ae3c6850b9a18627c3cfeb03223e1aae2c6890949490e0c78f868e670da43cf46e582024dca0b7c6e502dd1b9e37387332485570e03680711305530e6e08fcf060e3f629bdd37b09491f0e06494c28e73187439c87c2ab831a24ada55bf81ca56f698784a4ab77043409a812aa56f4adc039527b8c6249eaadcc0e5268156de34086289bbf066c6ef55b5aa3a1292ad9c0eb1599543ea8784a4ab6317ec30e55afab5e3f441b68fccab5f0da41bf8fdcaa1f1e2c2fd950e8d3b00c434e55ad864e01747ae55ab865e020a34ec0730d3a1e7aa7ad2e509494106820818f1c713a9675283691d453abe1b58eae843312e425a867f29ea09ac1208017030a0864149554780620c4c02a95352a8e01caad4c39524b9569e0819372ab4b017417d55a3a9da0b2a897c04d02c13b5e89781eb03d23b5a897cea703da44baa7ac67f0521516625c84b504d6500400b82448be351642f853ed8b224fb2a05c499281547a633f91e88fb313843ec448787de121aa1ac68529e94e961b493a4a72b135c9ca466f875e19ba3a7c3b10e9d50cea1a9432a6f311fc9bc537587724dd20c0c4fd0301128e14d84a2ab3f5684acf555b88c2556aa60c0352981545601b9514aaaf136caab54d389c2534aa39c1df28e550ee230943aa73f02f49cf44438236110a0b3c14902cd128624a84a0ab3313a4ad154f783c25662a37c40928dd48d60179234a05f064c817544f8b1653da3e0c2a1289d0ace15987c08f730acc3dc4791828a1e420d6c043035950560fd9414a8c71044a3153c187864f02ad1c03d05955686114822710ed567e3f482250fd95676008801325cd566e5c183b117115666044854d036d565e223835aab2b183c21a55938a161434341546789de519aac8c4ef2421563e2fd8266ab1b024410f558b893a56269f58390835b06b493a558780e2043aac2c6810cfe170c9735583ab060c441859146ab07386c1818e14ab0306bc04151d38a260bea4f1d1d313c627ac1d78c9a93c70ee41d689e2aafb55f4abfd57f018a0324747557f9b26031c6f9557da16e55ee70f80c31da1444e8898f2f048e3bfa889c25304923eda7bdc1a901053cce7bd911304b23cca7bdc24f049a3dea990c1ad264155e69cc8242aaef052c15e851b17bd20f62309318907720ec41e84d2890f0d9c21d9529090e55d63c08760aae755cc1bf8369224d55ce88d836d222955c624a8499199955be50f80eb164555b66e08dff048e3822ab5cc3501722812ab4c23504b9559e2d395658362558e2c48184aac3163c269555f8cfe1982aaecb4300d626a2aadc11902611dee3bd849eaab31a24a1653b18d124ec4a225557860a4c12aaac1fb0161554e3df8618aaa316dca78554f8b6e17a2aa6c4dd0a512c7e58f8b208ec713ec3b1554b801a47b236fc7330dbd552601f8091015d067e0cf9460aa8f47bc34d5545898e12e42c0554381220722651c3ef06ce328aaa0c4f5242154fea64929ca933051426b949899ab117466a553da7aa0b2aa9dc01d01e1526ea4d8158aa7303640785537806a13740f2819702b14b2627e92c8aa430e34a9045258a4a1c82a9ac50700aa064c0b7523589ba48d2a99c4dd02b154c62ac81caaa5f16dc20b94d6aa5b1acc087552b876202ec9af52ff809e4bfaa94c43b29b114963478524aa4f16dc06c8242aa4b07e40b4552384d61ba2997c1a9265d548602c850905cd547e34493192a3b4b9430e551b82061a1ca8cd30f263152c625a94b0aa2f13d498d551586d60b3aa89c32b28f90d7604a856306b954462db8242aa1f1efc30e550d89f64a22a85c03d26c20b3aa84caa30b9a2a82109c0bd042505a60268168aa0f002c25a82d6aa0b13dc93c550381b24a7293bc2c124ed540627b932ea9ff13dc9cb54fd8aae0d52a7dc6870cad2c7e592845f163d531e3218292a74b152c27094c6a7234e449d254f988ea18649729318a66f017c99b54f787860e82a7ac49508e2172c25094f3a5ca1862a76d3d50a514e560cd8528a693151c2c5927ca3ef1444a004fc18f2e3ed638a82849b73076c6f44da39b46093c1288d9c9b47368c12c8db89ebb143c17d469f8d3e3d727d8c6290d0216827b1d49107993d76022804f1b513d4631b844e994710ec6514f4d8c16134a77dc55706b11a7e34f8259008a01446e04ef78392384625f92629b4b158c1ad4751a72a056234fc0451c611a660cd8faa828f191c2b840a981160dc40544067a97e0562003c029001e003400594ed0d321a7c0038e3d1ca2095472040079ede12e425b84d5096a019c77f94f5033207c40ac86d90d1a001c7b181471eba0d641c9838b29de3d420a3c19903e2056436e87ab07a1001e0cc81f102b21b6c34786dd0f56001c1e894f9028d0f462a583710add051e1e38f4d05fa486c12040078b5606640f881590db21d74346835b06b210e41c583d3079a001c21382fd0ea23d3a033c4b709aa12d403386d9028e0664a604147a9ea))) (q (q (ReplayFast.packedGroup 6 0x13dc279858b09aa02cc11b4283875e0ed45ec426381c62f841d58bea846f584c0c38d9b1cc63afc0d18e051ce60d7c1058ecf0aea3a0a071c3b1076e2f62032c58b00ca038c56080b9074e14ec524823704f2292a11bca0d14820c042c1868928921e1c3a48391147e02cc1e280a32bce08661868ed4811b1c2404640ed84f22b52071cac1074e01945248a0d04f2292c344853b147e162c520881f103602e40c3867f0b06028c23b849d2b161e1c3c4878d0e924994357939d01960d0c03180e3149a15ec03a82990cc628ec27d8219036101d602b80750265038e02b82a72bb201d607180ed0d161a6c03a408d8e26098c105828280cb0e9c560806504f22b5456995cb04e62b0a032d3a700ca09e45ff406581ca02e42c58be101462fa41398bc7020201949b480ca80cb02e40348065117a230407284d50b06040404681138d660432046c5fb0202126c15787090e921a54a1b8267273a0e4404681130a1208dc1a09272a74f03949d3827917c6583605195e188ee4ff409a936302594ff6987849ea74f039434495cb2752030c5ab847704e62f0a709c0e5054e57826c0c4730d122d5c06193a695830e9c2c68ac1146d2efe1e285a89583162c2c68bb317620eac5dd8ac1014611dc5ab827917792d5e07286892c1a56f25a9c0e5144b028c8a243a79c262efc041858d074e08ac0a9822512aa26e403889bb12da02cc07280a71b0644bc6c043a7977e384c512858b131e262c4b482a3016626341d380a7177e162c1e28ea6944b16342c58227144a2d3c5a9806d075e2aa405d867f0b060a8c05080e501961aa4355874924ca0e3c099812b067a116408c845516ad3e360518d929c2716345df80830b1602cc7c696212c3e03949fe89a7134a268c1d395c32be6369c8978dbf09de166470955f38b160f129fec58d045201ac5d88baf076a028c6c88d810b3a44bc6cb81971b053e3605980830b16288c59e898316822cfc55395c3075e028c1e28d909db30394153938708f21e2c9fe8788977f14e476c85a9074a2efc2c68f8d0456054c1128955137626fc4b6868105460394053847702661b1493287050f12097c24e85c50d1258a27c6c58b0b1a1a04b138951131a25a44cb8477054603940538f8d0266266c9328789093a1a24af98998ac4f1a041138a2516a22aa45ac80a508ee0a8c0728f8d02662d749328789093a1a245ad95f38bbe18a25dfc58d2c4e588429c8ed90b5258941d2858b0cfe587c0728bbf134e2674af989b30cc613ec2ef85e52c3603d434493a90336065478055f3934a11dc0728647270e546c3c389ab0e924e749cf833d26a226b25dfc58d2c42587c07280b30b1619fc2c1822917662ec405191452be62efab13c5391db216a45a48a23167e162c5a0858d13060e9433f858301662a9c07280a3228a2d34af9c66309f2177c2f2961b01ea1a243a78e4f06d2390a8a2c2a72bb13b668a284b50b1a14e427a859b2c4e15ec27b84f30ace162c3408ed92be608ac11296298c522702af9c58d2be6089cadb8998abe756dc5ad4f8d854a3e344a8898f131a25a41d480e5014e57627c6c2a5044e566c5128b5115520294af94ed99db208ac0a98225138617347fc81911f193b66b1585cd016658a44cb822715522d4c5a880a107563b62b15cb5d044e266ab14c689054a1734b14959b2c4625a2acdc3b72b3558a694d8ed912d2029455851458a7215ec27b84f30ace4512b13d33f2b9a0cd2b12c9af04522eeab11c68508f24f34a7d562192a608a451b51458b1a162c34091450c52586e5a589b104522ef28a2d1452c362d228a2d61d0b9a4514153961f92d608a45605145a28a065c7e5561d936608a45df56198d125862b0dc68913062d345a08aa7076258662e6929aac2f041c214529b88f24e1c153929a9ca33c0c0f28e50ab670394ad9560780d650aaa79c2a329e54dae9b5942aa9e712943c4926501ca56f49d48135018604aa7ddd26726312bbe59095cb15dd2f165e295cb17dd3cce79996071f763fe26d1cda329e55856072810c9f77094412c8fbaac271734600556f81ca55bab08c6af01951d363a68390ac1f078c0f48e5ca46f48dc0874f4f9e8a3d3c1828f6cac1b04d49344e239fa6065470c4dbf9c46066c0cb8dbeac170404ac7532b853a4caa711cfe5032a388ab04c689287d581e7998f00ac0b3c4c0e88f02a54f1c340b840e9a54e03a2b01c0e50265580602b92b729754f5e9eb810cabff45ec1839156abfb142417555fb86d21eca920c02f246a0c3402b9240abf31a24087920d0c3157de0ac86dd0dfa08b2afad1fd29ed57ce07295d8a99f533c36c55f1802e01f282dc1e303ce074482d55ef846a2682af6c5fb0202034aaf5c67f0ccd381601e8e04a8f751ec36e55e9a0da37a41899062abcf12948f5d1eb0195467e8cf8eeb06d645ca8c1cf6d049a4422702d3612b3136c67179169060e460a6d1c1511b4636c41268e04abcb00e40ac55e381de4bb2af0c479270e57643c5878901864ff635b926527f9577e09a812eabbb028c59f55db85ba10d2aecc479270e575e9338132abab1a1c25155d3a59e086aae8d5cd00be165c8e9400180020b2aae7d00904e156be51580e5155d0f261e493b09fe737047f183111f9d3f86ad78fe11faa0d9c7f955cd80be498a6e2cdb303223712921d2431b81) (ReplayFast.packedGroup 6 0x16345dd80b9055e2b4c0728a49020219fc08987090d2a10fc13340e381c6209c21448a3914608a443c4a41ab422282214c6890b1a01944a98a37103a208450696210b164b9c1398a41076210a41ec8bed0f0e127423b8a3e97db160c340874926b62f1616e8436904f1634413961f12d6162c1398acb14722b0a413c68901c60394b13882717da09cc5e293190f161e2435b92650222043409a8101025a030c4cf4bc580ca2f125f6c27b0b12161c07280650cfe2f14aef931905321e2c3c486b724ca04440868135025a030c4d096470fdd2f1633f845908ee19942ee88b311624b9a413c58d104e26cc139858b17962fb451cc3b12b9522f623f936281c7557413980e31362292c5f88bff15aa2f242c580e508e604045f583b127f9038eaae82730b1a19fc07189af177629245698bc701720abc072965b020219c408686b30e121a54ac7843f822e22f2071c68901c6283456696531585038e34480e3148628e49b492e281c7162c0718bc51b0210fab0ed61d176955762c696212c3658942c5961f01c65572b10d6211445557607286892b8a4ea43c5955d0f7e36042e8861b0336260ab31c6852c4d598607a8f38aa3303ac2389518a61b4c3498c565f821a4fdcac753f981ce206a96ac11925aa4fe2b2ec4792bbd596e5f79653178d4b96972861aac4f0a9cb1355dfa6321e2c3c486b724ca577c086562788f21734a2dd62726311f2ea2d862f05421f2c32953f58f820a8408b93f4acb30bb4b1d55618b265582b2bc4590cc9042e23980e7093e4c340854eafa2523abc88e56558026008405a5653820217ec07585d1103556fe08095beaca30f64219564f85820af4217564dab1e08cc1484a4784e2486c522c14f05821704269443f9362572c4cf4429892a19fc2c18a411472254c52282ad020e17ec05d84a50e9e1e2c3c3833d0ee21b5c34a8429087e0f1c22b8a46917b08cc45e564b903a208426948c7918a231c26948c3917e230c2695649807e0202b23c2390521591612b8feeac8709447db530f81ce4c3c971563d82064ec4a1683f92b793e1660a87d58cfe3e143ea8f87ac7a3e1ab20d5b3148603bc506563d832e58f2b1fc2330b8558f60c490368c3f16d42f6461b8c3e19b430d47ef8fde1fb4269563b87b210bab1cc4d32c6f0f6490d563580160612b18c6872c6158ae2e686892c554da63c585d126d158ce27d81b0ac6311d424e562fac5e08ac11289c0ac5f2d6c1138998973717442e68b9aac4b58945a4562d84522692b15d6270939587eb0f8aa6ac53269c1d689a2ac4f1e2c3c487bf0f36186433a91caac3b26a41148b42904f58745a640e381c6209aa1cc0a72871584e1c28eb6ac0732542e88c8aaaa7174465a474ba34a455c182917a8887110c3a5939eaa6b039456a94f9ab962b0aa79cb3515f3572c57c54ab996a572c62553cd81d62ad282dd05b2a69302e61b8c392b96302a9d3c10127f91d3605e81070e994da62fd9552a6c7194c96ac6cb025d451627986288cab4f3432a5033814e580a7f2c33d08ad1d3616f85fd0e993e2e05383429f0b37040cb8e2c9d7f04047414ddd832e06246ee4e838d0e4dca739cdc3032e38ca45ec29117991da63b488bc9cc72d041d68b3c8637148c18d4c15832a3faa560c68508ea4f9c33a94f8917b3f940c490328ed3065c0c88f84880b066c0c781951f150e9e03683ab017603ac2e882c502221acc35a86b90e921da4357939d080a0dbc06543418d120452032c3a70a7601941a083a50b52159c2bd82790b1622f4507c9f513d922f62c58827117a271c1518a0f0d0a173432b895d0752258a507c9f70752281a4e3c97d075225da45ec9eb12ea27bc15185cd2c45209e4d389a5075226ba1a0c827074e09e40328341140a25944f680b312fe029c15180e5068622f450448c181ca392240dd4ab0c31195e05380e50cad0d06413881b00ca162c33f834112ba256c4b1894f05071a2405382a308ee12743c387890e9249943cd939d273e04cc141833d12c203bc4b384550912257a1a0c82700ca0e9c13980b3068227ac4be80a70546039434d8a07117b15ec45e4341ab9625bc1a089c6904f0e9c13c80651362254c4d795cb04e6267a411c2730c3217ec4ab481b80ca16344aa899d074e16344df881b04f2270240dc58d137625b41a0c0a7013b11dc5ab406580ca089c04e858d0b16086610c8c1b0756308a10cc3b1076e305204ec065044e0e9c2c68341013a09e452d409d80ca089c2c68341074e14ec0c38a5900eb162c2c68a550176294c0528823104e160c3448a0f016611dc03a958b0602579c1e2821880eb02ec05282a308ee562c24e87890f1a4994357809d00ea032a1a0c065044e0e9c1a0881b0b1a09e461a481b86820194113858d0166206c05280a115b5206e2c6881b15c215ec15180e5117b19fc72086670cc6207e20b80f490372b840728c1b186e1a6e15186850b9a195e2b4848102661b2c32b434180ca089c1d383410d36089c2c5858d0546039440d80a104f230749f1847701964b54099481b81ca16340618279183a11dc9b181328d37163413c8ae2868703948a2434180ca0e9c113858d2b96098c1398ad885071a2415285690b9a11d432b42638d1253ca11bc0a3158d019656083a70b16019406480c704f2038c13182830a760e942d4857b09ea)) (q (ReplayFast.packedGroup 6 0x73256cc48108da32b251cc5e52abd27f62ad8358938f16dc94649c1ab3627044c749c5809e103c97c49c1875226321d6c997075a263a4ddc06502c525ee2ae81c892ef08d49ef497188ee2e12470d2bf0309235e2ad925c8fe7107421285b50bd11c1652284208e072c7459a8b0915ee2cc408083ad1d051bce1898d928d97039431646bf8d0a11d498c469b8752127a141c0e708fe048634395de80eb01d409080e3044e253c4b1812101c601d4113896512b6162c4ae867f07520a0a03ac58d0242296c03a8a588caf19fc33185698b6e4aea03ac95501c608ac2c58a55076219fc34080750166487c2ce8ed68243195c09080e30ad2089c504897f13da28142c58a0f1f1515a62c686570242038cb1789c10b1a30d42c68c390d0e162c61283b127c6038c2c18c1d08ea15a4052849d2b161e243c682dd0e8e1abc1c480cb0586018c0368c130a860cda32bc58d0242195c61a89c10b1630941d880e32c5e2b8c07282a30142019447088e325ce19fc1398c090202098c61685dd0cc602cc2cd8ea68caf048407182270b1a58bc4bf80e50b16281413989cd0202283c4f6847727f9098e23993fc841f27144b9812d81ca1a142e693628243162c2c3865701c6098c113858d024227cc24d80bd01c6089c112899712fa0a8c07282af0cfe09cc4e5812d1efa27440da82351e1e4fa4828412d9396040414992bb03920254119924708ae582c500870f023204fa090c2630cae083c2c580e3044e0194090896f12ee572c1d4897482431a24113867f025a039415195df024211643f987f513924ecc332420f8b12161c0718227044a019433f820e84bf271c4ba420f8d1209cc4b487e90fd604b407282a309a62644aef85dd2cad07d624a927b1079048634487ef0f164c6422c86f3020217ec24a82af01ca097c08685c50d66557c3848567286e582c105820f049e1afc09081f48caf098c34d86568c5b18b423681190d95097e072861910361f143de81350d921c0c09581e504bd195e0718227140e038c2e682a50d0a25f432b89ea8d371a6c13185870b121c1246ac5cd0d12516a382c0e300ca1c123cac97112de18bc2fd8c0a8e0b1a2424a8227044a0abc2c187e5130225a43f384d30e0a09cc4bc896f0bf61fbc3c58795263218b422c8e2512f51a6e34d826291a7118408c87da8d37038c1138065025a1a2415180e52c4e577c4fe88111026116423092e71c4a280a131c69b0b1a019413188dd11be161c2c5858909a6308c24d88d3180e04044df8ae101ca038c151867f0142099c60692bb052608ec0e48091001a03c472048d38b1a098c07189bf045609cc5ac42638b1a098c2c58add11a62b64ae583a915b5234e2c68ae504c7163446a80e300ca04b42c586890cfe0a8c07295df08b211dc23089bb1472235c97388d304c61fc251ccc05137a28e46104c1988ee4c8a4ddc2c1057e113c46d48d79c4a306246ac27311a9098e1d8826291ab038c34482a301ca577c23b89bb04562d4234dc58d11aa235c34d8ae112da162c6134c31820217ec2e695cb019257e2613cad914722b72605c7ef0f291a6e46b869b01c52d7623c8fbb288d1a6e5ae89bf186e0284072869b18352d765ae966313852d762c59663184e0ec460548d791ae2b9674080e291af019446b88dd11be30dc97386850b9a0394a5696371861235e07182730d12589c5ae822b138523562c680e30b0639447c2858b11aa2b9456c811d15c123564de8c2b11aa235c6178c0518420ab42fd81010762034a7c2cf85025a30dc7318c069ca316340718e511d0309cc4b6822b155139462c68f8501ce09cc2f580f50b1a038c03281630ba23a04b0294151ca13e166159663185d04b6344812c9efb15740e348ad8aba4f4a096c473115a039c971930f03d21e2409a92650259398e3428e629d0303d42f58f0303ce3df2731c0e70b964d8a5dbd1df1d012ece1ed8456915f11dc93448ada61e04d407392ec8fdf04042fd95c88edf57142fc951c8e0b1a1c23893190f121e6c3c58705054a03ac2ea94fb03ce097a085d4e50661038e071827902151d3645788ad09a5042e2c696250fde1634b10858b01c6160c34096292aba0404085961d0bb61f547319651176e1d342fe95870d661c243b78171269e05b45d947d58d025232085c58d2aba04042c587d50216398e7318bae8217570cad0810b2c3d1f56071853f0b1a557408087ef0b160194340816301d6043435b878b0faa18a47c285d90d0e2d32b14c27501c5586e1d682df094a4fac9ad55a1877258a2731c9a304522cf23a6cb49166e2d04731874c9f0b2d049b489828fab3e140cd87d4aad3197c2c0555d97562ce4114899eaa6b0f842e1536987621292520c1951bb102360809569046a023438048a3ac5a2ec23f7c0650b0e16243f7858d114629025dbc9ab168a08a45db46cb825e1b2c8e55363820217ec40d4a418b12161c2c680650fde29049734f838cfe1a049738f83029e09c26c0c6872a312fb634380e52cb9209e08193d6887f150c2d444298d02044e11c827081c71634071961b136209cc5258bc902022ffc2c58beb076212542c3858d2a6a2b541338113179d099e14c80c082272b545258bff2a6a2f24080867f05220a4c92381c9012a115c5fd846127f9038e2c680e3135e58941398bc70bf629242c58be90936) (q (ReplayFast.packedGroup 6 0x162434095631766166c2be829325ce30ec6289351091e0864b28896c84333d847838f1104160862628c2ff263231425d9c0af00d30244100406180ea532491e94870a160184139956300d207f40d840698a1616a403a81f50b16161c92e898113ea039433f80971582521c08f85890d02558c0d8815b02ba07dc057802105264b9c034831d05fe59445d99351286a332466289b7854e18b2034cc3b01ca19fc98c8c51136e4d44034848f1b554c6633f868108b2115498c963b12db50ec4b68caca633332c2368cce9877039424c810304ce30ec0968c6e936f039403a81cf0cfe1a0498c8c5126a258ec24785eb25923dd47ab8f47136e3dda628cc4f18d23144667531981ca126408182672b72331e1538c6e80c3521c2c591d326620182560ca0701ca1a142e682a70c5a52b4500935113fd27d603a850b130207d459880e513e92606a43811f0afe16a44c082730402558c52ad549036127d613981f52ad6025c2c58cb113ea281498c8b3100ea335c15381330d8e1abc0658063186a32f43608749273e3344a43850b2766558ca6381f7036127de2b387d292db1204235847d198d208e2f58f70901b039462841f58a1601d440686890b1607d441183a5076e0ec42d48b0d0afe589c64f482380ea208c0fb867f0526052428581fd0b522604139880d0d1212943c587bf012e25b42e696272b8e17ec5758ac115cd25b604e8a7128424d9c510409da9e60274a55482384e607d42c5880d0d12142c04b84a50f1a1abc52a8063104507d603a858b101a142c0fa83a50b52159c2bf87950b9a097c15396228f2b27dc1d489ee83eb01d4406850b0cfe4dac0a481fd03ee16a44c08293012e09cc344858303ea12943c587870f121adc389926512da0abcae5879512de0a9c4e7536b84e601d4406850b012e07d433f936b12de0d0c5ab89cf08b215fc333538188de100a52ac0cb270202ec05c8a5495830a6c5604c9d8752256a4c0c15b130232729c0c689094a50743c6813b2c21208ea43956483eb253c13989570bf60ab4344867f0b06589c25289670f161efc41185c50ba230fc332895f03f61224959896103ea2562328c79b0ca14dae344936b287d32762c395a90afe19fc0ae92db193a199a406c50b012e01d433f880d12ca211452d88430b16283c54689cd154a15fc2d48667187e51fc1399487078a558c5d981a92a9208025d9c68115ca2ecc0d849cd943e19fc34382a709464e1c53787870f121d24932939d2ab609cc19e9381153d203640689cd00ea142c2c58a0f27c6161c04b867f0afe16a43338c3f2b5211641399487023e558c24f878d0d5e032c03181b102b605740578021193b4b9c72085b508ae12325d9c43302ba16d497349cd901a162c50782731399283e1db83b1193927362c593e30b0e142c04b80750cfe521c08f925d2ac6273458e887115c62cd457b8b170d0e4fcc08091eb093a54640318787164606c43a4815d273e4b9c5d98b2c939b03941a195e12955203604b80750b1625fc072880d101e19fc13989cd0202283c1a18263141227ec2bf8e410cc6179497351eba3d612723b7c6890edd55eea64923ca6cf0a649b3556781ba0fa27ddd41113c627524e1c0592bf926de2e893a4936b1a241dc95b49303008405747958d1212544da8795130126d607295ba92db25b44db89b5138608d43e04c3f8cfe198a046c5cd0119142e2cc850a977f1a04b2c95608a1706ac0d7850b00ea073c0c385430a7616742c3858b177d30e66e0830b1fb12efea43921124ba0bec61f8ed7282230e44ea49db8402275e0488fba9373455c8d3836923111f6e06d841a823f004400f80ae80c319fc3408061243e162c728859b1c362efcabd89b913ae277c4b989db13ba275415780bd02061a24a0884772b7a1f6c08f8ed0977f19fc3408061243e166c03a81fd290e09ccab340618b1601845df557f8a9a49ca736c23b018637941058dd8847739b41058e7c841f0a6c57d4061835601d4abf853b0b3a162c7288587030e073c33f8207040205340488f0f034a09cc1488061041e30e415d804b04764b9a107c7fd041e4b9c32b89e0aaff06ac2c58e510b3a3b5cac88206847708ec013557baafe55ea61cd25d1872032461f555f9fc655767af8259235154768898f38a90f002ca4354fb802a3c3aa2dca05141211e44bf420f841e277aa23c5b525194fa633f8456a7a714ec2be85a88f9728745328a8b150654245518a6d0bf6126c34287caa767314c66b931918da314611a93f48d972bd462a86cb18a1195623c8654a6f70e949b9408d81ca18bc0465323a6f60c6266accd526334fcc66b4cd5a7e632d49f98cd4a5db3aa4892836b22314aae0728f388f9712043e5527b8a260bfa934c36b1e91302e33f8663181617b28bdd17b08ad477e2db8240a2f711541ee84929f7719fc1488f0e9873370470e8e2f1c2a138c61c4e1b9f7645ec18a83091c3545ee716830b23013eee70f917b061a46927c5d16b049e439a7c2d13722320c4c7044f0f8aba073276bd5832bfe387a740ce1f22ae0c4c8d24e518a260be2720c67f0bba198a61fcfe3234e45ec8c48e1f22ae138c1838c3986d23812613c103020230fa612c50720551c162db8704982705340a48202981719fc2448666981346248ab91a11946468a572d2ab0a260cda56ec2050522) (ReplayFast.packedGroup 6 0x3b0a560cac11ca92c76749818d1ccd2bde27b80b695e70dec1c0908c95c73e8485d818d201d21264248ae295e3046408b8b6a8de314540bf46d38aa21b4c3c84405880a1bc2576c4072591098e073826283bb2bb40ee484990923e540f08e5c95db07840f88db495c741a477081db1fd92b861be83631d8d07660ec8d8695833efc1b58fc294b7082c52d4405880a37746e24a8f89ca3fe2546c599067529b627084db1fed299e26e84e309d245ca532c51524c5296e0c9954694b343342008f1c9433011c20593088de31bc46fb8a191b6d1bc652c86f11efd29660cc818b202d295600794da943306640c68dcc94230fd49d24a0f9be6404c4fac18b1f4527368509091060e37ca423c847216d26fe8508df3061a43224b1cdf32192064c809496192c237c485d8313211925864b0830f062a37b24b0cdf7062242524aecdf31f46066486449559c3e3f8c0c5903083bb361c0ee8d8291a736646dc8dc6909307748f148479be60c4484847c78b82559a3cad0a121220c1486447738f2a1dca3cbc36306ea422a36bc7970dae425418190a48f2f423484e830521751e568e4904d03b23ea23b9d043210a07747cc474fa7d64e7238cc011003e02d238bcf6707ea3d1a383c11908c204ba381c4e91c091c068639091215a328c86046d786120c3c84446d58daa0dcc1b091148dab449c1af911a8da30af415d83368d970af415d83328cf7037421046578582004c15d80250c5b03c420e45cf8e8e1e222e3d3870e324e0a2a7d407091d128e1ed8492872313ccaa7434b8d124762170c5cd0d1253d4aac4285860e3ada12ec55b072a0d5212dd58f026a0a120fac4890cc10486950919b0f8e0e141c09152820b20041d487fe80c34e7c9f5869a8013002403a80610afe0814082867f0cce304c2c585890b0e15d40908f0f03ea00842468e4109a50486139857f0cae048495d8025048108660518c18824315fc60985890b0e19fc08292db0242134a0fac07500c215fc33f810525b6302c09fc5b508ad048633f85b7052104160ae857d040d027611a813f0e2e1f02046c14d029207fa004c58b00c201d433f8009011a2a844b18a1d15162a8ca848a5903ea0a9c24d82af020a0a4404e83a5018e4f4caa78eb0820b2a8c50e858314da04141398a64820b18bc34285fb046a1e5c38a87c0813b0abc24d82a70d0a19fc2c1827314ca17ec04e8a9b017a491c1488a6d022e18bc11a8fc0817b1a04219409d94ca19fc2c1809d052219ec536409d94ca19fc2c18233248e4f7ca05870f02321c6c54e8fe5071d0236004858b011a02f404e8b1b07562c5204ec0bd011a031c004809d00c20a9c75440bd80c20024046858b03ea027405e81050431034e2fc810301a504161398009011a0274030858b03ea02f4342810501ca1734a5682a70cfe1a04090829104b61b2c627940701ea17ac79e425b81ca0a9c31686850b9a52b4731850b18ce31a4a038c6a8243160c3408233248e097438387010e361c241c8960b05ba10dc6274105820a09cc626410581ca0a9c3168cbb0d0a1734a568cb90d02398ca038cb6817b162c5988cbd017a0eac65840bd854e09cc2c58cbd0936039403a867f18a604041338c6d052208cc92380bd0d661c04084825b01860544753859b040d02f62c186810e121d249ef8391178a333204ec58b19ae2ccc65f849b04e6039433f8c550202099c63782910466597a046c0090b1619fc5028a0712fa1a1407285cd054e18b4a568a0113fe09cc4e5808d298e15d49a84009813a02f400481050b16598c50c868726d21e2c3df95c70bf609cc50841058b16283c50f8a5b151a4b4c4e64009817a162c5108aa514ba2a3c3ca82af0172211c42481870b0600241398a6680131a249b487870e920e443c587bf0e9e12542fd95b10dae1864282854f0b8e173c36a86d10f3a52ec170830d2bce027c051809900120d2c08288d2817b162c4a7895512ca259c4ae85cd0d1202f464e867f0b064e1c25187730f0e25644b08749071e0a4419e8273271102762c581210e061a2404e89bf076e0ec4b138b0c937f1a242c585832cc630c44df80bb0e9e0cf413985832b8a1e1c3a4839105ba1a243c587bf0b9a50b4578867f0d0210dc923829115ce0a6c46a845908be115457949bf84e62bb204ec1210b161e5404e827329e51e561db83b1193d02763818689024203949d480c304e60272381c1210b161e545078e1315c6162c7098b1d0d0e19fc2c184a50e9e1e1c19e874926b60b743818543162e0cfc59689bf020209cc57b49bf9b023a0c591806308aa115c20383368e07162c58e8583161201b4b0d87032b2a2ca23cac58b19822cd4072960d196904862c581210f2a598c12f95cb04e625ba3cac58b0f2a572c13989ce824325fc504945b054e0394090414380b2050a4c0c06d022125b623f933290db1a1491547cb8e264eb2285c0e5020208d408b82672c1619dc7da870a811b281c4e8897d011a26fa0fac0bb0172308a030c27300c207d455080750b16142c33f8583290e2604ab187cb052607dc52a4869807e02ba030c58b00ea07d4285898113ea01844be8b3316362c541d5821995c20abc2c58b1b10d221b42c182732bda2bd2030c9f500ea142c0fa806104e606a401f80af012200842c5858724ba2604072867f1582532491e9487023e))))) (q (q (q (ReplayFast.packedGroup 6 0x125c24a80030e7a0d1a2ddc0372a121cec165434d9af6336c1d2955906ee0dcc1af85bb1ac6136415f8557291649742c0858b264e00440148049008e4b0c7f287a9115a520c9998d2109a6145c1a648ad893212546b78d0d0912100466145bb99f233fc2ab85810cba33d4adc95a90b761a0c2c688ad19e233bc0e980e28b7716ec1258cf2ab73162434185170c160e84adac49b0932125465c55a9857e134c0a4814f19da091c67955599af6126c24a83bb09b2126c24b87530eaa1cac39082cb0052000c01b83471ac64c9c67e43c18936125406383c09e9b126c24b808f0aa20ba26aec49b092e126424a8ccb05da32ea3d4c5810b1618dc34186071e991df666d8301061e0c546a8947d19c51d6ea8c877d2b0515ae12c8d0e8a5b066424d849507761d543ad87a90f4614b429485cd095a15aa695c49b092a0d8ca8c873d87761d5439e4cdb99b613bc27a83a50b51020602e8321010131e624a8c7a98ef31dc1eb8c7899b735446bd955909aa336c6958d7506e60fec6ae82c6a4571d74acd4d5d8e421d546bc8d3189361254ae14d2b9a620dcc6ba434d807a3574a0c82e3282a1cd469586e1069a34e28cdd599058e0fec6904d31aab213dc92b8d1e99f7031c69b4cdb9af6556426a849b092a336c1bb803719d348ac1654cdb99f635ecaac84d519fa34c41fa92c32b3600c43498725058e0dd41af8cdb09ee33a4aba8d6899b7336caba8d189a6333ec69884f71a3d35ce397868d0e7e1c7c1a38003059534c66bd955919fa116425b8d3106ea0d7c6b94d3189361254ad484d509361254698922b058d34c624d8495077612e425b84d50936125c3a987550e561c841658003068e466a67dcd7b2ab212e425b84d5007a4b0c698925706be095412c8cfb1a8b3504a418d44a33756e4ae44d3189aa556401e92c309720ddc165919b0e3e031c39595091a62096469a95b51a0d542624d84972a11570e1ba83ba99f733ecae18ceaab93342ca418d0cab8756d467c55bb87f635d2963c40b258d56e61f683fb1aea35b4a6e8d62ab6b102ca6e55a9a4564882ac1c497092a560aad0c37524ad4b0e1fa82cd2586566a6b9cd7d1a0635a4a418d72ab37125c24c85ab07995566aac958f9aa256261878d76aaeb00fcab5c093015d120e24b84990b560fc424195750799120e24b84950c920fc424155599aa213c427584d506220c0caac956b19c6356c68f95ad007a559c6b69589059e48841f68d0f00824c22ac4c05d097a12ec24b84950e3e1caca8c8d6304b2343c02080db004e0d446565567892e12641fa85ab2ace1ecaac1c649090555ae2758d78aacf4b0c1e6555986ea35e2aa4d49129e5551e27e82d6aa33126c24b854b06890b8e24d849905c554260458346a9eb4b0ca794485824a1212a79c497093203541e754df868e1df6395877ca9b7015c17254c1893612543af87550775466e24d84952b32466c1de52578936125492b54bd83f2504aa55c4e929bd504634693698f3a52ea8fcc05123f1140e05d852d297614a434485032b124da27ddc64b09be15b2369c1450da531ce7dd941118f60ec4639545b8bb2177cab0543f8c0a1a0a9a9c57926a550ee035920ea83b15642c04da5812a36929f5c05f27d5502e29b852f09a54eb626484bb0b013c9e9d68259049e3c9a363c06d01ca028c09986c50d8e1adc35781090276032a11bc0a5046d4fae28d82fa978b3e1c5e253e38c1610d29d9cb7f0b9a2e029d6cef504a23eba9cfc4bf096e151a9c4d399047d4e0e0c1937184de1a0a644d6030baa17346444f759eea24d42e8894c9eeb17542e689329e933dd47a483671eb54dae00a9367830648229adc06b1b4542be86890af06e23a42999c5bd0b721a0a98cc6070d0616f421b52d39952173465352a189ea0b5a92cc575043d495eacc922ba3360eea90acf5d00be48228f1c1ab01f547662888182a39327545b9806b14e5466e3ab8722a2bb16cc2d88682a2a70694974512789f617ba88ac58502da0852852c6010bfe134a6eec60f1bb942763018628a113180c92c506981524854352453d85da0ce229ac5350a7941362f08628a08715fc2d19257187e177c973453d8a7a2f7a761c3251d853fde00f835a9fcb1edc341863724b53f0e2ec86289f83180c21a4fb59be6432418990909f530be47288ecd8a2e1a0a5cdcb9b1d993d9e866824b20e93c5e27e82d89e234cdc11085971ca13c1e02d82209d9b2e642ea8ba894b329648484ec380ba01fa731c04f05a9390633f85a29c0b14c429c8bde9bbb565490d8c672b9d373633e86289b8f19fc2d2471b8a6e14bc5ef46f984264e7438d86f89b8b14cc29d8bde9b7315042d34db5832a31aa660c05709ae066c282830d2979328e09281291e2d314e15e8c52993f3a4c0ed904a993b4254749836b216129b62748a6c98df181cb284c6d8b0a4d6a635c4e32981319e28d95cc98ab156cad44ae58da22b9228ac5152ba10e5e1cb91d298a7144c2694ae3a2ba2b8c1ba837d06c63aca628d229058d313e8b28edd06d6464a61dc04315ed30c62ad835495c72b8c1b2837722a52b8e75e835f1d991da63b48ae29847455c60cc3811da1304e02e91d298173b448c4836b22ad2f167d190c9031a404a5d9cfa3219a096478e4b6ba6e2127a596c4f528f9299602d8a6496531e043914b2386ce) (ReplayFast.packedGroup 6 0x126424a83a505820f841608345017a2efc66d8499092a0e9417682ef1272330c1ed95611a89000e1a280bd177e336c24c8495074a0aec1e080030ea60bb4178893919860f741ed82d1004e55841a8839e8ea70aec24c849507c30f8449c8cc307b634c21f0c3e107ae24bc6984003878202f418080031af6126c24c8ca11aee0c7c6718d6d0ea6356a650c32d1aed0f066bd8cdb177e0d141e080bd00060e946bb831f07390f061f692f9009e22b46ba84471a1e0fe46b64345817a34ac65080bd19f20c7c24d849519b62efc24c8cb9124a249c1e08d0d0602125c3bf845707c2134c2a48d5b19c6358c02b82e50e5e1cfc1a28f4d06c634a42ac8d789a1b328424d8495093232e405e8bbf0006343465b830b063e35da686c0031aee336c65083ed093612544938925093232e405e8bbf1af6347469594971a1934ae24c849509364b6465c4d1d817a328418f849b092a12642188cb89a1b0f8c1f0844709a60d4c013804f19df22b46ba4ca1892a126c5df8d7b19de32dc6508d019aa20fd41fd8d6d088e35d2650cd7b093612545df8499197233bc65b8d0107c63282680c49b092a336c5df83c1017a0e9419d83330a1e2494493877f08ad33be24a849b093232e41eb841b093612542448cbf093232e41eb849b092a126465c84330c06173465e4809801a54ea1e0c49b092a126465c80bd177e000c66d83c11012326c18583271aaa33bc1ba83771afe52a46804809800635dcad6849b092a202465b4ca19af6126c24a8ca1193520266bd8499092a126c65c8fc10ba232f21e0c49b092a126465c8321008a4be4185c3d7086102f666d849b092a02f464283c11a5651f46ad830b19c50f061e080031a390f0624a849b017a321466d82fb2b4a202205ecbbf19b612541d280bd05820f041f08d0d121e3566ab08d3105ee3516269834f073d34c6ab083a09a1b02f45df83c107ae336c68682d31a5735441818d5a9a1b02f45df83c107c20f5c1608cdb092a0bdc695834f05a6134c686891a9a570e943be40bd817a0f0268ec50f1aed202600582d71aa20c4467140bd817a2022686c92f058a3542404c3a508620bdc15e8bbf19b612542198607073e0d3c269890f19f210c466d8433177e0d3c15e849510120d1a5dfccf5092a125c1d28bbf0932332c24d8cbb08620bdc49f894119b60e7c219860709a6155c2d24cff8c0610ca67dcff709a533e60018d76977f125c24a8bbf191e32b41da8a0099eb125c24a849b0b1632ea668c58b07412efe24a8497127e126c65d849919960b0466d83a51aba33446628bbf074133466bd849b092e125465d8499199642242e88cd099e718dc22b4ca1892a126c58d83ed151632840738d4d1a120d94079804719ed33c6487880990120ed448d4cef9ace0d7c6aa4ca186e60fd41bb835f0802359467c8d0b143235824e2d3e907351dfe31d863f09a51df62c5839e8eb3357c1818d548eaf013c16c475380ae566ca4882e48907139496143c1893212546558c8d076a27fa1dfc3470d050eee0069474868f143430384d285b74e5469740039af6000c3be851f19b6126c24a83a5068e1d646958483078235d416d82e30e5e1d5c1dd837d077e354216dcd4b1ab2101c16d82d3008a0ce21e0c759093612541bc83bb0ea61a341e08d5a890735ec001877d09051d661848d5a868f35ec001877d068e120e6a887591aea0de42418d6c8eb3336c6bd931b1a1e095c6a34755809655aa296c04924010d1e6bd80030efa336c6a8834706f20df46ba83bf8a5a33f21a3c9c51af6000c3be8d5119b60d1c67e83bf1aea14b620391ce877f35ec001877d1aa2012c66d849b092a32843bf875507760c0416b4347938a35ec001877d1aa2336c24d8495068e338c97583ed080e35d4ac1877f0eaa33ec1df43479af6000c3be8d5109b2336c18a852d068e34ac68f87591ac601443c18ca11aea101c16d4ca1915a560a4e2cd7b00061df46a88cdb13891df626c830f06ea34c492b8d2b0ea61d5434687210782488416392830f3e0fd4014803719fa358c15f80931a3e356c6878ce31ada052406d805d004d14f624d84971ae50f0618482e2868f126c24a8315068d000e6bc8003077b35ec67e9477069b347c12a8d4680071df40018d790a3e336c6bd849b092a0e941a68ca100a24b2416b83ed06720f046ba8ce306f614f4062840f077a35b4915875287834b241f68d7b080e35b4acd875f0eaa0f0469b434d99b635ec022947d25f20c841f68cef19e235d42038d5b069a35b2678c497092a11641bd841f195a126424a83d7195533be66d804525f20fb46bd931b19dd32863be80031af2336c6bd8ca126364bfc1f68cef881e35d41bd94c12b3635b2674c5550aae113a650cd7b0f5315ac68f453d9af6126c24c83a508b20dec3d4933b115a328429e8c96915b0ffc68747a98932125420f87a9115a32aa63bc55709a522b624d849705da0f5c64c47a9892e126463b473d84b2347a1a6c2e32922566a1a3c0c50779000e3be8d511af235ec1a680031ac60d1c1bb837319fa07f4049873d0aae35d4a418d4504aa347239ec4d9258600a405743479af6000c6b18557068e00f401b873d03fa33f239ec4d90936125467683bb0eaa1c84163919b07ea520c68e43479af6136424d849519d1000e26c849b092a0d7c674835f0936)) (q (ReplayFast.packedGroup 6 0x52fc63544a78a0e14a21f1c2c30f920ddc1b98ee687c3328c71f81271d090f765878ca908f232921cec04d24e90e66028954686c7030c6604353a30a0fd48be43458b560f4a0dbc18f13e905be1a284a9094e05bc0db434582b20d1436c84ad23fa06da1a2d4cf02b1096e11a85fb0c5e096c3dd95c684b71c24389825a861711e49f342f58c0610ba178c5e30bb6134a14ac5950d05088e6c58d9b049e360a09ed2e70b4d02f628782f88007088c001849b0932125465c80bd16360c2c1a282f305e20a54545849b092a2c6c313813c852b126c24a849919722a2c63784950936126465c849719760f5c90d8c4d0a3e171433b867105ea32f4a1e87bb0f7a1c243cd960b0466249c492877f08ae114c968845909120a5465f8c650542194a17ac603280d0bc6111849b092e125465d849919720bc430194070932125424d822319720bc43018b1b0006171433b81390ce232dc17a8fc3197e31dc54542f5893612541118cb7068a126465c82f10c060c2c1798b1b017a249c49284971976000c2e28677027219c42698a8b05ea1edc65f42f58ea60aa41508be918ca070ca63413d8936125465b8cbd0b8a19e409e867127f10bc605e82230936125c24a8cbb124e249424c8cb906160d14179877f05ea115c178800d06c6000c9e2835885eb000c1b180bd0c3d0bc624d849504460d8c65b80bd092e32ec4938925093232e4185834505e61dfc17a8b1b00060bc42da83e309a6009c64d835308aa2a2c07994a719410bc600182230936125c24a8cbb093232e44928927017a0c2c1a282f30efe0d8c97c845308ae326c249865f0732024c17887591aad0e6611183a513fa16821b1c499092a126c1118cb9068a125c65d8c6f07ae02f4493892506160bcc3bf800308a612242f44345892a088c24d89e319090c2e11180030936125424b8cbb093232e41858cb71636171433c813d0ce22a2c1a293f919790d1624a849b09323f0465c42f186fa0dd467b40bd817a0d14180800309e613ec27c84b70446126c24a925d05e2326c00184f309f22a6a178cd0319da568467b40bd8446126c24a80bd19350b669ed86528447000c49c82230b6a16c421942239272000c24a83a506c613e427683dd044602f49de8c7a8447000c1b184f307ba0bc416c893904461254223843105da321c63d8417199a2c1c0728a7886c70e9449c82f106c6088c24a8d59125e0f5c21882ed19e10d8e16082bf057a2712178c2d91272088c0018497092a0e944a08cc5127e102421882ed05ee323c1ee956124160bc41cf42d99272000c24b8495074a0b6449f839d06c60bdc1cc915d05e2482a1eec00309f20f821b1c93900060d8c2da843086c70e9424b849505b2250449f8d310006125c24a83a509f213b41b18331191d0e7616c839d00060f742d88cf50d050f7616c858f092a125c49f89412ac20f722c7c497092a02f465643dd874a0e7a1cec3a50cfe0e7a16cc9390446000c24a83a507ba11441ce82c10b6a0f5c17682f7125e321c1cf80030b1e314c16c83e189da563a1eec34f1272000c24a83a507ba0f8433e867f0b660e841768cf1057e000c24a84d305e213e4276890f19950f86001893919f20e941ee834f057e088c24a8d0919f6134c27c8cdb07c2329267dc223092a33ea684c003127233e41d283dd044612541788cfb99b624ba67cc5b508a5336e49c83d708a5332eac78c7a9273088c0018497093212541d28ccb127624e46618cdb19f2333c2ee86370bca558422a834f09a63b341d04cf9892a12645938cdb054e126424a8d49090232aa66dc223092a12646618497199612246678b27054e000c11184950932330c24b8ccb09122c9c6558ccf08b2171433b81390ce2194c3e886c928aa27fa650c0e719992a6e1be83771aad088e1118a9b0c260fb42f580028447126424a822300062a6c30983ed194232ac593865f01de03d4666c0031a260df41ba8ceb28fe3422650c497092a126466586370cce13cc6558b2708fa35246509451053231a2650c3ed0c3d2efe32182909537088c24c84951536126424a8223000655c45938499092a171433b81390ce22efc6678c77854e1d4a5dfc499092a24e449d8497199618dca2d896d8c461a0a48dc33128ca0ce23acc3771a050f861f08758921f0f84341844b0eb3354c1ba8d7c8ea711fc9c9896c87c30dcc1bc8d5685b313e416c801109a50f762c982f707410d8e3ac830f0612352a111c58b0446000c1d2839f0742457417b83630ace0e9490543c189f20b4a1b1c2bf000635e4279855719f50bc615f84f318ed088e1f68003092a0e942c5839f07420afc1a782ed05ee0d1416982f122ba134c968814b04460d8c6938d2311ba082c6974363892a0b1448742f1874a0e8417b839f057e0bc424a891a868b000c27c8d51000613cc6bc84ed06ea562463c40bd800613cc27c80bd1ad20d7c6ab42f18efe1a0c1cf8607069e134a05ec36306ea3532001cbbf1af60e941a28003017a34043be40bd80060d1405e8bbf19b635ec24c8495074a0f041ee82bd05da0bc4177893919861dfc20d842108b212240708ccf164e0f841a783510732134c3a985c3214a17346664753892a126449c80d9004e01043ee85cd24fa55c21f0c499092a24e49ac839f18d21a04ab0963f27e90f7605e944f06890f061a28bbf19b6) (q (ReplayFast.packedGroup 6 0x4da4a4c90528137001c1be8371070a026c16a82e70282440c0a28f2c85cf3ca40a290f085ab43e47958145882a398a0a0d4e707260b5c005800d29260bea003c0070282026e4fa809a82830dc41be82d5001a001c16b90f721de539c880400785aa001c019837d06e20504203834510723edc1cc8843028a43fc19582e71bf9051628284df056a021c06a85ab220243dc19580951bfe414c02b81452afd20e612c8345800e0504209910c85ab001c1c289c501360b5488242e786c641ca16ac34505ce1524003803306fa0dc41c282b901aa20e402b82d50732210c88390f709ae14142098563221a414c2d58145011249ca16ac007070a441c7db841305a920e687782e7070a0dc4003893904b220e249cc4b7097e24e418e82d700160bec1c990f6927343c420990f2907312dc25f831d07320b5c7d9800b07170e4c17d434586fa440417384b706890b9e17380070282101c88242e7870a441c49c837d05ce44041a2d5131bfd0b9e1be910110720c04003841301aa0fb41be83711436015c88690f710860d6c1ac850508720e2c17394910689286e41c89f5863a43ba41cc00708260e6441c49c5880e441a49cc4f909fa20e67db82d584b24432003c007001e4be427784b705aa007441c92c906e2026c1fcc9392211026e1be9100800f0df4880809b07f2001c41c92c906520c7488480331f6e441450d90ee800f20e403192c901c2159c04b92d705a60f0416a800722090fe64e28371070a27d20a0c385220d026e4e28371070a27d441c92c900660df47db9101220a05040f882b901aa0fe488683c110860c7491a809b21dd286e0a081f1246a0ae406a809b80ae1d1c36c809b0d1527d687b8837220d271641c92c9098e12e497c82d3001a0df41b88843220224e626b8301063a43bc7db90f703320d64a08838b29dd210e8808329221120e66ff837d2796440241bc44707d11f2e3e587d3849a094c87147cb9e7a091c79a47c1820252bcb05479b89021f4c09885670d821f2c1004131822e0a84098474783324902361d2930bd1194e22394628b9f082cafa4387898212e42a34287870e287c1438a4b0b1a21144218965254608ac51982a3044205d40d2819d26024bf4059915d27323a62143c6530b9e4e1453783870afe4c042c6884510862a8450f827b0532088410f851104de06cc34192dd0c6e13c454f8207012e0a1a329c3870b1a18cc8ae92da8b9f0e1c2bf93010b1a0694110438792ca2a945508687070e4e14537862f0b9e1e1c3c4871324ca1e6c50f84790542045c3e0812f04a2194a2e7c387270a2a842c68a1f154a1a1c23c9387074a031c2d2856728850e1e5508a4b045628cc50f858d0b9e2a949c39267070d173e1d283b90b4e150c53d4387954a292c50f82a908f24a8c139858d2ab64cac0998a9f14de493c0778a970b9e0e1c308853329624c021c3c4790b1a4ccc1c345cf88f20f5c1c3d359067a2a141db93870b9e0e1a30cc41309f24be21c4c2ad02021b0a18cca1b12be0e2451783191486028411580b30a070a8c74243bf84ea059a18cc389145e2a5418c8a971436257c41b88391502028c1db8477077e140c8218a9909261a1c9c3878d054e420489e82190d5e066c09b80ca8a070c6454b8a9514362a0423b8389145e257c41b88390c4a14dc297853f0b3a56ac53a927f00de2a6424982a71c150efe18c8a97152a257c1db80f51436028c1c48a2f077e189c29f958114ea01bc7138e0704ae369a1dfc389145e2a544af8a1b0b4e16a42c6858b0afe295c5448a990452503a1c4c31904f22a5a18cc31901660efc4af8a1b1486028454a95c50f1a1abc1c4822b01a24ee4746806f15120f0c53a4389952a286c4af83bf2b8a1e245178319148602843c686af125e295c1398a630bf616343a3878b0f7e2a0423b86890166187428f93010b4e159c1c48503078629d490183130346364a281c3bf1502286c54a847712be0c6452180a12b8a1e243a3878d0d5e24bc52b878b0f7e28bc1398a630bf61a2430e851f2602159c1c4858d0b4e186426c8a89078a02ec18091eb0a064f543dc492f844e02e406643bf92be271454a431992be24e454c857f152a0c641d283b124162a2218cca1b12722a6454a892f0d1215fc4fa8a2f12be20dc41c849d0f161e3439b86af14d6295c980851f0ede2a441df831894d7286c4af8229017229ac06643bf8afe1634980821f037e381429c83be86332a5453a806f136a0c642f995da9273184c49c8a1a94d7028c54049f58c26286c54a868913ea29ac9c28a93054e2a6431c92bb1502257c52b80b9152a286c05183b708ee12743c6857f25b61abc2db80cd28e22a2a549c9f514d62a54344827314c6286c4af8a8104320edc23b813502321274549878b0c861c34b264a8f8c72199a545c0090b4527d654a868912be286c08b8299150208661db8218938b0edc540493f84a23eaa49cca972cc62a5212dc29b04b524be23b8a80924b4b4c2ea9552906720cc418802686f30dec1bc8ebc921f155c1ad47bd899612f42c043e386ea0f8a3ddc1511e4e43b41268f4a8eb33f3c3a9c4db151d19e626d84e5237d187e937837d06ea3ada2f1c5e315c246241b88ed08bc7469c7708365232d0d4e1a991468b43486c8f3459589de143c18f85468b1f4b9c2d140ab8066048c05544ad89c6) (ReplayFast.packedGroup 6 0x394c4454131814212ec26482bb057e0ec4098822b1d163a1ca0789210b020da474a4131857e0b0444f82a9270e1e2493281312ab621fc9ac888e8197041405084591e5618c4065870d125620d448582a90d0e0ee40368b5d026e47aa065c0cb124d18c625d84c90a864c72065c8410c6202ec48883af00da032c35686b7021d1c3638682a90176028422c82bf05820ec4343938723d61e2493281312ab64eb498085430fc601b43f3c83f26b220aa3f1c2bf058223e49ac890c8e1b09cc25d84c911ee252c1d885810b1a4c04a2b851f129a1a24a8744d18e1a13340128021099213441398f5e89a316347de92090d0609bc268470d89760084009857f24124c040d2920119f118c615e82c10202040c47994e91275041640584590036130c15e82c10fce1c349c287f90c6204143f193010a3e48240d2818329d209d4402876f101d1f8e2b3857f285e204a082cf2b02091c3601084c91e6a1f9c00d84c3057e0b049ac880724121c34a008711a576123a386c27304f21fd4388880e8c630afc160862b0c62115c403462d9e5a3dd4407870d0fc60af416094e9100a040c4058689004a0aec00987e7261e18b4401470d8fea1c347ba880f1f661f9c403871190161a243f1920902d61c4441e470d8fea3dd4407880b10261f9c3f1886d24121e2c0b5870d286d3dd613a827909a2482279ec2bf125625144a5944b12413cb60108013015e3cb26c1c88f08c2224a0eccd8d03b2360a796cf3d1e5a3dd400d84c30afe3f4c95d940124113f4e01084c91e693ef601084c90c723cd27d9c2bf05823d427bac4bb099216042c69385099a006c26484c327c2482432293829ec70edc1d589269e7b0aec15f81211e5a21844448f3d1e5a12ec0099201040d3cf697b88b31ca7054c7294f2d9e563cf47968273099a009425d8021099216047afc24125763cd60e593069e5b3cb479a4f3d8b1a1694980854307893cd61398025099a4e1412284bb0576004c160827927c203c490485e9033a108c7ba8da722653cb62bf91d12411099e11a8875004a004c42580f1020203941338f148f8308d43e04ee99dd238d406190d2917b03bc2ea88bc9e57165c795466f85be19bc9a74f2b857a0afc1d14f2985760b047794f278c06593a781c2bd057e162c1d14ef3a35a45941fa91ba9dcf0aec16091ad22ca0fdc7b5439b8b160e6a109d3b926ba084a768c2551f6d39ee25a84c10a5e163a737c1170d1220f43c587870f121efc389926524aa04bc128942c9c4f14fc84e4e11a3ce480a6fec47f1629369e6d382550f95369e6d38f0304963bca6d3c24904ae3ef26cdc683089a35a26c5c65d0d05153e2a784929aff313c76f836f232910ae21580829ae70e4c77d4d69a6660fa26afc11708ee0a74053932c9a3b2abcaea8b649a13455c8d484011ebd32fe291932299734d442474ca3998218a2611c47925492d6e5c28b8d26f22ac254fc44d08451eee79387ba885732fc192842b064e169c340862909e6017450f855300f6004415e82f3297233fa54cc5530aaa1a0a545ca9f18460dec75b46bf943e169a215cd5f197232fc192832705ba2d6c193832519460c041908cbf1abe32e468480410086003454b857f0afa15e421586bf0b4e162c4fe89c118162a2a35fcb89039e169c2c58abb1722028c1d58eb51daa396c26d8d1c8857018c4cd8951132e263416e86bf0f161dc4215899305da359c4e0942b130d2a2e5458ed122ae136c01b953d15312d6e5d28b8b262626641db962f16b62d2c05c857f1752169c34384750b06162cac58b9299eb13a467a4d6785e6291e3078a469abf319c19283272625357627985b50bdd35667b88eff049e3cba6a2c59109a6156410f4d318cb219742124d2b9f8a07947544d03a40627f46814d1da34a34748128f410a0e00e4a4d4d1d807a056436d868f1531343625b94a29a1301749884d038aea087267dcfcf1fce0fdc77f4cf9815e081a536c5b507d1299e5338a6d1faa135c7e94cf78bb2177c2694cf5807a4d841664cf1a40615d266dc6030c1e09ea666c5170c060bfa665c20b1cf533060d49460997f0c9419385a8997b39bc1058e7e95172a2c8d24cb9864e2f140c380431947017403d4ca1a04e06448b34c778faa169a632c493091e314e2238420989b45ec2474a6b8ab229aa1e5c4c70795306615e82f32c712b861d58b90954b00dc550c4db0a0e568a54bc0750b4d2a4e54b8a92953f0dcc60c4a9b8b1a002254cd1a5094e40c2034c069040d2a5e1af836b1da12a4e8c483771d8d2a460f480aa9517031c76f4a898d02169a537c57f040129ae11081c68ed30ec43b44a63820648dc2154a4398de287e2c5927a94370bc484e49f581c6168a4e2c9c513ea260c038895293eb01bc0368a22938b2cf44d1806b147924e63078270908741dc1268f248f771eec7eb43cb837e4aba134c05705721a3434583cb04d116862d092ce90733d8c1344237846e268a376c6ed0df608ba05bc4fb016d13561ad82d51c210d8e015836287f3157c225835a868b0e4c9f542e78a6e429216acda526160d5a04dc21f2569001e1c190e7070a001c04d8f2f1cc61054883409b86fa44041b890f7000e3cbc1c291070e860ca498d841509aa12dc25c84fd29ba442419583290602026c15a83710a0a44148868fb71bfe0fe42d58199012a)))) (q (q (ReplayFast.packedGroup 6 0x19c26682bb057e079c32f940304f24b12345c2bb057e4bb20f3d42703ce45341b88eb68713313c386914d06de3ada1a9c025002603c21a4c0f108410b6607b82d885970ac416582bb2232566439187ab099a009400d84bb0042004c430834922760d4c2f78657082e3ce4072883286a70b0489882bf224a0aec88c864729a644e432f91351f6647521a4c025002609640788f3885970ac4033824704a60b2c381818725890b2e15d801321ce54e47a242b186a622cc1a986971f8a0af47ec82bf1fb60aec7e7802500260e2472e808b0d161a8c353872b0e520b2c254808b06920e341588fe28d1702ac345438986a60e247ca8697057e3f6c15d8fcf03f63fb4270854b0ddf5314165469785763f3c012801300761a2e0788efe87130d4c15f8fdb099a00941c486ef252a09f41218fb704fe3f121c4c2bf1fb6154404782bd1fb20b0415d8fcf004a1c9c34b8349071a3f8c15882cb058e00dc1f68cfb239a39721a9c2bf1fb60aec7e7836b0e663972158c4e109b63fb42cf8fea83cf0da41a941b786d63b7a033c7d1030e1e4c15d82b11c2a0afc8a681b7057a0e240d58fcf005e1a2c76b859f22d2152c0f384e300cd0e2615d8793057a0e2407489088fa30aec1588e15036e12ec00987d1032a48047e747d191121e4e15882bb057e453415e868b1dae03a42cf8db106e23adc399c021002602ba345c3890ffa0aec1588e15036e008400980c3015e3ada158c389004a008400982b10d161ff4417885d015e03c405188c08e1b0d9c1c08ec68d973f140ca8e088d170e24158890886a70e0c76342b18d961a2c15e82bb01d23b5c0db94c305620d4c362870d060e37640a191ef0db252ac0f3859f1b611c361a982bd20560afc8bb82bb298613a415880e91dae06dc2cf8db103ce152c1b494bf29550d4e15882bb057a530c0748ed7036e0e2425d82bf0582454c313859f1b62079c386830722ee0d4c9d2470d857e0b047148e1d142238c2360c54b06d215ba345c2bd05761334130802504821b2ca6186c11bfe0afc70e82b101d23b5c0db84bb049e1a2c71846cb857a0aec07484bb002606ac90046c1857a0c1c2668261004a090487782bf22ee00c415d80e91dae06dc25d824f230a1a2e31385ed0b3e0fb46d881e727490ac6018803d1b8106de1c484cd004a12ec15882bb00260af415f82c11be6424486089cd214242b402b80310fbe06dc0c386c11f461b2c47591ed048241d406b82350d161e740d590c909b652ea345c1cf23fa1a2c94a808b208e07dc74746d186d63a3a365c38905760af44e68df304e606da360c3891be60aec15e89cd036e1b04364d075048e41fa360c4cd004a09cc120462d84aa41fa0dbc01b0976130c441862d1f4606dc0cc901321924ba4a0086270d9241d2316c4bb002648021c4c2bb057a1b2c19b86c1071218b2367c4e10e6518b62cf87ff0c5a432a364c24f21990e261c481870976004c04e92f524021b16921818914811b061c486c10d8a08a404e88d08d8b0e246f9806b0d82009400d8021002620ca360c389057a0aec19b86cb0d8218b42cf90ca8d83008415d8013057e08a404e859f015e215ca1380a31d6e0da47634389857a0aec19b854307111ab627481588c63116423a845d129a3ecc4a1462d85760afc2a2d09106d242b2268c4e103c215bc914879e87131b2c15e82bb066e147c1d282bd058214fc449889b0d1257143b7878b111a1efca7495b110f9050e284814285b30aec16082ada5e245ac7b883f72361099e33e8662848b23dca74893c845711742214131857e0b04679412f857a0afc1cd4105854e0a8c46540cb85522fb204ec62d013a032c13081051e5604bc431886f109e0ec440a95cb04f221c2097c01b0986061c9b340cb813a032c316410984de060a065c815019621c413a88588197041422c82bd05822164a74827310ce213c081806b021e1adc3c584a110dd0276316810508b23cac266802500260af416084d101964e1404e8109048603c4098822b11da23a424d80bb0536039415581170c5e04bc36086c90d2a1f4408191cb11de0bd447a422b899a3cac25d82bd058253a41398275258a17a4115806b111621fc446849b01760aac08b80e5104d08ae25d80132402009407884cd0486368a098c4cd0976004c47b827304ea4b1444f92010bd24d6a084c09d01964e140828f2b004a13341308245021224ac483849b04cd04260808459057e0b0409888fd093602ec15380e50456046447f84570c56042409980a311f5042636286c90d6e1f4408491cb00c601b403589030fc621fc2a286d08457040415686cf27f504c622c880c813b0414795809d017620d204ec0cb270a041422c809d105209cc962882b022e212c150862f099a009425d8013048603c49008275108a17a434285cd1b460b6406188431f5502767958131270a027408b882a8263126c41a409da70a0ab4425882b013a133425d84c909860af41608107086220ea065c1051e56133425d84c90986032c45a88cb093602ec0988273114e230c1d893870f2608ac1c4882084570afc1608119022e22ec9ac88aa8263041406584590262028c459413190f23cac45a80bb1196133425d84c90986230c1d8868723d601ac41040cb8042004c05681051e56032c97b81311ca6224a098d2f70042004c05684590262) (ReplayFast.packedGroup 6 0x237215ec14f02921f2c7e542bb829e053414642b184f2020a108c511034e4b020f1c0130bc219f429a862883bb024c9a341578b3645720aac4e909b63e9a098c6010a3904be8eb9086823f004c31e8641281503e644e881100de244a079c46708fe11cc66940b587c24bca046cea7225a049479b4067823e0232012c45708a218dc24940219d16422c1c190b2803713941664013802609e401240138026006c07984c30306019c01287330a7e2f12009c7f501e621f43f58013110600841d283af025e222a010c883103204049ff86b70f16224c741849f113e11647d98d83109d004e07987f510fa1fac01280210576004c15e80b50a7e2234158873302aa0cc40e793df01621c3c44486b1074a029472e80d103c63aa2079c2750049019e00d801300fe019a05acf27004902760ee88d280c319fc3324025804a018448a806105b10096030809d004a18c426684bb0bce04c41d2812f01e602d415d82bf058203e49ac848b1e7a08442e5835f22e1009609883a5025e03cc03082bf058200943b980f992020ea447e402582620e940978f63004a0ea4400402582620e940978fb307920274030802500261f4407c81568793027422c846f08c63ecc4a041318262027405a8061099a12ec15d82bf0bda0f242e891548793027409884bb099a01842f682b1039e0afc16083c92caa3b1485581e922450f260e782bf07ea595476790b503d244aa108c2bb057e0b048a7919107ea4672098c09d00c204c422c84c91f6618c2098c3c90262027403082108e0f18e496d43c981e63c0c1e48835067e1f9a1e4c0b51e061f44344849d0f161efc04e87070fbe0cfc1e487f88fbf02d4344809d057a0b0447894e92c7a24da3e8c941067e249a383c0b50fea50aa318c63108f621d232bc67d0cc9132623784631281027603080b5013a236440187fd116e132449846318c62120423e89348c63248423f891481e703cc3f1443daae644a488e8367227d0b6600984cd004a12ec2f682d881e704c4079422b853208620abc2bb057e0b048a7919107ee3d5a079c0b501e625041588919100e132404e88da81e708ac05a80610d12027421e8061004a004c24680f302ad13261db95c5014a1e34357892e887b008413e84c9039a10f448a88b71abe219221ec021002615fc05782048457018448e893108c6027446f822b025e249c22187ff101508ae04e88df123a118c1d284431e06249a112c3a90455084626684bb0bce124c79440b5901e0ac44a3891f076e0184499846f093e1e3435780a5125e10f2030c211128e084448f8211101e3c0c49483b1013a238c05a8225128618c4030443d813a238a1a4c0e50e0d084615e82c108620842122c523136908461228211016a089449b82bf00ce0d24097891712460ea421e4349874a57143c686af06920e9403183c3056220144918917014a4d12122c211016a24ec42082bd058253a44798101044a250412286b30fea043a122c497048910f619f918886a7162c2d142cb85321184737424590de1f7c40581190fa21a52112c4891f65084632b8211016a009400d80210026122440a8841106620fc34482b1054650e2108c0250026040c15881cf01e2595410880e505463ce2108c06700c6218443782cb0d124dea082c2a3206502d615884bb0026073c8f680b5109613342f480250036008426482bb09860b0404e81c9044a09cc120818506a6108c22c81050422039443a42119dde3c341278f12820b073c04e88e7048a0afc16081b5120e4d644a2849710ea0414072934103b60842112c1cf0042132404e81c9016a239c25d801323da13342f4889f04f608940a98f8f039e12ec00991ed1096009407882c1057e027447381b5120e4d644a282bd29d224f424c889f02a6089497a81cf048a12ec26482110b0210f441081df1ff510f612b8f9884230abc15f82c11df23bb477e843d04224f5a05ac7fd099a12ec26484c3016a231c4299663118502d625d801323da0084264809d039212ec0098581016a2122410c021099202740e4905d1f96074484348138b0a586a3ffc3a5025e3d8a3e8c0bb01721f423f3c2bf05821f9a3fec1cf05611fe615e82c111da53a449147f580c6019a122c2bd0582040c08082448fc70ac40e784bb0042132404e81c90b020ac439984868ca319443c447df855e027446f47d1924e3cac46f479386d644aa3b9d35909191a2e87e8ea106d643b221dc43b1f45121e82d8772887710ec73e81e5208d10ee0e881db1d1d055e15d82c108763b9c1f983fd22bd0556158848702aa091c0ab824d049e1e4a21dc2bb057e0b047a2841d1eaa3d947b5843b07de1a2a3c9c0250576004c15f82c1223244c489d91251e7203dc1f68417226a0d9ca709528890f08cc39982b1004a0aec00982bf05823f3c7ed8fe71f8a0a8c152824b2226121c7f78fe9082e03da399c2b1039e12ec00991ec85630ac425d801324020ac40d4806686071d2c181830f23010f5624c849707a91c36123911885630ac418083488d2f13a4a85468ba7c224b21a4c0670036004c03e42b1804a0aec00982c10d2e0d2415842cb85760afc5498c0b229a0d9475b42b18d2e0b2c15880250042004c07c86a3015e1a2a351c25504a63dc234bc2cb099a0aec15f86970e660e24a6b81e68d2f0b2c01082bb00260b041a9841d015e)) (q (ReplayFast.packedGroup 6 0xf0243ace87211a0d9484546d78dae304c4b04797a31e1e5c859835f212d1d3e3a7938690e71a240378cbe90e313d4009485f82a2217c0ca81971c71037606e85c129e121be0fb950c90db1e8c01e8727288102de02180b690cf139498247178e2e219c7b483fb1e85219e1f783f11e951c5e38b8f7690cb18e4332486398ce09dca4748618d1256c490693aa861718bc150830a90bf3eac86b81991bf521761ac83570abe114a42dc4111ab9216614982910aea29149ac48578bce21562d885b30b3a1a0a429cb7516e62d3c5be8b65044a2dea40cd4251031213e02d81a72679212e36d868f297521160fb928a908316aca4c4835832220d241fc1f107061c0a41ec037059920ee0d291f6906b0c4ca7687b89067002c9ee482f809a105c9e3482d808254e23e1c18f0f8520ae02080f0905309ac13d482788be2ae2412c4db00760b3a39cc9ef08be27a218bc739062d208608195bc903b20646598cad08da2c5240cc8171632117c589481788c211e46574815974e17345d248118016532a407c6010bfe1a043a694569017112c54f4807a7a6190409e85a50a661d32402c68726e916462c882208bfb17f4b0b4803801a4982400cc672b291bb627886ec8fff06ac94347fd881e4bfa3fdc4ed0c4e553a3fcc643298e0a443f387f7a48e4d623fac385212d1fc62c583c326ad1fb60728e3e8fd73c9478a824f1de1050e080810302851fa627685ee8fcf02542b181c88fcb09bc30847e381225552376c1ab24f10f4e0ea86ed29ed035606a83d28fc340c46ec8311204d1f7e9d28fda8dcf18dc33140f7809e036c20780f682871b9c0a145138a263b32009c0131a891f460098cf68f97004c73d42e780260b9a1e5c01307951f060098a1a85e3004c178477f80261dfa1a3c013068d163e009858e827b004c09e47bd8026371238dc0130e351ed600990a48ee7004c70247538026502a3a6c01326a51cce00995608e33004c7c1470580265612358c01328a517c600985f08d5b004c9f645918026164234dc01323d1195600992fc8c83004c973463180261ed22e5c01324fd16ee00992448a17004c5ef40278026009a269c01309a5074628581d126f9142e7c981d51cb513362de844907d5132e3248570899324fc7cb44c3a09606347fe44bd8cfe169a065c4b9019509162fd824487c70e941f144bb86d616ea0fac63703e9119e01e94aa88c7278c63942bd8452445215dc5ff2ca10aa601e86ac853f13a43a9429d8bfe3f0a0a0c31d02810a3e0288f168007000c699420d8006353a0f2c0031a3507660018d6a836b0a6428540f98d0e1952065c4c10e0902b6237869a813b0a9c5f6407f8d0e4a6a033c3b716a5007e98595d2800f43ac0038e9a8033019c0a7814d00320a3c00f809d115202b403f8235114a09cc2e58876815b053c0a68019051e130a04ec14f029a006414784c30991007e00f80ad03a6074404e40ad857e007c106814f029a006414788a910a222fc08b8495029e053400c828f11520afc157959f04e609e445281b51039007e0a7814d00320a3c15f82af003e004406580670fda02b440e88a910a222fc05c8117092a03e4acf827304f222940dac7c1118903e6428814d1cea028c45840cb8196073c0a7814d00320a3c15f801f002202b43fb829f044e39d2065c1cf029e053400c828f003e004405680cb0fca130c0a68e77014a217a065c29d03c9027615f8149029605347cc8f9104163e0203fc2bf029e052c0a6905120de082c80d40238006350a00cc01900fe09e425e84cf0bd2053c01181490022019c0788da7057a13342e688c480ff019c43988c90546133200cc0670c620afc0a780190292052c008807f019603e443b88c90fda0274343807b036a0764452816d1b66091c6e741d9899e053c25e84cb0296131449c88b903b209d446341d982061a1c2fc95f9021e193498641b5857e053c0a4814b1ba236ec233816d031a14fc45288c5127250ec45c40f9899a0aec25d40cb81961fb440880f905521f9207cc0f90fd1032e0da8877102e18c444e80cb109906d6035809d01f20a94151887281f30afcacf85ca813b133c25e84cb098a592a03fc4cf097a132c262807f01f2027443b806f0e99027603f80f9013a1904440409d813a01fc07c806f0d62133207cc7e908c61fea03fc631013a1a1c008801900fe0afcacf814f0292007c0a681b501f202b40ec828d053f216c05087f6836b0afc26784bd099613143f6874d01720ee49af40f9857e053414f81b51bc50276008801900fe232407c87190f7a0272358c87705522132320c06b105918c64a48631054e21aa318c4cd00ce22fa2e5c0190292052c0088f99200e01ec29ac18b1bd513360e784c9803e004405681e48987130c45482a310b5130e14b829910a112ee25d829b054a22a225dc8c9052e2412233c1490296101215fc2bf0296053410d409d8292053404e446380de01c43f041e58292053423181e51caa07547c841e583a2079473b446382920534a0b43e181ca0f26035811085b314fc92f42c1a2823f1c12790e0857f0b0445082bf11ca05240a68a6e857f215441282d9119a0aec46782bf10190b0616c88cd05820aec467814f0292053411a8fad20a2074483742d9904a09cc43d82c1003200443f8807b00d63822160c2bb119e0a6442a42bf88f2) (q (ReplayFast.packedGroup 6 0x32be23c8b0496bf2abc5158b81013a2df21bdca2b17022d7c5be8b77020236021b0c37b06c20dcc7594ab59512451409e497192e22ac42378ab492e311cc4b84c73974211ac55d474b8ab210ea2f3d15d0bcd0c262408aba86071d2c18191470612459a62cd31927c6134a627c4db0a4a0b1a621c03b1c7902060228080987b182c28e48ed8c1623b261cc58d14c9304e7d581db209d2fb685b90ad06c2431a597c7cd1bd9116e22d8b2e914b00f4283818d11492f7e61c8fe28aa33794188905e871b1544047838d23f654825dbc55f0c892dee2b081c6804f00640134b5396a63a9205bc0b72b6e168a5aec01502f92d4e1b891da969f1b9c2494b1382c6058425b800d06b12a7e0bf950702f907160e381c5096e4892266c4cd084129f6286861094df4dac0e3417782ee290252ec8cd1d1d294627e921083df432c0f78fa2949f43241879090948315dc2bd850b1211286e2bd892c94231f44adb49e9ab962ba24f1ca8714d2096c53049e190ea0ddc1af8e8a8877019421d49df89b6135c84b49dd80ca078682390cb03c23a3a4ddc03b1de126de9cc875292e713ac2c0494f90fa0eba4a6c96900da2aba471c8e313b9252e1138270929310b434145658aca134a4a3c195031e3e22251c4a3091d251613683ae92874ba4a264941922a31ea49fc4ed22ba17a249ec421055a0c6249dc923075d24de04983a2926b45749998420850b364c1428ec092670d9c8cb49318a1e4f8a497c68311eb494c47a492d8f6a18a2303c6070d0524ae1af8ec892531ed4a46492789e6055c2f74923a2ba500a490c58705e21f52303c51305fa181c32a491f82ae500a48ec0e5136d24668f681b0922f4bec0c248eb98b223ac6204915987a29ccae58c7c92271a244104911949e297412d8a50921b523c074490b878a169a484c2270d05241e51680e5156124168f3833691b305840b1800b11b1240e10482bf0d0608841138519030524062c68209057e1ed434145c79562171c5b348ffa57e060a47ed247086123ee1fe871691f31c5c20091b291ef19f48a2855511eb18f426948f1992623c464a48f3a742182c26948f194fa572c62148ef8bf60d2a1d7cd59075e590c7f748ed85e61472475c25b1921238e4b989e12cc6277a46fc33706760f0c96748d38b1a082415f857b1165231e3bf9534810b012404248b7a4d23d6a44dce431c9e0da472247e3966a11c4598460988020ffc8b242fb8a260bea113c60d0c12134a0f5c55f0d0507a68ae85ec83ab00fc3f141d38ab2134a032c1cf1136075403281d303d207ac278927524da00345db897b039215840f6d27d273d07ae03281cf1136074c4dd85a283d3226c0e7806501f64c040e9c89b11a6019644d81ab113606a411381d300ca073c44d91f903d207b447541e983d607a475e8d9906263baa113c89b0352226c0ce81d300ca073c44d91f911bd074e1138065039e226c27b91ed001a52f445b8065044e226c0e784f723da0034a5e81d303d239f2113c89b03af06749044065839e226c94484b700ca550c278947723f206740d488c711e623b447181d7044e23ba463c1d303d657a44784065839e226c94480650092231a474c7bd0ccd239e54c8580919b00dc45241d791de23b4466831303ad23966f290670626417a46ec5810c66134a0f6c8cd03da3ab41898ea2919b450c189911c9197029c05289728de73b7c3798eb683ab226c0e781d5250e4a2c0b1924b01f613dc47241d783ae4162464ca991b1616020eac89b035623240e7889b23f2232c1808279035201d447288f511ce237446688e903aa4164113905491eb13dc8f6800d044252f2472c8cb0602237e47288eb11be23a40f69143044e4472479d05903ae450a478c1d303d6400c8368de9044e418a477ce0f03ae378a476d05503ae4472475ce0f03da3632474cead044e3a8a473c1d303d2399473f8d87044e39e2467c8cf1d4d23960f581e91b323bac73882271d79238e7ff81d72045237e73481ed204522de45b905691bb3ffc0ea8e68919b378c0ea8d8c9197226c0e788cd1195236e00c88d18ee6198a467c0c70186381a465c8d11136073c46788db26722edc2d188cb002a25ea46dc8cf1136073c2c693390b45236625a818291a7073c99c41098a320422468c89b039e4a2c467c19d113522de0ea8ea8804b009424646d58daa22dc88b48cd834203ea465c19d24c63bdc25a954a9173069c45c489b913623260e780b2918f563405848c5861a5802461c4f32ad12306279889f0b0122de36a88b6917f036443e489f8af6055c32c889e917713d42c048b980b6592245bd12d06ce448245ac197032a3832459c7b50b9522c6136887c9157457426948a99006504a453c4b5098204f2452c4db2b45089e02a8507033600c426d8226913b13ac00c85310b322272113c6e30a52089c95b48a184d6523a44fd2bf09a522769cd84d29137583c695484381b2009a327c6490c9e421a264c8430991224e44980eb01de253a449c95f01ca25e2447c77f089d223625f81cc91174334444cfa3049e41d2421c2591085132e91c84ca910707c42a584ac856b0ad415c909e91033f8c8d4824f220107469a5809703a23e840ed904490ff096489d487da732090243dc11f0d051f4e7d18f1d049a41d21d7cd5904b21f4a1d6c3ad075e0ee45c84879881a) (ReplayFast.packedGroup 6 0x79c3a54b6b808a200c04183c31df61f5c19595ab074a018c13a8b1d178a10ec59f8a2316922ce41c4810108b22daa5eec62315320bc258ec01900b623fc0848555118218a2574d02d032246523ebcae90fae54041024ae983fe1f5e13d87d7107f020c02283252b2a0f0c19595ab074a0c04401806324962c745748bc51f4642447478efb107e432a58ec0651f0e2d2c5118b4928522d12574c74b0da342b436890908faf4b2c0ff805b0fae0114ad58c390b464b2c970801904de09ac54c8ab591820eba549cbef13520ec45f349f58ed2169a438c01910e1229e26288a68f8701543e140138032004a258c38309612486032921886c30e941b048d38aae314245ec57711a522962c4892090e70ee4439481788ee205a356c06513e90f2e25b83ca8197131c065423180321ab2117c065046108b6032822e83ef0194116408583ee0212233c06508cd1b8e1958b2c8da7111c20384b706b6007425c83e8804f01e403b802689a315ec2bb801909a5130e15388bc896315342684269896209a2256c0652bed0ade6b39594842307c425640e3856e1b4a040c1930dc501d67788f0b03b638fa022c081100650241088e8b010230ec0418301100601d4190804500f64f0402d92091df6504c261843b1d4e038c2d3407584222a2474580810106169c54c8589114a01d23b4c06501c5130e3b48065098522965448019291a2ad43e8954480eb200c10885a70b1627f4040807510ea16344bd8c391d1630ec21d8769967e2f844d2876917b1130e0e88ae9064e2c740ed84c28e9743247d19091114a404a193c9c11711084604088032812020c19385310a7e3a2c2cc84eb0a3e020461d944f04221d2c13d421190063a2c0418081064e30ec196944f1df616642758875042216042ac8a9917ba213c0328a9297bb3c1c08491aa842301944018efb01060cb4298859918760064520821115272a4c6058ea113822d22451c06511451d2e00c8de32b2a16043a58bdc81033a8c0404b218afa00643a686410a390206745857d0af215fc0418019164214fc09e87b50b4e13042c58921291a246c6ae808119fe5392590ce8b2a022c821c6d0a1208e42dc856838d20252c86745857d0af2200c041801903fe2c842cc8531113a1d34a5a915d2732088475ed2e1075d2c8600c84bd0b4e04f42c68b211e1d16fe3a685bf075d3a9e74790b706ca42b2590c291047209ea574cf9d1efe3a9c7cf49e19c7a2ba4590487593c221d4854836b1d1907be03281ef20fd2f765f18be1134a2f745ec83b10edd3a2e7458ebd007e532c03d461f8c3e45a47708377234d3af62d48e8b035a020c196853f06023af42d280751ce23e8c74790912196411c2749599245248b275ece8b247e200c4bd85a49d1716a49908e8a992f329464b83b113c93ace8b2916b07fe3d12753c38d1f1d3a9678c8f9b049a41c22b2c0190ac93a2e2d480830a7e09ec2d4923f010614e400c85a50c823a2c1018ea3807e521c03d4ea19f9e06248134e9b84b24332745c587040e275c11c949c8b8f171c5c44e7f971617345c64e7d8efe487a73dc11727f539e612a824b1f71315e62b8c7a982b30547164e7788ae115473ac407092524ae1b0918b1da60dac8ac436186c224aa4a1c9430a8d32a66528a81161e027465448fb87e623ec8b14e719ce23a549928e8c9ce339c48468383217939c61be8377212d332600a9262936f053c2cc89b6972b382c840819b2279296e8358e31237e45ac81d8a5b219915b6914856c971f4ccc21949e393c62a125b4cae9166611ec5904af58afe198ca3082068b8f171c5c640a981521ec4917422596d22e545c78b55044a2e5a574c47d09023322551cae916112a565998af504b62bfa1e9c20b07a5287650e8aa326f22a5261bd113186b3ce47e2824d21bd303692683ae95172a2c76e91a306ee4592373c6690dce1232603cc37180e30d412d8c0c91d723ac6494e6f974e0a9c55d4e698efe170a732c5e50c8129f6263856114fa1a0a72dd333111d3956a4781b08e8f46dc7f4917f0e8e38aa64ac1f7252e449a2b2c6410ac92bee00c871b0c4e4b6a508c7cb0b46161c5084ae995f62c2c12d8ae898b72c2464a95d518b5315e63f8c572baa2c0a729cb17196a5754630418b928e37d480a818b1f4923e68d988f922c21c5a71ed41f1c79393e14581fe899b13342124e45892611242104e3d87ba11c42398b1899f707fc2ba83888ca31a1c328849c925733ec94f892a9c731ef434146558af6195428593a09c0f52c40bf4177829605da479c8f30d05381638d927c9bd315ec6cd4d438032147c2cf87bd1a86186a6f1ca410b49132607084c881f30a8407c4dc5947a2f5c5e095cb17a936ce3da904c8a6b3e6429a90069b4f16343784d9b8f6a24b46ccc6590d05361e29c84d29b0738ac7f48195218d251e4a38ddb0312370a507c6c5141d35ae5f18be1147e4ec45ee4d5f8336065c6e04c778a7e31da6acc6890ba24b949714d4fa50e10126a2d15d28e1350e2e286629a6718dc3414c5189ea160416b8637001a243a2b7c4e118a215ba695c2270a39346e95f817e87830bc41e04bb78d06366c999880b176d33ee8ac929f1d7133e6520817e98df31bc93d48b391664bba67bcc4f226d2ae622e847715710c2623a830887cf0f9c1564cf386be3b2a65fd5b70b4d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34241ec29f10792bfe599829b15fd39e673c8ff5048e4442768cf811f06092c7684f83a21a091c7f74f81a276437c1278fc49eff19f434088f29eef39747e7836b1fb53dd61f8915e9ed3144c2694f65921e12341b04b31940a028c5984f5b9eb616a27b1cef11d213d7e3bf84569eb70d4c1e24f59802a27f27a5c0152a613d0e05186f29e7b263479bc3b307722e2279ac9af01462b4a6fece3d1bfa32ca786c0c320d1056e006815b273e0d6a465d39b1e1a232a796c477157d36362858662919f233c06380c91b190316742907d018a37aa776c77325b5232e9cd8eec81b30364abc4237a552232c11b40bd817a0bf400a890f073d23a600c88e89e571da42d24f298186385a793c6410b49191614586449e4b2b4c4b583b115953bc67788ab101422632790c01910f655e2578c99b132e02744b44649a10e4214324908082572bc40954eb79c2a030c75b4f1baafa268a07cc99712d2266c07c89889873025461c4f17841602021e9c0c307a53c5623a865087670ed41d989969e27457432c851309a12e3e344952a93832f845ec83b113490c9e4e08326904f11e44134ab3a602319a554c5dd0bca134a498cab318da2aa21a3c93109a60d1c5c74f0d8386134a785cb6715622e34aea8b888a8b15148654f0780924a122b6c4e10ada0b32640c9d9190e0ec46404f0389de1d5a265c4e309960562570c39f017927064e08ae1132d3c06a3d81589dfb13d49264c71a5a24e6c958497989ea31c2053cefd014e02944bc4efd961e02844f246458ac2191277dc0a11d093be61d283389def564c2694ef1814e02944b4469d89c20e0c34e4e8196e60c564c583b716f90c3e74083151c5a0c3c70a4315862a0c448b34eef86d2464a776d38d09a53b9e2108425085a153a76ac6830a261842767cc6706653b1603290b68fd303bc79c46218c42172c8ae87e89cb313e4638c41305a52c8e90d91e7086124aea289247177d1f261c28e2e88e321f492380d9083d116e14c82a718e103ce079847108b50f8e8ae8ec486fb55e413843798f920f8c1bc916f06fa3ae21b0c36112562c8c72c4ecd837e089a765cf8b1f9d3b267e89171049e43a2763c0ef01d6285a762c64512d933ce1bb8cf29c873b1475c81271c853b1609481231e8d2fb632c890896470e04591438d97da0e32760c4b52605010e751804291f73c6c12b90be86eb432c8488375216d23b6476850a91f3162428e471791f21c5c1ff88fa916f22dc5184ebd8842491c1d748b7916e282a514cca305e122de51495d51469226e44d88b706e20e0c79f4eb582121a0a756c065032e33d2753d3b117113a960f58354906f565c26388369d4313cc745c5ed19ff16dc3e94a9183d60d6a3faca911d0e1fd48494a9195220dfc1c08e94952343441c18e9080432a440104c538bd64332536cc530849156e43e84c883d7156c0f547c19f8233fc17987c114d92dae4fe8b6a9c7f039408840b7816e00ec01b8e3e9cb33ad41b7914a9817456c605918c9c23036c415467b81b219ea6b3c4a30841328e2b0855d12d932767d1870321211fae3028a98899313243f54c59a66231623ebc03d0fad314623b8b0a989f46541b5916698870e4ca4995a4987744b476981231ec130e6681873298170dac76a4be7977e3692548ca9127463a52388cbbf0e212dae38e868295230da45484b659c22506258ecedd02463daa57ad2b905592ba64fe83f90d052a461b88e8694cb42447478383219501160df804486172e045b28b7d06162aba47bc47308e22c2a447c03718851f5e01a80391c850d761ae852a8e6736945df852a8b871a0433f85c30e650d765df835c8e530fbc8d845f187b6223a157d0cd21220fec86340d3954e2d245a680f9167502de74380331e31016e0bc85f0808b05ec269401f803e319a021c80301060c0402283a5064a56ac19583c3016e15d402d93e51c82168c980858314ca25ec78781cf040e2bd40218cc100f610d4314829110660f9c0f382c90b8e2d445c38b8b17062e34516898d110a221c15780d28b8f2ba465085c70a9615ba1f3c3ed07cd171e8de819120710b2683f90cd04ae3c7202dc083008a0f0c05b857503660cacad58325074a0c0400c85590fae15fc0fc857d11ee184c49687b502ae2c843a692e100b6140403d800f005209d4a2e91df041206ec49383ed05922dac55a8b1d17ce460a164c5c718720b2458e819723050b261648c4f0e52302c35391831cc23f24780808b152130e67528c4f1e423e9c1299082836f46540db9166963b3ebc77a82491f7d2ad62928c0b06d6398475682531c9923de3eb80b703f215f42bf8559008a166c04195ab064a006413d8923044e20fc75e8270907f09ac9cc8b208faf02dc022859b010656ac1928803003230eca0995311e0e01ec00780410fae09d458e813111ee25b44a747d7808a166c40180b728263c1c03d80411876156400c827b107e09ac55a40b7808a56ac3eb80b718724f946518202987302dc3eb80452b5600642bc857d125a33040ff452589b61492605cfdf21f609347ac4be789ba065c2564b6b993a3a940aa85258a4a0b321b3cb6b06ce3f441b78e5686cf0d9c1b58e5e96d739647e683811fb902de3eb80452b562dac61d80b696d71f5c041804507860cacad58301100600645b593010f96168c356933f13fa) (ReplayFast.packedGroup 6 0x3b5233cc0a32bb1128e23b8ba684bf097c47d429b88b62bf457f847705350d2e22d8afd15fe0a6c1a5829901462d5c53843df891e128c73440df87be037a2dfc833143d117623a845d140511964948e0a86fb0b04345881c803f15e42be80f3003219e4021827b044e16fc0fc92c924024c1c005800f08ca1f1c19d8333143e007c44e837c88cb03cc33c85bf2592124c07a80430032167c3f185bd08c916fe0798679092603d400c857d0af209ec1138043140a1f8c2df93d125f2224c0058801063e513c6c183269003169c48d858d1002287a2dfc0f5067614c42df921e940b03cc33c80f5003215f42bc827b044e166c2cf8a05107f0c7441f83ae940b0f0c2cf849301ea010c2de840516b6281467d46798afa03cc2a18c43265e4b240ce80f50fc6124c232c2c922ca38ac8db91bb1ed640d433c840108c932562d3858d1ca9310e07a86a28b7b166c2bc857d066e237c28d88f30e9a16f47584c3da61210ca5e5d0c307ea434a494c0c31d5503ce00c857d0af224a2046c08d01e6224a1b2ccf306c92e8e20994a680eb019403a496f992a543242cc57710b1205e40b896e90870c946214591803216423e5c60b1cbd164e2c98c3c898b13143e543cb80320f2a0a7c14f1085074e0a681d2963f18dc72248b38b3222ca53ec14b19f123060a588c0913f157453e48598296227a36bc3010dad215e3218858906b13b442b44658a0e20d2079cb1f01e61192230cba308c22e92236cc0117f211b45694a4d9796293275ccf291d7130ee14c8b3a9797300c5e595cb180108fe149823e811b023461d446b88d62b4a4d4c0a3135133c695d937e8fcf4ce4351479399e21f9a345c7930d160d9a66ac3310676017496f4b7196e20a6455f4a7594ea0f7243fc40b1de5200640082b68d4721fc35196451dfd2b66371832903612a5640c8cd5152a25be56c896e9cbf0bcc2174e5b8982396a723c555052538ce1368a9890ff3ce443f8fc487ff3c7486683ff218d259e8f391dd1f11049e4b3913a811b049c0464e29863a5652710d3eb240a3e526e4c1af00853476a7884c12801334e41993ee8eb3003caf8429f853e1d62648cbdd29a92bbe0728aef2add2b9e84a8cf51f4d086e61c81fe837b06f410d468b84aa091c3454a4f949e42da386cfcf0e1a439a509d0950e063e9a4acc1a300850a6e4ac829b1426572c5734c639f26523a31ec28d052618f41204c5b9c66063c81e4a1d8c6e564a502c1fd09261f8c7dc8fe892df32cc2358cd2904f25444cd899712d2265407288270d0e0a9c96a4957941e03e2467c95712de2812062c8cf01891fde3fb823e8fc7124c07a85eb1c7a0f743f194351439049e09381291c8d2be66318f408d971b2c83f47db8fb61092510ce3107ea38a2504d33d00164a1242fccf10a551a6642f8ff90d3237224e9c0c3131924164828404939f2e0468e8b7c92ff23c455188eb2cc6316a4b7c97f141257544e9495995f228824abc95712b2572c4b79663139d2c26482896294f30a9c6f5412d94f204b46484a7b813a29ea4f4c9e916112bc65788950998f259c89d8f7104924432449cf611c42224a580c4c105fd116e22d8b3505362c0257fcaff0532331a70bcaf31cbe385c3818dc29bc306440cd8de09c97392c78f47e38fc611cc23f8cd693932724b0489f89e632e045bf8b7d2c322aba74ccf9318cd2e7e74c8b9e98c7391c1b58f5295fb318c57e4e5584e63952769c57503fd3ab61358ed09cbf030c4e8ce5f1dca3ab475c49cb9ece296c4b3c96704ae094486f49679e5e092c79c43e587ca0ab24b2ced31dd23cec1258f3092b3281c4e5825b13a1255e4ab896512b2096c4b34ed39dd2095c12890e091db23b44794e21a1723b4c0618e2085970b2c4cc498984e65592165c995132625a416589889f8700349004f679ece41fa7dfcd330912195a771cabd01462662368d0cd0da2249252dcee31c62030c52d4ef3a6663bca7dec19b032e36f27dccf6b04b246ea725cdab0186392a7dbce8520f20dac83d4fb3884a106c06d929c87e3423c84c83f121253ebe9858da523b93eb693b944c95832b04a474fa19f3642540cc8dec9f3f424467a8fa29f2f09aca4f4f95a66e486ca474f93a6164fac10d4f91a92a086a579cf8f1f2123ee47d907c86e70dcc99490b886e72bcc74383731d1906160c2827724c537c600b94f087230e4492384209b7f36fc7d090bb033237c27c8cfa50e06424a7c7cfa5219e06646fa4c5d8cf609c2585d4c729c60d6a107cc5d041e2c2a62ec2a70532317274cc2a71d312c8e55882a717191f9659187e49f13319c37883a28dd31ba4923841c9d330a6c5564afd96320a6c57e4d95a3ce2b0660c92ce8f272b0474c8d9506d61e4c12790dc98c70a9c14c8c629e5b11d47964c73957231ca7c3ccf506cd3dd690394fc987b0bdc61e4eb19efe10ca3c9c7931d611f1e6ee87c724353bce963844912923dd21b2d15106ca3aea721d1a323520fec8ab4d959f7e436c127911e89cf36547798e4306263dcc0918ee4853f0a7c27384dd22e923b633f88ec9eeb4ccc95e4ef39c16446c189913c94eb29d423f847d171929d655f847b15611ca6779872907f63dd2394c72922d5278653a8b7700d627623e3d4c70f8e0a32232cb3308ca2caa1eec9e107b93e0e31c9388858339e41604f818146)) (q (ReplayFast.packedGroup 6 0x17be205843287230fb41c887bb1b461ee4799437daa8a500c27b93970b0210842aa837c81a72174228401f803e14fc021801f01a617bc14e86590c4613cc00c833715323da22f7c0172a8a034c27985ef003e034c00b801929622f721f7c3fb07de4312069c643003e006432880172672010c1e1859b003e389c2b394b1066e373413a88df120a0bfc11080151022504c21d829301a519462bb8a1a8c87010c19d45bd8d0209c22d9c4f32a8a17a200fc043003d097e484827a803f097c00f8019151a169c2988a4104f5097e021825e823b2f845f28bc317c604745ed452597e22a4c5668bef2c322fca12fc0172672149400f85670b6625cc05985591c8e097a2d9c5250b3216cc00b89728b67156454c826f0135149600f833a86fb2a642168ed4803f166c2cf8043066e007c7898922803f167c02183370b360f0c00b8301003209ec29280f5106620246b9801f0aee15ec5208fbf044e365460c88c91f5a106a00fc3ed2672010c059856729620bfc30794070a9e007c202927106f9149600b87e689473b9c212868b08410a5e15182971559117627985e688b7228c59f401f803e0d2c0328f6286cb0d94605441d9b8638d41278e0087c738c46ff824f1b810236046891685e7044c3a342d5a7e61f1c65a425faafa255a00bc57f002d0236b1a92f8805b150c46f81b0802f005c13c802c802f02342f580168217432480985072a9902360168019011a042c4528db8821700b40468579002e13cca018ec10b6a150c00c85a70fe22a6c758810b08263894098c34b218d02362cd802d002e09e4491402d802e00b43a1808d0262249c66a41318032005c2bc802d011a54143a1885b0ace33541e182d5123e0bc43e581cf0e86105c1f683012af6010c46f840508a2007e021834b104e007c70b8f871d7100b600b802d011b189c2cc893e805b010c0168493002e53542db85b309e6357449385a712360cec2c585a1251e4f44202821b064e113c046402d808615e4179841d0032005c27985db027a0f0c16a88a505e200b418e840d082604c413a81cf08a20f8c1a5938502fa521c12f402d883a006445280170c461a0c2bc82f309e6176c09e83c305aa0e9417885010c260c0419b851b080a09d431583ed0b8a073c2b3845b0dd211745df828d0696209c0fd801f1c2e00b455a8eb888bb3c2c61a8e6f1e5a117222dc62b08b2123c32187f708ba30d220ec579002e13cc00c94032a9e16c40ab833904f6169c2c58d9504e10bce00b8cc1251e0cec292801728be00a4007800d251e33040fc92cd07da15e42798019074a166c1e1815712460d643a68501066e10746ca82f307d6531c22d43098612128c55f445b8c2609d422d83891e15149600b945f005200349478cc103f24b342bc84f30ace006424794c706760cdc2cd83c302ae35cc6ca89230e9a25b4280862b0c2611641f685c504ea0cec1d2845b1e164bb422ece6f0ca22dc222dc30108b641fc22e84699c1a063c810445d8a4a064480f445b86022c246508525036e2bf212fc11304bd0d2e40b8819162a2ccc2348b2a85ab497476940178afe005a14dcd670925097e0798746824f3e3c0938e72847f3adc8484127832a066c0618e60822716f486340f38226280407989ea8227117439c40f388d2281a06fc09505a9016e02d89f9075632da022c04513f5016e1d483b713e101164e4895e803f4e4457940178afa03cc00f8017008606a42a18273008a3af437185a715360b22022c043034648242a181a900323844404882d2af652d438287110b4e0cac20d4017803e15e42be80f30032005c13d8227008a49e494787cf0842037c2478449243d011600c857d0af203cc00b827b044e007c02d80450a62166490f874d0efe4ccc247841e808b016c079801704f6007c2bc857d0032037c1688045290e02bc04981270b4e0ce409e877d18dd011600f801901e615f42bc801704f6016c06f82d1044e07fc09385a7067204f42c5858d18de011408994fa824f016c00f801901e615f42bc801704f6037c113859b107d037e19d87f30842166c24784491211016e2bc805b0b32227406c8ed080b720cc00f857d0032016c2d38339148604f202dd57b101200642be857901e6005c13d82270b36242402d88291da1016e0ff822104e20a2ca5a4017803e15f407980190a8609cc3f880df08b607e40fe819d0fc6016c2d38a89097a0ce44038589153631bc1498017047a0f7c05a957d04bd016e1d2859b063a049c9cc938908e2016c11f4127851a0d2c46789650536049a3e3d3f3166a11dc66b434b8032116424787c70be6233c1a581268fc70cdc19d8fb308423b9c2cd848f08924ccc76a445b81be1fc41398543003e15e42be801903621f8c2cd845b2992253a3f1c5430b4e0ce42c68ac088b71fc40ff857501be09cc00f859b075e21f49c4828b189a11c206fc7f104e6150c00f85790afa03cc00c80e110662024abd835901be07e494e9503033a3e4406d828d0e0a3ac42d383a508b610542288a95119e44d4774824b220d116e1f68301066e0bfc28088cf08b63d9c52d8e6d0b9a301c48889131865116e22d8f671d6e4bb467b40df8a86007c00c81b101be0b44a9c8ed08b7b38ac0618edc81bf16f419d405b8c86123a022cd9518ce49c42c5805b01be01123e3c6830a3a1dfa345c48f0892) (ReplayFast.packedGroup 6 0x4e6432286828cf723c41538643942a27a4583412d8c8604b46204643ac5629ea2e3ca6d1b4914262828509206d16e66138a77020e297a28bc06517a510b621685170b7218422dfcb4f091915ce3da8d8a8adf144c17e456580322efc4468f5e88c3118455e44a389463e821bcc48d1eca0de2292c54d08390a5e14b8c3b154d133627c875689633c447d7446d9c76095c6d7446ba1aa38dc0c7903e883b137c2b992292441093e1278ec90626107222bcde50f22387221fc37f1265102e5a98eae87b70f6c75d8eeb06fe3b921edc3db22e60e048e143db870a0e0c8b643359c12370412a8e30856f25746af8c1485372fe42358be0849f3fc48e2824f221d09a6134949883032ff423640d984da48ea03dc01f00f600641ec866280f70f6c00f8181087e0cd400c807b01b233520e1c1c30401036621f923f053614e4298827b04da03642c382b70086102c19940d9925e0362205c5bf0b490f6e03d8181003e10fc66a8335247e0a6c21f85a50b7a09ea0c0c3db0fb6106c03d801f0032115c0c0840b04f6402413684b10a6214e42ce892e896317042c7950309fd115e2a185a326023844419929d1311102e94e8ed087b701ec20583db0cf6115c29f95b704ea21f222bc01f09620f0c13d826d091e202490e845687b701ecabd840b003e0f6c258c3c30a8639049f2848f1012115e574845687b701ec205801f07b644bc76843db840e010c10286ed091e0cdca428e4108ad0f663b98e4086fb37d486890931d2212c482443358a7e3ec214dc84f1d9d01ee00f807b084200642d48c770b4a482c2a185310a72161c522864107b209ec0218333259e16f20f0c203001a4a1203dc07b003e00641ed829b0842466480481f507860e94180818103c2061c2a182730d5a4f942d19301016e3a942c48f7d0042245c1be41e191a20604210919903ea0f1c1e183a50d5a4f942d193011d4a3df401083350d5a06040f043db80f602ca14dc07b003e0064212829b091d0df6292837d12422a8484841e183c235aa19acddd04f50a6e1808a6d0536061c2a182730d5a168c98080b70042162448b90c921222a84809429b88420f6c1eb818105360cd407d85310a72167437f892f04de133219ac5a30b1e13fc925816100162b9214dc1812012010c13d829b01f60eba14dd3e511be09c2085d24f04da2efa03dc01f003201ec61f8eed0b4501ee00f81810842109400c848f07ae1124085807b0a86167437f8f07128a1a0a03dd4870032190c2d184ff02be2b940ae807a830314fc382410b803e006408584250842123c2248c650b1a4c0434185390dfe3b342b2410b884a1084247844907ae319414d83c7039e0e941f6801f060200640f383350302150c2988539065e167437f810b09a608fc34185490ade09bc36890ca830331940e783a50602190c27f815d0216010c0c085c712c51d1e4cf89b10bf61c3239cc68709491c364d7951f13611c169f2948c8dff167429c8531084a108449a8c65091e134c2b283d7113d1ba659787cd1b7a06246e945658a6214e42b246d19c5e063c81c45658536123c58f85648c87168c14d864089473ef4711410b945a2e1c7538b8a80ef316c0cd81911bb500b61bf83691ead007e03b801f005a06a403c81a3035e061c00b801909462a2432186d1187a042c2798ea1027a1764aa2410b94b2042a0aac1551f36137484a410b8602042a368c01f005a06bc1808187034606a432183ed02151a2e64f8fa68ca34014a35901082173e8c848886d0215190e00f802d035e128c00b89f48bdb565447e452597c62f8451f95cb17850cc6678843a80ef007c0168077094606bc35f83308947007c13c801f005a06a425185250bd917be7d190cd111609649e38f1c8bdb15ec62181570bd914961f684a3005a0c9400f81a9034606bc0c38017060200642cd85770baa1494059865f15520884374850119e210ec3868cf51fd639747f48381119917562bd85771a562902292c59b04e6011476844a3803e09e400b9545005a128c00f44cd928a122a251c1a904e6500c1c8448b8d06317426643919da2479435140458cf621f2016c01f0a86005c00c804507220cec2cd802d08f715dc6f4402d8fe2150ca589545005a535484e43918a860e442bb857b1b650e462a187f1296200b45ee909c805b150c19b802d05fe13dca594045803e150c00b8019008a15dc2bd87f106760cdc2cd839111da06c42bd91ed001e002c94494ff05fe130428b923b14d6090c23d85ed139511ee698851287230cdcabb88f311bd0df680c8f0504a2401219ac9e712b627ac9d889ec83ef07dc51f411d933e26c408e895283ef2f8c5e1960917c10476b0489ae808b005caa2801f0a8600643f8811d03ee0e942cd8337066a03d4aa2940304e6296418c837d036239540b59259008a1324a7887f714aa122c1ee8aef1c950df6aa2940309ee4a242c085570da10cd62a183370fe25514a01827306fa00b472a925909460cd420d83d702610cd62f7867d197107de2a18335027a13dc64a411d803e1fc400b9545280609cc2a1856700ca1da42d383a5149a07dc08e85250baa11ec24991ba83ef007c2a18337002e1da43f89545280609cc0c3830106fa3954016820924b207dc37f872707224794321867d085a32e420d464387da17bc20d83d701660d2c4e8883d1d91))) (q (q (ReplayFast.packedGroup 6 0x1ef4288827b09161786abd9291040d0fae3a98dcc868b02cc00c80450a1618dc31c83c50b160d142d185910f7a1444258816300862dec50787e6868b011432e8344808b0f142c580190cca1224331857725b624240228ed123da4e5c00783eb084116461e280190cfa205c2854345803219a421287db0cca167c2bf850b098253fc0598053101220ac1a294f11da10d162c881b1080a504c3f3433593522f6a152c43b048302d4031412f8876178208ec48108ee3002029c05309ea007c669811d09e613dc1d7411d80a613d400f84b9023a1d64120411d80a613d400f82730105014e08e84f5003e13dc279805300ca271419a405389ea166c27b84f3097204bc13a80b31116479402280530bdd04be08e84eb09ea007c2bd84f709e63ed415b93b32199047627584f5023a3ed425c84f309ee15ec00f8279074a09cc1a288f1054a04bc8f28bb2868b13d400f83a51b89047627a801f04f20e9403282731b8a13dc27584f5003e06c4059827904e601940b583a5068a04722f0c7bb00c5117632f845c894b13b432c85770b3211be8ae8ef6888b491ca2893f085730ae44204441a062063c70f43c9a406485218dc9552416118a144c16b2405018e0318a0c81db1a0c28580ad82ea4822031cad300c62b5c343896b102602b456a80ed154e01ac37282751585078ea588c9081db03b4056c81312d62b4c0318ad7015a2b3c08181e300d63a0a056c81315a625ac05681e38faa2a9a056cad300c62b5c34384a50f0e1de43c586b700d6581c1e48e83158604d4ad9921b07ae0f1c5688bfd0881018e56980ad10aa2a9c0318ac7107e01c44b581e315aa1f3434488730a461794ae095c526e64ea416e8acf0be619d42fb85f50f161e1c3c6813b026a53a4699923b0e6e1efc38987790d5e033c1e38ad1158a0c6c30d8229088a094427280e30511078e23780ad10a217840f18acf0c06427438d868283c72b4c031883f10aa2a9c23785e104ea2b0c56387950d661adc384878b093e116443289771589018e4098ad300c62b5434484a50f1a1abc23785e5159e078c31a8855154e21443b9896b00d6581c9b98ac30276565460c80cf0af61ab22f2c855154e2b4c34488132b4e01ac4b541e383c6018c409816b015a4dc43f141e380c62b5442a8aa708de2b4c05685fd0bca078c202912f250e108419b833b078e0e949d88949159d179642a8aa708de17940b18bc48bfb204c28f806315aa2b4c34480ad094a1e2c3df861d0be61a0a0f1c8550085018e2378ad3015a21442f081e3287e2b0c34181010be6180c56787750e1e05c40b5853f015a1a0c3018acf10aa2a9ca1f8ac3020211bc2f08ad30cca116442d8ac90f161b2435b8771274e043c2fe80e100c60f1c6a7842090b72b4c409849e8eeb04043c787750d7617f49a6810d021e0f1c16e80e100c6107c22c86251df2127a42ac27915aa1f54569446f95a611bc553827915aa1f563ea8ac888df204c42a8ad515a62b3413a95b315864e9c2378ac890ab25ac0358ad30d1256cc9d4484f82064ffa3cac1032b0d1aa60418df2815b02b4506438f81ea3c72056cad30d522b540568acd10a2162c452884f071d1aa656987690b16213c3ca8aca871f25ac56580bb0ed2160c563806d2a56494434486a90d5e2b543a4878d071e127c13c8ac901660f141b780831b21213e2c58f24815b2b4c3b4858b12d63c9456580bb0f2a2b5413c8aa700d6033c357878d015a2b223cac96b0d1254ac0358795154d20fe56383b912d5204e56986c915911f56364879584e653e450646c9876e25aa316c6890d0e300a179d0c700ca0bca0dcc54d03710c5e3eb888e855f471c157961322d10b2e2ce92131a8907d60fa82cb133107d62d189970b520e94ae287870e9207d49f2858b0b1a263c4c28c6d05ba10d44c942cb8032284457841f5859607d44cd42cb85960c5c1c5c01914210c5e4b485a30b16263c98089850b520e9472080191336265c34388130e9e262c19e88a5131a124c19f845513290b2e2d489990bf20b2c3e295c685970e943c789972c6226320fac9510b52168c213810312d2161c2c4858b074a00644cb826313222aa48cc81f5078a1f5416542af87020dfc770407d8a1e0c8c1c5405d855e0c5c0208959178a3274180879500ba01f2157cdc921223e8c3168697193a20fc1f689cd0d92433415783f52182167443f46c98c4e2154a38462d941e1b24866862d1f451b267d195230d910c5e15b8fb519390b7e2fc82df062d20fe4238c9c907b1a0c1369388905b00d40ac46078ab205342c588f31052504c00a839f07460f0c3034829a40a47741e18f1087d74ccc47983ea83af07e40eb9338904f166c32a481da8364fdcb0548199c923d541b58f448a1314246129180902f0bdc21a48019f5e2d741ad47f78b261dfa3f3c43b138a260c59b8e6d1be51f8e5068ad31586582456a47cd941a2b4c5618ad500da50aa1a2c23f02d60e943798fb501d2030c1a28e1d06d607da0e0c1c1177e243a221cb6d17222d642218ba088d7377c235446988d2066c0c88dd08f97013c3be47c78d0609bc47047bb8f7650c458e47bb9e723aa409291348efb13bc16b475786da453233dcc3f1f06198a096c94111e219ec321848102591c16a6c92171e5d193e23b829a8c9b193432790d88dff434432590d28c8b) (ReplayFast.packedGroup 6 0x1d342ab81ad03a30e6c23180b303a20c420d6c01909d6032429980f309a6155c2cc85430b3e06b416b800b073e3d72188d57d0e8d06b600c84eb019214cc07984d30aae037c2cc8655035605bc2a1859f0622124c21091e5073e06b2079c599003213ac263834681bf167c2cc8019019214cc32a81ab035e05bc2a0854309d6037c99984d303a61d342ab8a99085a0e6c231831101e64cec76b8ec51c862f4a079c3d7063e5504abe80f323450c7e76b80b306c207445e843118b32150449140df8b32006406485330caa15042a184eb01be248c15240df8b32006406485330caa15042a184eb2676179c39480df0b02155c67480c90a864cec0d78701010e145a06fc4eb0b32006406485330caa15042f3854326761ca42cf81af0af2201c7bf83112732231c06f948b010e2a2c63a42a58836493420f422d9cb64cec60440bd817a0e84a7e41ad88c622020b7c273019306b4064801f063e005c3ff822d02de14fc2cf859909d616042ab8e330736087449f8327110106b60d680c8845b1664064853109a24e6400c859f1bc605bc00b801f0ffe0cb40e492bb045a1b120d6c53f04f505be064801702de4a1c0d685590aee0de43fe80b31cea0a921bcc0c902de0c7c21880c90a62005c0b781ad098e14fc54c928709d61844136837926362e8c1d74379835a1564064816f153214c429f84c70fca0c7c2cf855706020e32188cf7f085d0be608486650b0106b62cc801909d6032429880170a7e042412f416f803e0322084c55511b9032606481090b3e16641d0815188c642da084c083035a05bc2bc81510212167c2cc84eb0a3e00641a383a108c60be4974844116fa2de43b78b7e85f3118c33e85790afe167c27580190a5e047c3a989b70c4e1c741078c5707be1b520d6c1090b3e06b42cf810905f2020c42342f98856021a0d6c0831dad05be084859f09d600640b7858102a2129445986370cfa18cc32e850f05f206b4966839d24ea3b5c212800d07ca0de463a42f98b3e13ac0b7858102a218c431c92090b3229ac00c88b30a1e18dc08480831dae0b7ca45839b08c6255442942df88763c6a0b7ca990c4a4e7a0a8c4eb0032487cac982e70a8d04261cc859f28ce5504abe84eb0192054492682d7001604244bc816f141e262c4c68bdf076655720b7c4eb25d209d48ec41098afe167c275801902de283c6c18511021239f4079416f8afe262c4cb898d13360ecc23a91a282a3519c064859f2a8255f416184eb0a3e05bc0a892ef25d2564c50788d31316264c4cb899907360eb434482df131d08b68ec8f4b013505be06484eb02a200649cf8c5882a3166427580190c4a0542064c0c90a1e13ac2a386250b3200640a8ce0511cd037e1a38ae08193143c275859f0b3200642bc80c905f202f43bf9348819313ac00c8346810f0544376859f1dae143c2cc84eb00320c04064855903a64ccc8ae9399010e0f247888e211efe231c06f40879fe6211c0328ed7060250547ca8a0f0fc2021c76583111b2628841bb86968193167c7f98151108e019476b850f0b3200641808f930dfa283c3f080870aa2082c064822d133a1bec3a686db22ba4e641548f8a8193211c032957d0192385415486d923fa077422b41518b3e211c0328ed70b320c040b78ff30e0a3e4c37e8a0f0fc2021c0a883b5019238546d4869704b20fb41fe8e311c56189c22e47058602167c76b816f0a1e1664275877882df06ac28784eb0a8e189c3128a99136e331a0a8c30f0b32211c2758ed70a1e0c040a887791f26154437e87e1041605ba37ec1a51d3105be0a8801900ca2674382874c810f006418785991fe6211c03284eb1dae143c8ab82a90db21b748fe875d0dfa021c0b7957d045a082c832877983a61c168ae822fa7320eba0b7c065282a419410587912312522c2ab843909a64ccc8ae9399234246a46848704810f019470f8055006208bcabe8047282a4194105816f010e02ba117c06505521b7437e822e8eeb1da411047718802219a0c4c50708ce1b6c34784e903120c4c29441a7834e010a0ccc4dd033248d4186884a8e6f137442595e483430684504471b801a075e0eb94bc8e2706ac942470f89ae14a49b7922c8d9338c48b58313237d18be6f0904083c7010c10e876903c609ec93e855512e5078e10e827b0ed2169c31781e30d921b962ac93068d930064029892c83c7087413d8769003245740f1462f843a4ce47038404843b010c99c876904ea248c75686c483931da4032806303921b2495d8639273209ac6f888fe83931da410e855914d64aec31c82210d060724136801d10f9087610e92b30c5d0876032898300c61da410e8b3f014602cc59b8b49076e332c735462f80ca18bc03146c980ca1da4364821f14fa1444453862f8c5e2d22364c57b0aee1da4032937f039600545a489030c5e18c425e462f8ed20e942b38b3b05422d342cf85770af6260c59f82970ace0a845a6811710ee08643448d9b16950a8631782a1184519d6548801d1ad118d677791b88c3730fc2d145fda5ca57122fbc017040d11be32d846e8beb371c33143e5886a0f922f7c5711e4517962ec858e8b2301b44c6448b89c63c02016cf49005a3d1c1b68f3e87e32ca416743ef87e20fbc5e543eb806a00bc6c443458032011431a863307d6142c33e83c50b160d142bf85911c82)) (q (ReplayFast.packedGroup 6 0xa44ac58b8705ba17b2326c5a9074a3c2a324ce410ccd190e0d88405167d06268639165206a38ac7f48189236d18860b7831901de282a2ebc54325ad14863d5851683c315d40f0835885731eb43cc87a709b216ac15c85210bad11b60c3864284a32a6c2d1405583564a3c8b4932100aa1bb4707846d00aa4c8470786490e26003c278864f0492380a02ac64d00aa188432491c104a2442a310c62703564c84278928f01f63c1c1028621029209ec4a5856303ce432c3688ab080ab1c4c00784f100aa4704327c6312a222a3c3fd40558e26003c275864f0c9a06ac990864900164a3c27884e50802432c06190390da201543e194b7234e0c046d8850f072e3c842a3464f83563c1c770464d8e26002c41d86492216092489c46498dda3dba310c6ed0c423dba321d1c900de01c44ad46338b3a24fa318c4eb0b6e1fec8ef865b0e321a0a310c1ab1e0e3b84091913881570dc4055460d97ce4ac2047c6cf0dd6023a13fc39324b9077e0d593ae837301ec1e240ab83e6152c04592810f6202aa047c1df04fe023c0dc41938626064c55043ff816a0c7c1ff8b248c133acc30483fd23750eae4c583ab16e90ea60fc83a884bb111c12e86748c170ca42d24135826a1e2493293ba8c0f4a9c37b45f18b1a08843b98eb4883f140c29d846f083d179e00b91f88b871b4c20392f9001a003c41b451d8a3a46541b691b68a3b14748ca836922cd154619594888a3b46541b88edf2af646547b683711dbe51fc8df8257226d14662be80528a2f1384360442f898210ba281c08711d113f62a180c889d71a0445842d987860b62266c60b102d0c5e1618316890303ac577447589da1882238c5190fc9115e27086ee88830064465442f897217c2215d1ff1615107e00c8d8c843304dc10c441b8a7614cc46544198a7615fc38388e9038611ba1f4c5a707cb021c2d243c99c82006433085dd0b1d0ed62c5858708c6007c00b88ba875b3bc403195dd13050ea638d8af6873f0e7c5e88065160602cc11b8502873f15fc63f8c7b14e60274581439d89ea53421cdc08724150e361f68af486f3520c22384c729920fa2054c37101510d1627e951285f30be42408475160d0be66288c92825b0e942bf827904e604b20e9d4b12a8a16040e9855718c60e8a179c7f711e508be13c8a9b0b4d0186043830e808b0184022812f873215eca3e8087036215fc097859b02ee15dc46082d7001e49344a7412f8b4e162c3b48150808b04bc244865d0cbe018414d857b0afe021c13c8273008a169c54b858b1862293c23188751281089e2608019044e513491d8242825f021c0c3857f0536018411782f30b4e15ec2bb8019025e2fb41a2412f810e061c2bf829b00c208bc17985a70af604bc7898344825f15fc04381870536018411782f30b4e0f1405e857b06f2504c1d2857700320be43da86570746243c90384110f7604bc3218f7b01d10be62bd85770afe147417c4379801a488c48c42f38b36162c3b486d706e6118c8468e8d21762a94807422f80c20a6c2bf8087034608bc2cd858b0ed225841b9827904e6118c4a0422f80c20a6c2bd85770afe021c2d388c105e608bc26842f38afe15dc04385a71182067495f81750c6e18e49bf8f97087615fc1bc422fa6660a92030c01f045e545c04387fd08320a6c2bf94ff00c20c742cd83c30dc62b647ba81771ea211c4179888b00ca05921bcc16505810d8686b8e97214e3eac6fd8c1303310186117951708320184168c0870b4d08be11783610af6021c00c82d1027a4c4c1c69637291d0b462bd8577003208bc1b0857f05a247b42cd88c1104e38a41cd422f86c215fc168857b23da15dc0438379071a166c4608177073608bc268439ba57e197423883ae871b068c19c437980be0c7435f4361810e15ec2bf82d123da06c42bb8087003215ec6d9857f05a247b41958a97027a17745d9429b8afe02ca0b2c0630536193c0b242f980322aa417c43518b860e8a196c68710410c7e324864d0dfd0c461d183c485bf521c99e422d8126210a10dc41909990746adb86290c0217fc2d393e500a6074a0d6c9c1035a26bc1d489a6835b0eac1db8be882df03949e640f38c02183413d40ed8e9a168a06fc3b90d1201bc94c9448817b15dc2bd80190b3603b47bf930b240620a40ba8c70810f16642cf80c9003203cc403915d273206ac2a184eb181a021c0d685990b3e03242a1853301be03cc05e816f08c60d4400c8807273206ac0d293470435021e0b785990b3e032400c80f3100e457499981af0a860ab449a808713b231d41db8c8682df16642cf80c9003203cc0b78806835b03242cc859f003203cc40393330afe037c299854309d62b841cd8463035a3d7c24741ad8b32167c064801901e6201c8ae93330a8613ac152822c81e703240d280f30f2603242a180f30ab213ac2c0859f0a6600640d2859914d61a6c303846303a605be8ae939903562202079c0b301be03240d581af02de14cc2a085430b3e1664275801901e6042490f861126664574152933b010e0b7a079c0df019206ac0b785330a82166427588c90c224e648ae8ed081bf03240d581af02de14cc2a085430b3e1664275851f0032037c22c80f32666134c0e9874d0aae2a6421681d081e7037c22c8019019214cc0d581af02de15042a1859f09d6147c07984d303a6) (q (ReplayFast.packedGroup 6 0x1fc0048065024e2cfc5c4938516ce2ac43448a2d120e0a64b3195df171a11642bf80c70c91057e277832925d1049e02180090b1a01fc3098019024e4c040c8827b04de09ac0bd868314820874491938501da15f400b8afd0c760f7c236834b1c15049e004858d00fe184c00c812723c61c4c947815f270a09ec0b9800f2af2250c00b85f1247e24fc1d28323078606e4aca864b162a2c641708b1082f3123c16041278a3e010c004807f00ca049c4d28a3f17c201ac4308bc3241209acab64127810e010c362807f0c2609ec13580090b1a05e49c280430032081cabd81270be22bf436541278c26454c27683ae812b021c91f407f824e019404a807f17c902560eb8301012a002403281e904ea01fc1808a3f138a2f8475f8bc280ff02540eb8301001201fc29b852f00320a841e2930b240606fc13a91e712021dfc7d742a18b1a0b4491f41e9874a118c13a8b6483af0254093807f0012019429f8bd1073e4e1491f83a518ad049e04a807f001200642c68e04812b01fc004806517c6025458b858d0afe4d0c6308287018f0a6407285e11e71025665a806517c600244f6938519620b546308b170d0e394c1d280c713ee48fa03fc00900ca01fc04a8be3196a16342d39301270a0e942b38cb118c20a8458b409580fe002409380950b1a169c1d28009270a3c2a04ac12700124c0400b846d024e002498080170b1a169c0c89385078a010c57e827512ce4c2c45a809503ae36ea093c065134a1da459f8be50b4e28fc1d2806b00c6019451f8ed917c101fe00c806500fe168c2bf85770af6269459f8be30f6a232469980430166059499c8126818b12c41e2407f8b1a0026004845b00fe15fc0628661025b2bec1c540c58012116c03f869b0afe04b433a8689018a168c2d4861b2bd60e942e280e508b217f49d48b570336274a062c00908b601fc34d857f025a006428f80c5187e16242c585870b8a2aa42fe8d59192d01fe004807f13de307c1148b8c818b147c096800908b615fc9e4869b074a17f42e288db0cd21164062412d80121afc4ba40c5801219d4ae2878b0d6e38fc5ab846d13a5002603f8065018a00244d2876917ca0fa413c885517c6039409685a30a862f444c086bb0f8a350a096cbe3008a15ec5ed80f50ba207a47b8400984f2031400c8009025a0d042bf846b0a5a140c58a8267035614ec0728d45082e11a4a8e4341825a01fc659412d80120fa4062807f00320454128852d002e04b44f78b19196a03941a041158a8606ac28f83e9074a006408a8cb513da31f43de841900da06bc41e956c822b006434495c50f161adc3df861d0be611ac4f78b1918fe01b471f40c580fe0064032895b150e28fc13c857f00122a142d18a8304e60fa4235851f0a860e942f989b5122901fe00c80650d0a031408a8a3f142e09e40048a8507d217341d2807f2baa159c534841b0b4504560628279022a1a140628009162e0fa41d288ef04e62baa08ac685018a0454141c0e508f20a9c7099231018e575a08ac9752cc609e44f640c58d0a19d4062809d12e9031633a845b0d0a191c35f8115018a005c1cf8f3700da3b6208ac6bf054e1a1423c867511aa1984072845b0d0e006411481150506303c60b80170a7e1b0645285a28ceb19d451646bf95b608a455846858d3609e45418b1501ca0a9c0048cb10d0a173448e94ad195a32ac35f8bbf249e3ce430788be8d7f2c54323864b19621a1454180e50b9a52b4655891d195a0f5c62f825b2436311a34dc9eb171208a460d467594a608a44ad445b80ca116a330c9ed171608a460e4657ab962baa325c0f50c5e2494411462f81ca3b1c540460b9fc63fb41c987de8a5b15fc9f2846a8a4b150c00b93e488d715fc71c85a2883f14cc04380190f6e107a120d1e1048111a60d5853300321fec2db850b0c82106441e441d8afa15e40438019125910162778547010e182a0c1c58b07d1052e0a592bf12121a0c0c1817f0f6a05ca15cc18704af010c15b424b9d0e048c83c4191830e010c0c7c9630322066c0c79036832338b44b181911bb101de15c8963080a061c03b824b083a064412b8d8508020124a2f862e883b092c15c807712c610140c38d970092517c317953f080236b2125c24b0573258c20281870572066c0c7928f20510ae64b18405030e0ae40c8928f1ba50ae62028187251e386203bc963049611a403b82571b2e55ec6d6425792c606446c2957b1b3d01de125896300ca10140c3807704ae365c966804908d6517c31788450c9614946f342578496258c0328405030e136c0c888251b0a1c8c96687ab108a11aca668dca80ef092c4b18065080a061c12b81911b0a4b3402488450a5a11aca2f8dcb096e0da41bf862f0a9a3eec6ea80770c960ae404995971bad095e1258963080a061c6cb804928be095c317424b92c6019420281871bf2066c0c792cd0092408481f920128be211425b84b90c5e4004325824b0a9a4074abd8f09083a147492d94c72992090a327d48f24364b3a326c3fb1ee10d0e97c80450b010cd62bf861a814f029c19a8062852301a44348206818b2c8c1488b8d1562263400c8043145a19345c48f0b2cc60d0c5c580970a7e189443d95f3018919361d2920b064d0a465c6864d0b520e94720898d16a202e455885a31712160c2c58a2d120e1a1c23c8b832a36) (ReplayFast.packedGroup 6 0x126424a8141086232ac24c8495164e028c4ff428f81ee3292055c1f31af60bac1b8801b0156116a07bc4970932125465583d7195902ae05581450ad60e6468f40ab86e2126c35287410f06560c349959b1ade03dc690828f081e34440558d4881ef096407b8d1083e7006c6bd83ed07f607ccadd8cef1cc6354a0f9c2eb003635ec1f681f30587354414781450f5107ce0f9838305860fb426f849b092e12546568d011ac647d4323849283e707cc6a3458380ca34ba293c0091a69148e24c8495195512ee24d8499138511e61b883831a990fee6bd801b07f60fb44568e631aa1022e045849b092e0dbca6f84788037000c00d8d7885d7000c6bc401b80360c74194832b05d50d8e1c2958285d7356c1b18d768037354400d83231ab60c0401b82eb0e3e1a3400d832f031a338a00dcd770602354401b801b0975145e18e83231aa9106620c8d2e86c7338c1b18d3689d707c491a44bb9ab60794175401b89d60c046bd84e50976006c0018d7b0936125cadd8d791ac6111c1c183931931006e6bd84e5097600dc001849b092e006c3928d791ac61e0c1c19583072635d42238c9889d70c046bd8037090635b20cac30105c606346b8832f19c1000e0018cfd032a0764258c49b092a106c1e18c9b014a27ca22dc0091a5d065622d8d510006065467e836b0953002469b4195832a358a242c2e91a5d11e624b849506de121222dcefd08b6343a234c0091a0d116e1cc873d1af510de12c8d18832b076469b8557032a014c174c76900ca126424a858100320b5431b88f317e90b5624b849517f106566bd80031a6e0b540ec81950aae050400b92a1001a243c008933b05d213d4a898437093212544ff80c319c50ba600b8efd073233ac12c8cec832b000c67e80171ac60b546bd8d3725421a7c004836f1dfa0e6499d83ed032a35b42038d74832b022c0e7849b092e566c3b287610dc21cfc17484a90e7a34140ca882c887f0daca84873b2a2910de7bf942285ab34dc00182d519fa354400483bd870235d216ac1d9077a34dc2be85790b36167c16a80090afe028c6bd8499092a2ccc59385cd213a2cc216ac0190936126424a82d513fe27cc179c8f305e6112c3bf851b07450b5624b84951401079691982e2800735ec00180b303fa345412a8d2c80470c141714003816610fc001806508360f14aa080090b3e166c04b8671093212540fe857d0af215fc01194c703ca31a4667879b164d079600c88f31efe0bcc3bf851b126e53249a38437176e0e8a011c097092e04e424a8c8f14022a741a58b2b00da0b52001c0031af6116c0fe81e504aa008a22dc76905a110fe0fd80b28837126c24a83c3002e2fa220cc0651e19100e1b484032a31102e34994f2880747cc28b43bf89ae064429442eb89c253aa0c6c49b0932015c18382e482b30da4a8c40598a0a126c24c818d00b2056436f82ea868310fc3ab9168857f18d48b242158c0e0852122c927125904164de824514ae04141a082bf16aa010c035819115be03d40728dad032e0efc6ce434195be0d0461782a701ea4aac52b4341848a04140328afb17690afe13c8244820b26f46158341137a295c1228105182201b413c86a8827701b43c5878d0d6e1abc087813b26ed041660b8adf137a30ac52b8245020a3e04035827916a9041652b89bd00ce30bc23b8245057e1aac9328105176a005c29f8a1087c30ce46338190874f15dc6cd4245848a295a170d1cf066d09161228c2d137a30ac1f0878b0d6e0e9c0358b550fe230841d882e087c330b461589bd068257121d3cc2d18560f841d283a705c22d521f0cc2b137a0f841d8818318410f86616810f02761a244de83a726be0e2c5aa43a7937a0f8456f438b95360fa21a0c3b7182d0b8613995cb180909166158c11137a30b434494490f161adc60889bd048a2d5452b941b04e63012122cc11185a30ac4de887305ba0914602852300de1a2452b920f2b2a30a210bc1210011050e3178b0e825b0a6473d40c7828628c44cb812d174a031c096827a818f031c5c4414381662aec4cb8b49014201945188043112236240368b7d07b247849e18662818f2aec4488143040a081c94780c7042e2db429582990815085e95d9199047209b427d86412475050e55d80e51122532491e8f3905322db49c292bb151e46649e792b316b213ac22c85c50366024405c923b0b06162c2c489fd17220c9c5548025172e0f1c1d384030ece1db437a87490d7a085c63681430219031e5189301270a2aec0638b6c85ab039498f8e3e850f25d458b8b0d171e2c52140c0172a8109961fe864c843b13d400f41f78b5616b474e90f506d643920f4c7510a4d075e33e88f480ff156400b8580801300240b581e903ae04543b4807f00ca169c13c83a503ed002608a8769044200220f4c065022a26940eb8bc300fe147c2a1854117a22f8c2fd89b517c1075e139807e836b18bcb304115801201fc9c2827304f204545418a6114d20a1c4f18a170532045caf183190afe08d400c81d702d6067413282010e1606cc38a8280822b00249c2807f04f209cc0da81e90c8e01fc00480190b1a045429641e980fe09cc0f48c491896598c57541e983d2318465a8b1705aa20320f4c0092b960e9415041d784421ac461f41b5988e27ac58a8cb1036a317a0b9c0530b01049e05e83c480ff))))) (q (q (q (ReplayFast.packedGroup 6 0x240928cfd0146035a092c1251a71035e00480591a0d022e79a8be080b303d404580590006105c2088450811701640018497092a035c20b808b1959035e0948497092a126c06b8cba8253125c24a8cc5006a323c1628cac811700d467e836b0702359202cc08b0252016424d84951936022c094805903b20e4c09c8523092a5654623413983b20e4c045812900b2148c0708fc1092a32c400185c50ce24d8c54141298116000c27985570252104400c8eb1006a33f424c8495077a32aa094c0030aae13cc09485b5257a518c22680190c8223ca094c00303b2022c09c83c3006a0764001808b02720e54094855709e6051432c801911e504a624c8495025232320a2c1d9124e000a09ccf75124d022e09c8003082e076401a8499092a022c09483c31919022e0ec813907260e5404580030ca6105c070803519fa1714338849505ea11746bc83831506311c9b18cb08273076401a8cfd093612541e28c9b070612c46bc408b8006194c045921b2b69022e0018653082e076401a839329d2022c094c499092a32ac1628cc28117076404580d787860762045c0030ca6126c24c808b2436320a045c0030ca6126424a839329d2323202cc03519fa0e0c1c08d7c806b01646a8803519fa076400184f906020b4c20983ed28fa086c6878ce31aea35dc045830d1ac605046ad40d3892e12546568b2b0146280202cc003006a0c046a88059010e13e4169839910f21df4209800d01ae158c424820305aa0d3c06940d78006354427c8059006a0c0404382d3073221e4a3e84130efa00341ad945101ae0d642c5885f0a22457496840d7892a212410189af149201b467140598006354427c80350602086c67e8e5907320b4c1f6805901ae022c1b7846881af342c6a082531a3101666908d1104a6352202bc4ed2426564c2a340359aa2076401a800309f233f4a898057063a0ca402c83ed081a035c66c8cdf19c2552405540d79a1e356c039c1f30e62102c6b640599a1e01641298d4680b34b2468f40578006396402b8d0f024a35d202bc495160d00d6001805919fa015c00184970932125403980d70252105c09c8393006a345c0a4804d09f6323c64682f726123d7a09cc49b092a321201ac145039e000c20b805700e60e4c6a680351aae197c2494035806a19dc24d81390ce2138c23c951923ea31d43a286a709865202094ccfd01ae000c02b80731aa6125469f8129160d0516001805700e612542c18bd481af33f402b8cfd01ae000c039832519ba145c0a2819f1a2e000c0b481cf1a9a00ac24d841b0832355a0cfc4eb03c9051667e80d7000601cc1928cdd0a2e521469381451a2e076c91a4145800605a40e7841b0409035e00180730db247f439581451a9a067c68b8169039e521469380d7034e000c4178d3b28e634fa06bc00300e605a40e780d6833f000c03986d90e5605146a691fd290a349c0ed819f255a069e20d8d56833f000c13e952703e1035e1c9849b092a354c20d8d57070a326a039c31d0435015e00180570e86352a02bc00300ae01663a1820c80af035c02c80730e6a1b8402b859f1aad01ce25d81f31a46069c66e405781ae015c66e832f2b01015e06b80030056015c0f987350d4234bc0618db500e6345c0c3931680b3035c6aa850505c61a343ce819f1aae016416d8cdc833f035c6aa82e30e6a1b84350800309e6091c6a68557033e337402b84850006073c91a8d17262e061ca528d2e848f000c397873f2a123d341b78d271aa65494a978d1703e334fc1238d3a833f000c2798d550aae055c00c8d2f2a6e0ba468b857f262e067c946880f164107962588d5680b33554171868d0f3a141426b81e51a2e00d40f8805912b2348a0f2cd550006067c1df41458006126ca848f4d0d4a0dbc6938d571aa613cc32f807e81af1d0c00140ab85c607cc67340378b5e035c1ea401b860a0794aab4003803633f401b8d7b028a000c1f680aa8007051401b8d7b000602ae96487a8800705140ec8037000635ec12c840705d6343c6bc8d750156358c1a68ce3068a1cf21a6c1d9006e05046ad8505000635e424d94ef061a1a343ce93951a6d096601b81d923e20d346bb8145006e07646bd84970932343c6b685ab1072356c18e825914a2347a1a6c1d9006e154467142eb83b200dc8f88d7683e7126c24c94da828b54fc1a68d7a81570db43ad40379aa202ac6bd95bb006e02ac6ba4037800635ec01b803b028900de01b800305d6347ca9f8d1303e6341a175c0031af600f40a2cd7909ca05120f9c37f001105161bf83f12b0502ae6a8803703b235ec0a28ce3006202ac68781f305d6120c3b88d6d0e3e111c346926b031a0e4c6ad42eb86020c1c1478d5a8157338c01880031af235ec50c8d6d07ea02ac0ee8d62859f00c401d8cd8851f0e4c1e241f3800635ec6bc8d0f1ac600ec20080aa828b00dc6bd814507ea10046b68a191a1d05160018d79006e55ec687803b015655d46b140ab82b21cecafd403799fa006e0ec8d7b05d6006c01b83832ace149c6bd82eb03e6006c01b84df07060b3c392878306c6125c24a80ab1aea111c65640ab89be10fc6b1401b9af6354400d80ab028a35d40f982eb092a0e1414742c3881e398a0a2c407058502ae6a880ab03e60bac00d8d7b07f63584acd87610f020d8c6b28145073210dc68543fb9aa2) (ReplayFast.packedGroup 6 0x579434b86dd07da29643d581470329044e0d5808703dd02c60d7803d0a86021c0c390cb1f4607bc6f9805d005e3c0c10d8415219a132c86340738d061dfc548403d80e606ac29d85410a86021c2998187003202c490881d506ea151484890cb1f460f1401e8393291207744e68bb322ba000c9688549090e122c7cf864707da20d2058c073035614ec2a1808721963a3c7d18a65070a49342eb90c71e3a104c74d4073810e044c0d582070162044c2a1808700e60f142f1407383b202c408981a5035e01cc22c85410a86021c28f920303ce1df42eb84070826067c0e293592332123a058c1d9022606940d7807308b215042a1851f0f2646ac058877d0bae101c209819e83b3150c0d2811300ca06ac2a0808703b2178c1d28273040e37120ecc065040e08dc3c9823b23562eba0cfc065033e07647368a3700da1a7a0ecc9b10e8e17e490d89aa833f019438680651cda2ef44da8bba8163044c0d281af0356150c04381870c3e067c3c9828f0161044e0598087035601a4057802904025324a4385430a76484408981a500e6150454d80650a66061c13985a50442079443e83a5078a30e41d1946d085a109c2b28025091e0fb40f8842107da07648b482a90db21d748d7946b221507c63058fce822755ec0d58087040e044a0f2c01908d61a0c0edc77f091d044e2a1853b249a06940d785410356021c0c3838b02261e4c8d5828f00ca02c44d18e6d175d02c6a618db101620a12089c0870a8614ec92681e6816331ac1c186d920be173c81340738a8602c43be800f0a764934ac894670356150404381f115360194139887d022626c44cf8073135d044e08981db03ca030c724824d1d3d07c60438543016256440d5820683cb3fb41c28e5c83b71f246c940b18162076c2a0853b0a0655ec36140b1810e0abc0d281ab0a76021c29980370126340c0f28047016208046d2885f0e664b4411c844483cb06ac35141db810e0aba06ac43901a907562a080870b3a162c0ea41d98032191c5548549091507561c585a511ae1e5a0d3ca3d17ae2f04b048bd4833f079c0048e8f1f46432c44190ac832b15042f5418dac820e3a0b4d1650e063fa20acd2bf24c5053e00c86408293180c2e5414587b2199a000c001280904e600086cc81830004060412980021a52092c12513763e6a092c03d00723c62086c9b9001103de7f0802d04a610f206ecc3f04ce107c30d40d7a67203ec35640d39d6618241328f6a80fb3bc403e40ab8a0a402a03ec0a300c501ce3448953020217ec039878b0942116403e89b300c60394086881b0d66171438488652bde582a03ec4a108b2098422f89ad1256096c4d040738d121fba02cc5a7010e3caa01fc03f19262c1c23f8c86807f23dc6578c8a806f0d0415f40358036177c00c85e48047188c54c862709e600642ec86411b35006e00d8279259a09d4a64957b23be30da00dc41d016500160438cbe800713b4455400180360014000850f000613b401a81d9064600dc6bc80230a8e12a40d583691ac601f4a428201102100de043800480470014001800103b20c8c2a0859d0032015c69b915d0ea6157c03284031ac5001600d803f004600d46bb8d1f000a35b40398036800b00d4001800501ee343a002c313000601641f683fd1aea0494002946f1af101663dc871f049a47bc69e924701ba09848178d24807f008c00d8ce30002076401a803f1d86068c6928d371a3e01649138466800300046ad4059806a07640008d5b045a358c7a681590251006e0018d5109f2006a011c0031982338c01a800310de01243b180591aee349469b80231a5101ce1fb94f50f71016600184fb0037000401a8d5b03b2006c6a8402389b60c4c78b401b863a4842002c6cf0e760562000c0051ada000c2da80d3003601cc16e80e901ae008c09c805908b2535c09280011af1016600d80d7059e034c03982dd01d202ac346871f028a136c16680591a1d05160698d768273006c06b82cf01a601cc16e80e901561a3438f83ed059a136c6bb4023800603dc01a401b803600d401f8005000635b4a348d0e8037035c0698005006a35b46bb83050046006c39783ed07fa1cfc09280011e9a04a66bc81d51a5103de023946881a7034c0438d7881a707640698035065e5222069c073025235441f681d901a60014270813906fe31e4163871f0d1a03dc0ca413987da034c002800302720b3c166871f0d1a0634670840919c904e60018417082235ba094c0d719c6034c00084e1031a1a3438f879f06fe00146b68125806a35d41bc8d6281af01cc6a840d380e635441838ce28003126c24c84e106d2056429e872b05ca1c7c0004073800613e40028035239e10346b64005806a000c1e3800528fe13e40ec8d750e864844687951306020fcc0398ce2800b354401a800507ee00deabd8d0e800b001438f868d01a5001624b849901ae53cc01b83cf079a001425582cd06020c1c01a8d0f19c634f402392231066053a06bc75f0e5a034e0c684bb004600d40ec8ce31a4a35dc19788b880b30ff46ba4035806a034c67e4035806a016467e8d0f0246351a01ac49512fa33f424a8b15014a3cd467e803507061254435849b1636126459380d703b2000c6bc858b09e6167c2bc82f281af00d467e8495024a035c1de8b14824b33f401a8495077a27aa06bccfd0146)) (q (ReplayFast.packedGroup 6 0x9ec03ec06500c6019402c8a23130600643b480bb169a039406c81c916760a5c2d180c102062d143078d330d061dcc59e89810d6a4994095807d001102ee13a806500b22d2cb318b4880b30164000876904f603640f180bb0b45036606c92ba81771da49cd800104f6042c06b8043262a3ab40328181091e251a04ec4931ed5016603280630166000403280591496254c51d8a49022e1a24115800880b31da404e80bb0786016205dc065138a010c05d8f8d001102ee0008065025226c204ec0650032027405d8129934226bc34480e50532577c23b80088177010c000806b01ae09ec05d8129273e1da4362851104d6000c1f141298ed2242a05dc04300021da415b80870a62101411f80091b260e0c717409d80021da403289b1179e2ffc5f5806b0176045c15581290202040c5e48bf70c1e027414c8e3f18061ad4699926506922fea094c1292a59051e2d193070ab20bc4496413b80a6074a08dc47b142103ee0c380fb0322236412b40fb830e000431380fb030e02fc8ec8833176502fe0c38043141d000613a811b017e00042c585a30322061c09d81f92616059a09dc0bf0571046e00080bf0b16168c0c88187023612fc95f851b296209d431b813a823702fc000858b0b4606440c3827503c622f40bf40bf8a7e00640008187008602fcaf985370a5e167c01a82750c4a381493e887b0efe4e24247834b02360e4c8f38217251e062a08dc18707463ebc39992b5040a03ec0c540bf873600060008147013709d40c3853f098a4c040bf81908003051c0c384c500020644980827502fd000629b8019028e13140c382750c4a00046d391d90b4a49f404d887b001600d42b09201040e00f2000c6270c4a09d429b8019028e13140c3804300ca05bc3b480b3138a03ec93e887b0efe4e249048da304460384000899f133a26840b682351b9d00060328229017e2eb451b8bab17720aac080811b000105be0a3816f078a48fa0b7c6250032051c0c3816f251e1c4c783800d02e2167493e887b271e08120b8c1870b4a161c0f08ae3001105be0a3818700860c6c01a820681d703ac0778a14828f051c0c382d10b1a16640c882750de1051e1e281870b3e166c00c8017003e078c27a83a6827720044b3411f86062cb470d4113802e14fc980410f807201142d18a390791035600b80c7807216a2049c093001225d450b80d5156201ac3544093942e024c0638b1112ea0354558806b14c60b743098009289e0a1a06ac093142e25d40638b1102062c5408780d51605031e4ba80c71606024c0048b150d120ee4a24813b142d043e049868926ea25d2063c093162a25d40638a1701ab1fc458683b104e6195a063c9750126184c0048ab1142e01ac14382ed289d024e58a8975162e09d413c8a1715d62ac4035809312ea00242c6858b15b62c3415e83b126ba4942049cb1704ea2bac50b810112ea09e4558806b162a002408786b30d721adc38486af0f16024c58183b928924ddc928866d01722c340b8828915b5024e4ba8b1704f22ac450b806b04ea2bac0808b15021e1adc3c586b90d5e0024049873924a2033c58c8b0d01720b641e183a115b60bbc45e4093962e14fc1d285a6811f00e40d84085a62a13b42528f2680ef079c004403584f2006c03b85a30b0e4f942629301006a0064a438ea32af606140c88a110c520bc4042936d01d22abc5bb8b81054e1fa203bc53f0b3a14dc297803500320f1449b808f074601cc2ff807705cd023e01a859d0a7e0f1478380b3240624dc00d801924fa047c9c78200810b0cdc27c82e080ef0e8c0f5855f25a2181410f8d1a807f00fc8634049863a007c1918049064a01dc9808e5480ef0c7400f8323064a01dc559818e80ef0c7400f8323290e0f0c01a807709820bfc98084b9098e13046338a4704f501de059831d003e0124100948500d202bc1918e41290e0f0c1808035074a0b7404b80772602168c0ac8a1f27ca10cc1e393010b8a02140048037068210242a780c7093e1e2c3c3876b0e9224c4047831916ae2e62047c0ef270102162a2874a80ef007c27f959d0b450126a649487063a007c1e18323064a00d40428049015e39040499307052602c400f830100ee023a058c19d18cd023e13d823d04a241fc8488df3219641d4823808f215901de00f93e500ee16f42d14077a012090c2198b00806b55ec01a801b003201dc19186c080ef006c2628035003257cc7ad853723e2189c702927d03b6109201ad4c90032521c01a80390a5e0c8c2ce84751e0e02c479083ae806b521c00d81950036168c1e19487199a523401a849301aa0c9400d80b32602067c0a383a5012e19fc0d5886300ee06bc2da81131e1600b40b788b6835f124c227827909263c2c45b802d01d608920d5c96f0401067e00d80190122521498085a31422161cadb8a1f072e3c3c24993350f8106561cb85a2828f0c749b64113803258cc2c740d583d609fa058c67d0c0615ba01eca6f039500e601c803d001206ac0584039807a00242a181130732044c78e8087219600f429d8543030e3e8c01c92111d1e47841088c6b095e152c2a686d9215a411c3ae8147219a132c86385c305a6369486083ed01a9051e01e80872196061c2a185330a76044c9088fa31d1e0064108854919fe134a089cf1d010e432c0d590911f46044c274803d030e) (q (ReplayFast.packedGroup 6 0x2a0c03f8093018228b4b31809b150903065438093054e002454194212102123c05a807f12b600e413c87f104e6168c9808a8514fe278c3fc85890b0e1734a078857210e025c27d8206816b02d45428a870126598c54140b584f205c40418009150e29e4049407f809e007a03acdfd07b9013e02781470dc613d40048075063a166c00c8017016a03b4943810700fe15dc13d85d514822424135817b0c6e197419881651f1e2cfa03fc107009e051c03a86e3002e03b494380b50b360c7427a800900fe248c0608361032239fa083c075002e02ca076c075009e005c2cd81470dc613d400491f903620304022885902ee4bfc97c800f0ab5030603a80b5002e551445d94b1153209bc308804f00ea0c742f680b50b36248c00b91f9001210c43fe84c8816b01d4027801700320f0c2cd831d0602051c37184f50012184c00d8113023601fc45d85490aaa2a643f585f30c06188c8fc836104f2002468d81910c8622144438b8d17062d445b0898d170e1a2c2e485d30b0a041c2598507042901d627a9211249a01d472c806080eb13d4926839900122eca030c00900af02d4049404f809e13d402b947d242255f202bc0170166005c00490b700c206b427e84f500ae0ce448d932f087601fc98980451151015e02b804e80c313f49da4057864255f2027c00909ea006402b80391512030402780d50af22cb44ea82d305ae023c00589bf0a360bf4b2884d2809f13d403089a50182015c0c384f50542011402792ff13ca473c04980ef00e903062f3839880af26349478057002e2cb40be405780ae13d4030c5810aa60b4202bc98d001215fc4d292870126054c1518f98809f13d4a098559001a0d0c4c64047821a42da020c59d00ad00fe6f686971b6d00460268047040e073c030804f0afe03040088041010e3ed4249803e818300440268041009e0fb40438fb5056e3e7a030c047009a17da009c55d0ac249f2008c04d008e00442fb80128023004c0268047040e04a4009827504e601841d2804d0082013c0238011001a03842b3857f0b3e166c07681af1ae600240cf86f30d920adc0608ee307123ddc0db881504aa18542e684592bbe2afa0cfc567033d06be1d280e9033f0adc79840618252004c020804f035e15fc0cf827300c22d7a0cfc1af009a01040bec087056d04a6009812902fa2a6c0cf80110a5a0104026804f008e00a4006825107d206542be80170af222fc07a83a5001206e40da81bd12fe0be438882c0837b013c02080e8836b002414f81b11caa146c99b8d7304623dfc1ef818707460d9c72a82090959067e01c812882fb09e4094c1af010e013c00981af04f6184c07a80090af215f4032804d008e00a4008800d00160314496817d082e0bc42ed8501033e04f46b98d7f02520d9a0d7c04d0026011c10341ab95762adc1968abe802701643b48065009a0104027827904e6023c01c85a702d609441d2801f034e004c48641a58a62361a039c39500e5067e300852f11f100ce3eb8e5700663bd20bac58d0b12162c66489fc824f06d4049405b80b6325a05ec0390225004e02c803900321da400980bd024e19540ba85930355049e0328127180601945ff89b1034a292a05ec05900721ab2009c05900721da42d1805900721da42d3812700ca2fdc0328127136201643b48273044202f40ba819f2a8a087400940bd94962f240808bff1b8a4dd4337862d017a2faa0d5c19f078a0a82093c05900721da403282730b4e09440d581af037a049c52641bdacc6018a0d7c059007206bc12841ab80b200e4128827300ca26bc0d58dc5035f067caa2801f296221c20d5c065178e17ec524941b103a1aec11982350f8a2f34ae392bb149906961418062833f01643b481a5033e1dd20d2c7690442007c27a801900b205d428581a50ed21994a8b84d12732331a0d2c0590ed245740d284f3044205d400941a58ed20164110819f834a168a0cbcca30fa103b68ae86331d8203b20cac0390a5a248c2d1418f80b242da057c4ed015d0616340842d074506060438e7080bf017c41d417f80920cda0b8d1c908da1644516416f897e12dc0574149ab2602ba0a3c149028e18cc01c83290b3e13bc1cc924d23e2081c0b6c0591765052613c832909de0524313924d00b20b220a4c59f06520e648f88206828f0ca427782d70022002c0a3850f072e51b40a480ae828f0ca427782d70022051c70280af143a0ca427782d7001a02bc25f835b0621051e19495f2825705640c8411787660c52057c0390a8d012e02580b3015e0a0403440c58226163493e93070ac2044c29785370032163493e877f010e48fc29f83470189044e2c69301022e16342d393010032044c28c814682274c0400c84b5097e180414a892d0256230c089858d0b4e006408d8275078a09e424792030896259a095c019097e12d449693010b1a169c1d2811b0256044c13a83c5270a0ac413c9203261651e41d4851b02da03a43a18c3682db0e7c10789cf05f22e52095d3010032163408d94b08253065c26e81e8822f1b9406bc0190236169c28c82448183020c5058a2b1e86254205dc48f1c8239da03ec1bd1a05015e01c805680b3019402c8a2300fa2ce4080898300321da45a480bb01822d344028b3d1b0214fc5a185a32962551406b8bdd0721030602c80190ed2072470285a28177) (ReplayFast.packedGroup 6 0x4c0e6875300a2075c2ce858b23a63b5c13a8add086a032c2e083e70b72321c4f08c8b127a32047414029800e00a42788039070e053c1f2402983be14340b78713001a00e478381a109e200cc2cf8205029207341458128800f16340628029000e13c48a98220800f00a404a859f000e03142c68033007208040dd822122a651641d78033012a167c01bc20700d24d1a014c0950b3e001c2c68003006600641e18329037200a41038201037e15d40d293332af616fc1568037195100a604a83c3000e0ca40dc859f0b1a000c019801900721bb47838205037e15d40d29333055a079c654400780061634062893e800700cc00c857f00ae14c446d8007040200a42c681bf000500a601480330afe001c103803905bd00a6019857f00ae236c298802900320f2c2c68002805300cc2bf8007040e532410080690032015c0a288db0a7200a49e48f0f0c624aea014c01900ae1dcc2ce86830be6001c019857f0a62236c00181c307860e9410382910a3e05140258041001211642e28afb00720b2c24486c50132110c34486170f8a1e3c24e4007803200cc2bf8057028a1dcc46d85390a620c0432381cf0072147c02a86ed0e264a3c783800f005201041028631025a16741e182cb000600242ba83ed0a92226c5a9856d0492001a02bc03315f600e41c3805d00ae0f1202ec57f003202142fa4057806615fc02b820700d2012c9a3820115f605bc02e84ed0e0e1b9c2e3949d23ba480c02f83ae80bb05bc0a491530c72480ca4e405780662bec01c83870afe1c4c2788f07001a053c0a49153040a18e4110938e80a30064312887a806702cc01c8059010e015c0a38a65007201648f1808703de015c2ce83a50066018c028801917a22ec44d28b3f00de02e406786af0f1a2f8406f938717c638145f24057810e371c01991e3007201743e580570c4e05b202ec087016600cc8f181ef007201640c08bd10086211a02bc03309de0522019d1e3010e07bc01c853f00661654194803900b242dc66881ac806702cc8f1808703de00e402c851f0066236c02e4051a60e015c05991e3010e07bc6e480c50b1a00e402c851f044214440af80331d5a05ac1d2805923ce4dac4e68051034e017603d84930225015e8f1808703de00e402c90b7035a00e4a0c930b24064814938860c808300cc08180410cce189c00c8145015e18e401c84ed22a605bcaf58f07044209eca4e820114aa03f2020c03300723c1c40f84ed299218c43e940338206045c276862700ae196c0a483012b26010410391e100c6191c00c8039103e00cc02e915d1a8a1694341800307da1224204832f0a92034423885350dd215b474a81231e45017602b881f008213b431380e71d15015e020820723c21fd402e824080831bb405b91e3039e0154323801909da0814096859d22ba015c33e850d0082134c96883010a9200843ec809304963c6202bc0190f6e03b43fa8056825b1c4c00691e30032189c9e493b7010a15a478741178c4e040c3fd93150c6616d42d88117198200e41c3833324161684094c27104f5045e08186270c6639c48f0805d022d04665278c808207021c86440759c7a2da403a4101803616ca077c309020203bc22c8c7308fa2e5c31b84530c6e492451883d7173a040c04c81190eee1af4b0a4119878e0f5ca228b9c82032aec077c45908ee2ae44b886370cce18dc42685770af615fc4b48059076e42dc2cf859b1b66097a066cb49019a2cfc1db8982819b03440318b4900b211644c18101091218dc59f83ad168603bc9c580cd277204dc05c8b41115e2cdc2cb86891a660264300927d117a168a080c98300c62d2402c8b4d054e2cfc3438219281903464c18063168e2d2422c8b3f075a0edc068866b0ce61a2404c81010ef61e12080c11900b20cf419f8b4104ea2ce44b381290272040451141298172482459b40d196922cfc1db805908b212743c686af01a24ee45a090b707862712093c2390386069208dc01b006a16a208bc7d30ff62eca089c669063e1fd45f240e78032039a088c14d032d043e018819280670c5c019410d850202ca083c4cf085d03fe26083de81fb12d411340ed89da11ba06ec1c1085503660a68a288183005c59640b59d02045c79e4099974a2e2c519809917522af40338998813302d42bf80c101ba11843238abd112e127c04c878924ca039c519827b025a03645b740e7987e177473240c193320e941d8920b172502665198abd1732039c0e789991132225424f93fd01821e2c07e80ff1dc6026404f86b70d2204443d580f5018617ba06ec0b5146615fc4cc8abd0c6e199c2448b8b17320edc77180c0816b2af45a582a313322e2c1db8b4b157a11dc050805901ba03343559265016a04ca06ecabd026e4d92060c47304c604d424f40b59466039455e4051a3324efc331403b813620c4049803b05320a8c5348a3f279e18e495d87070afe199c2db8051040e13ec320846f0b1d014604d809300760a6453492b303660a8c51f938514a61c1c95d8a8312b6002404b94c90426477c53f858b01b100ee04d8647001202d40e7857f210a15c43d787270076081c1488f992af6012c6f5802f1e7241e476387b280770024842812707da014483c87b3056600ec742953f1e7101469478051021e186406e40b58126256c0048a3f01663bea04dc0b5150e)))) (q (q (ReplayFast.packedGroup 6 0x7c027801304e6014c2cd8279124602cc00c84f729fe52c4aa285810212155c54c86111972034c1c487f300b50156009808f003e013c139859b02760f12029c59b002613d48fc86e3011e074c1e2404f803e004c13c83e90716162c0a8401f8026014c13c801f07d20e2c1da8054803f004c00f831d00a65514a58827904e622ec54c86110bda15542d984f5283a013c1ce91f9021a10ec0318e77023a05e2029c013003e47e427a804525f201e40478577001e002c13980530b36230443e8ed080a70fa41509562807f16ec6cc402f8afe17aa014c01304f200a42bf808704e602cc02280f5005e0e941e2803f00ca00246e296411e9e0e4c40c403f816629640538e8e805f0fa41c590b7149e162c52c8c80805304bc009401b973618847b8401380de004c02c90b70036004c02c9339010e010c014801f063a01fc01f80ef219e3e946fa90a3005e13744628199014a3a4414d81012af62eca01fc043267201640c8805300ad00a60098029007e015e07d827a807f004c99c8043010e00a401f805900a709bc1358a9902e621644448698807f021c0c880298026010c00d8059218e37cc0778170803701bc009805900aa021c22c803f01c2545c00f8083003600a402b81911f6a014c5158b8116fa2324a8d8cdb16f1015e009806f00b2006c0148055007e545c00f83c500a604ec13788c880ab166c85b403f802600fca588059267200642498bb317ba16ca01fc06f0026016485b80298cba15ec2bb80190b3601b412f401b80de063c009c0170036004c0148a9f018a09ea014c0170afa006c16b800b00e2003c0098d1d249a4a3caf9857f04ea24ea009c0170afa006c16b800f249a4a3caa080712be615e42bf808700320644009892304f6242402383ae8027006c94780128037005c041857f0afa021c037801b03fa07e493c9201001e00fc0c88085005218f478589cf116e03bc02a84e700ae2afc4a68ebe8053006c0438071007e0644042857d2402003c93c8017010657cc2bc857f00de00642b3890904ea252c4918f31243a10941a58621005100fe00d80710afa4804006800b002e0f140fc930b24f207f404195f30af215fc0b380b1029609d41d1892309aa11341fc84230e2e1eec03a8b0500be38aa00dc017010e006c04182b68037073c00b857f00e200fc04280832be6021c03785670026248c13d801b049e3cc200dc26b0311004e00c801b002607fa01fc08314ea03bc1f6800902e200fa042c459002e020c03883c52be615e42bf857d010e01bc00c8567091e0bcc5af80551f0a127c3c586b7010a493c0798440810b22dc07c884f173d01c6043805c80df032403783a5276a0c9a037c07100de0e9402183e080e30e94989406f810e118c1d293b480db15ec2bb857280b7016c0368ca5007609e41398ca72b963112036c06f008601b2037cb85007601ac4f2405b874a060c02d406d8012050c07a8da080cf278402fc05f00e201bc4af405f932201b4517405d810a16a42be80170b4e163402e805f00cd02162d48017010a14542d34085832216a42be857f002e12f400c8085276a04f47d482fb0576528401140858b52005c2be8579097a006413d85a70b7a144c2c58e51148a3ac2033c5a9010a07ec8d58066810b010c2d480172afa262c00b811e80cf16a45448b2100ba15fc00b801b2a820c0c04c827b1702173418584290b4d017e2c584bd18ce05640ba800b290e20cc16b830316e60eacad78af880bb010c2d4857d002e12f40c88c670b4e05640ba948700160b5c181920109460e7c6df837706be21d41b2819b1b1d011e7279578807b05fc19d40238c4229d404e40138046011c00981d1007a13cca0e40138046021c0628012808f008c0628047010e004e00987530a6e189c312853f000a02d401a859d028e01449cc8f0b0a5603fc09040478086008c13a803d0ace15f400b8559083a02d43da85c500ba13042c4813d0d060f1431584cd16be015402b8047120e3c5451a80e5157d017620e8559002e1d341e080d902ae0c3c1bd403d8236010c26285a303ea56dc06c862101ea29d42498e4a8047008c2bf8afb1421008e13a8023010e189c009852f233200f2011c29d03a2177c3118ca30046053c980923b038d015e4c38aab16c62d840338a2680ab2e2455d8e6f132e28c407786c6808f011c3438055013625445128a0a80ab56fc0d54047946a2e3407793a68053124c99d8f471ee60c4c6d54005808200a40198627000a482c2d2820708c6161cac8925d008d010602a80870081015601c827b00ae00e413d8029010e05bc0198069040209b4001800700aa07342ce810b0c89015e0148033010e081c01c8007005200cca438943267a12d42be8939040201544ed82fd0e660c4202ac029006601a410393472416000c014804100720e1c98a84632abd01060208029006608040348207000e006401c827b0b4a3c3c09389d6808314c40148033040201a41038007000600e431983c323e20cbc03d85750b7e01d4a43926303164d1c07b8b5a8053001c001803300721bb4389928f09e23c1c0068029010e14fc10280410c660f0c03d85750926085c1ff40418066021c29f80391b8e081413d85a50b0e3c3c0a7823915b900a6389800d001600e4783800709e24a3c3769321000600cc00c80290c4e18942978087040a) (ReplayFast.packedGroup 6 0xdf202ec06500ba0cac038405d80ca00dc0c3800b00e20c041928053214214148488a6514b9014e13c8054808b404c84880b7154100de01c8187001601c400f803700ca14940298277017a00d400b808500ba01bc0d4809d21920f6c0228ae90aea09741dd808f011645cc836903f1ef246d4105808c811f3aec7268cbd1db602361fb810481170e0c8148e1907a64182037c071006e014c02e8277010a019401a81cf003e0c0401c800b0406023c2ba8045001201ba02ec277010a017405e8039122d021602e8017017a01e4032803906564b24adb808f09f20232029c03900a6026a01bc037012e0212037c1870352284a01fc96d1a1900de01c806f00e20c0401c800b006e0024049803f030e50cc86a8e93035206748fc80a11bee405c34e9094807f00dc049803f001201c41808039030e002c4d290d51d2642c42a5809f0422115c7d391f9212900fe038801f00720cf42ba80a517b22f8401f939d00262ec201fc7490f0e4e1c0018be4806f00dc01c800b007d00de01c801300e2007c2ba80a500c60cf405380a3011626744d380030e9e00da053c0391d261da403b40a58072002c490409d8012026e01c90c881330cdc0384085807202cc76f408387de1fd402d407f80160d4a03bc00b0b45017e0058e4080bb002c262401980322daa028cf950861005e005853f010e168a009c00b2601000602c805100fe002c03b80430006005c000801b0026271c103805d00bd004e001807b0025014603b800b0b46161c02c800104f64f94720827100a2056203fc00b00ee168c2c38059000209ec7208191010609ac02840778002010200bc01700b1014600a948715b9007e1e18182801f4a3c0254001818a016400f8001010a00d400580510b3a080c29b84c524fa01fc008800f0046123c3e74051810a007c2ce853f00a249f49c7800d0a5614dc005803505ae01da042c00b0b4656dc00584c50b46161c042800100450256059800b052100b67f0802d2bca1cdc36e914922f214848c3405d80920172039c00b066e1d5405d4019803201ca043c0191149021600c82f080ff00643bf40798016515a012c30108ad008e00180f50045000e00180570032002c008930100f239042d18207040a199c2c585890b0e039c27d811109a64f642da835d004901e603c800b0006004498080570b46478427d91ed001a25ec4ee40798016000c00886ad0032168c2c4858715520632034c01900162842001c00b0006186a02bc00301660cd4059805700fe035400585a318aa162429287b729923904980807900322aa4246806902ba04fc2c7406980160a440348201011e0734aa88bbe80ff01fc03c80b328fe0cd203fc04300fd020e0058e41025501fe01e805680f3002c33495eb0022168a038c03900ad01be1d2806680db0f1400fc067003e0102033c00b0b51019600580c680c3055457385290f461e9439386e1059a54cc7cd405f866e006e00d805780163d6a00dc01b0081015601c805380160942027c35506ae12dc7e140478bd2041c1a540458a3a467a01fc51d237900de13c8273149900be01c803c803f14fc00dd58104ea09e4005801f0c4e006c01b92470cf60ab42108067005e008a01bc01f0c4e331a017c0011be500a600582070065007e3768033001600da00dc03304f2005e005928f0096081a009c0f5003500463138040801f167400c8e048017007c00580112af6005c2be924d0af215fc0e78019002600e413c827319a603d4a9c8809106603c406d800f0b16169c0ca83a50052045401f8045008e00bc36480e90de635cc78882fd266e313c0fb81cd0a02136447288cf1cda030c0718e1c808f007c0058011002e004c07a80f101b609e4007858b003206542be82a4808b00640098279002e003c2c581950afa1c44152403f803e00a408a80130072005c13c800f0b16169c1d28019032a002c008953919a609ccabd80e10afe238c47882f9007e1c44146846503f239e201fcaa311d6083c33c4029802600e400f801704f2003c2c585a7074a002c66982730afa49342bf8fb500524d544bf40298032007c0098279002e003c2c581950072169c005801101e2036c404953919a655ec2be924d0afe0e7c0148e551ae607e47db828d041d00a600b835120fe0374107400f878a118c1c590b68017002c00f8013001e42dc2bf801300720ed42d3400f807208ba005c01304f2002c2cd801f0afe005c062800f124600a41cc83ae801f166c00f801900264e643a680ad0017007c2cd8017002600a406083992542023c00587c7003e005c01495410732166c950800f008e15fc49d4029803e005c1e2857f0b36248c01485790afa00642128421091e319458f868312120612017c2f3091d00a600f8029005e00fc2bf89270b36005c99d85790afa00640098039055a4ccc3a6804501a6124422488f30a260e343ac80e8808b03ac6448f70807f007c014859b0af2004c01c80d6805f00a42cd801f0af2004c01c80d7003e15fc01483a5002609cc18c849300ea12047b54029803e005c99d8013007200a401785a70716162c08c90b6805f09e40094029802609e400f8017267615fc017849301a5007e00f8013009e011499d80b30af615dc00c802901ea197c01f80610b361da41b9404f803e004c027859b04f209cc491805300aa334c3ac894e80a7)) (q (ReplayFast.packedGroup 5 0x74011817513fa202405f8063002a016400283ad0fda288a013c0050051008e002802900ed000e00a800302ea01dc00a800302ea49640d04003802a00ac0278b13251e15d403e80010046003402689fd06b218fc0018077007e07b4180807b18ca009a011c015250a517c9478067032206e4011402ba65e12dc4018358804f0014005806e803b009c002800b1092073c00a816302c212dc006801d06b1009e2ba801d803e006a002c005001f00540214005801e001401a8040800b003c002853f00810016002800f80fe003c01e806c801f005400740178026000200ac01d002a00e401381a92592005a013c071004e002c00a957b003a015c03280370072061c180801f009201d4059804b00e6073c1008a6702d215d40164027812a005200ec0152af600ac02983ed003a01c40d4801500ca00dc01c818700160c04024832b004e049404881a3008a121c030401d803a00ac434801480570054032803500aa005401580570072017c017875508aa04c2017c02b00ca005402b8039009629440248072805701c40178014802f00f40384015802a00e400940158016014c8658017002a014c02e80370056141c28280511cce3a240ce804680a300dc282818700a2011484d819d06e2220c7ce405180ca0c741cc80478072019418e81b111424cdc028887905861322015c04700560c0400b801500a6061c856837111060e647d1404780a63a3a015c037002e0054029805d00ca0e94038831d00563a3c0c384d70a521e843d587a50dc21e743468c6b1f46135c0ce91f9039e0f446f7909b201a53bc37c80808057014c7478187006e005c029870f06e242b200bc01500a6017403280370072061c0058141137e01c400f8575002e0674022802b15da3a3c8659047218e0e1438740458a0e02aa015c053002a01940a082b5002e067402e8039137e01c400f8575006e061c0058e8f1be6428486590470a12430401584d7011214a4134879c802f017401c8071003e011a00ac05d0072026472a803900ba014c022805b00da0c04001800b006e277c0c3819d00d200544048085016e0fb400b807b1d82271ca2387dd084e01e4166909080f31c7c390875d0d1e129c3284069808a016c01c89fd00ed016e00f8070808f01dc7ac8988808b014c005802100e201142e2807b00b603d452c4045808e000c02e80390132014c7da807100d2007c0058021006e061c629807b0812105c327804480d300e403c808700d2124a023c00300ba00e402980710132002c010803704f209cc72a948f011601d403d84fb008d022e8498df5021e4052042c01f0aea0c04029805d00164b24249806f80ea) (q (ReplayFast.packedGroup 3 0x140108007001243248488df3021e404a004c007002a006c19b801318cd001e019800380020014005800303ce001c0018001000a002c0a385e2800f00140058015000e4a3c10340078006000400280150016005c0104003802a00240e780010016000c8488df3215a432c0b880310a960092001c015007600240e78001251e001400580031be642b47478fa32196220c271806b0151000e1f58fa28003000c03f8003003e001400a800b002200740a38019004e478c0ef87130dda001cac9800d02b6202c00083f9089a020a00cc01d000a14bc3128537003200343898028803b0e6c001c015001615d400180050406) (ReplayFast.packedGroup 1 0x1e001c00a8009251e000c00682b7167e005402c8001000a002c07780cd215d003600a8009251e002c0f740098016005400180590002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33164 : (runProg 6 (evenMask 217) (s33164,get4 s33164 0) p33164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h44 h76 h88 h90 h94 h96 h102 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R (R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96) u128 128)
  have u77 := (R u80 (R u79 Z742 79) 80)
  have u75 := (R u80 (R u79 Z743 79) 80)
  have u71 := (R u80 (R u79 Z744 79) 80)
  have u111 := (R u80 (R u79 Z746 79) 80)
  have u16 := (R u80 Z758 80)
  have u78 := (R u96 (R u80 (R u79 Z787 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z792 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z794 79) 80) 96)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s33164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4020 u72 72),Z7304,(R u1 Z3 1)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z4894 u72 72) u112 112),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2156,(R Z5414 u112 112),Z2156,Z2156⟩,⟨(R u127 Z3049 127),Z6814,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z191 u76 76),Z4214,(R (R Z7518 u88 88) u94 94),(R Z191 u76 76)⟩,⟨Z1468,(R (R Z5022 u76 76) u102 102),Z1468,Z1468⟩,⟨Z2368,Z5761,Z2368,Z2368⟩,⟨(R u127 Z3257 127),Z6944,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4500 u112 112),(R (R Z7613 u44 44) u108 108),(R u15 Z518 15)⟩,⟨Z1818,(R Z5136 u78 78),Z1818,Z1818⟩,⟨Z2594,Z6091,Z2594,Z2594⟩,⟨Z3563,Z7050,Z3563,Z3563⟩⟩,⟨⟨Z966,(R (R Z4767 u72 72) u78 78),(R (R Z7788 u44 44) u108 108),Z966⟩,⟨Z1942,Z5276,Z1942,Z1942⟩,⟨(R Z2804 u102 102),Z6713,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3745,(R Z7177 u94 94),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4060 u76 76),(R Z7350 u94 94),(R u65 Z30 65)⟩,⟨(R (R (R Z1180 u71 71) u88 88) u95 95),(R (R Z4920 u76 76) u78 78),(R (R (R Z1180 u71 71) u88 88) u95 95),(R (R (R Z1180 u71 71) u88 88) u95 95)⟩,⟨(R Z2186 u108 108),Z5481,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3099,Z6865,Z3099,Z3099⟩⟩,⟨⟨Z261,Z4254,(R (R (R Z7534 u44 44) u88 88) u108 108),Z261⟩,⟨Z1510,(R (R Z5052 u76 76) u112 112),Z1510,Z1510⟩,⟨(R (R Z2477 u16 16) u44 44),(R Z5796 u102 102),(R (R Z2477 u16 16) u44 44),(R (R Z2477 u16 16) u44 44)⟩,⟨Z3359,Z6970,Z3359,Z3359⟩⟩,⟨⟨Z680,(R Z4620 u102 102),(R Z7705 u94 94),Z680⟩,⟨Z1848,(R (R Z5174 u78 78) u112 112),Z1848,Z1848⟩,⟨Z2656,Z6219,Z2656,Z2656⟩,⟨Z3633,(R Z7092 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z1000,(R Z4787 u72 72),(R (R Z7818 u44 44) u108 108),Z1000⟩,⟨(R (R Z2028 u71 71) u111 111),(R Z5303 u112 112),(R (R Z2028 u71 71) u111 111),(R (R Z2028 u71 71) u111 111)⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z6734 u88 88),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩,⟨Z3795,(R Z7208 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4108 u76 76) u112 112),Z7396,(R u65 Z63 65)⟩,⟨(R Z1285 u90 90),(R Z4944 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2318,(R Z5613 u112 112),Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R Z6890 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z359,(R Z4299 u112 112),(R (R (R Z7552 u44 44) u88 88) u108 108),Z359⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5073 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),Z5837,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,(R (R Z7004 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4696 u112 112),(R Z7729 u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1874,Z5200,Z1874,Z1874⟩,⟨(R u120 Z2691 120),(R Z6503 u94 94),(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3666,Z7130,Z3666,Z3666⟩⟩,⟨⟨Z1057,(R Z4811 u72 72),(R (R Z7848 u44 44) u108 108),Z1057⟩,⟨(R Z2055 u56 56),Z5342,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u113 Z2958 113),(R (R Z6759 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3861,(R Z7239 u94 94),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),(R (R Z4156 u78 78) u102 102),Z7450,(R (R Z139 u71 71) u75 75)⟩,⟨Z1341,(R (R Z4982 u76 76) u102 102),Z1341,Z1341⟩,⟨Z2352,(R Z5678 u102 102),Z2352,Z2352⟩,⟨(R Z3224 u128 128),Z6914,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z459,Z4362,(R Z7584 u94 94),Z459⟩,⟨Z1772,(R (R Z5098 u78 78) u112 112),Z1772,Z1772⟩,⟨(R u49 Z2547 49),Z6007,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,(R (R Z7029 u44 44) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4746 u72 72) u76 76),Z7755,(R Z911 u90 90)⟩,⟨Z1926,(R Z5238 u102 102),Z1926,Z1926⟩,⟨(R u113 Z2744 113),Z6607,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3701,Z7154,Z3701,Z3701⟩⟩,⟨⟨Z1086,(R Z4867 u72 72),Z1086,Z1086⟩,⟨Z2121,(R (R Z5386 u102 102) u112 112),Z2121,Z2121⟩,⟨Z3003,Z6778,Z3003,Z3003⟩,⟨(R (R Z3974 u72 72) u76 76),Z7270,(R (R Z3974 u72 72) u76 76),(R (R Z3974 u72 72) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4034 u72 72) u112 112),(R Z7310 u88 88),(R u1 Z18 1)⟩,⟨Z1129,(R Z4903 u72 72),Z1129,Z1129⟩,⟨Z2168,Z5441,Z2168,Z2168⟩,⟨(R u127 Z3057 127),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4220 u102 102),(R Z7522 u88 88),(R u1 Z200 1)⟩,⟨Z1473,(R Z5029 u76 76),Z1473,Z1473⟩,⟨Z2380,Z5772,Z2380,Z2380⟩,⟨(R u63 Z3270 63),(R Z6950 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4556 u102 102),(R (R Z7624 u44 44) u108 108),(R (R Z586 u16 16) u28 28)⟩,⟨Z1824,(R Z5155 u78 78),Z1824,Z1824⟩,⟨(R u49 Z2610 49),Z6131,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,Z7065,Z3572,Z3572⟩⟩,⟨⟨Z971,(R Z4772 u72 72),(R (R Z7798 u44 44) u108 108),Z971⟩,⟨Z1950,(R (R Z5281 u102 102) u112 112),Z1950,Z1950⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6717 u88 88),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,⟨Z3759,Z7184,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R Z4072 u76 76),Z7359,Z35⟩,⟨Z1188,(R Z4925 u76 76),Z1188,Z1188⟩,⟨(R Z2212 u44 44),Z5488,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3118 u108 108) u128 128),(R (R Z6869 u44 44) u108 108),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z270,Z4266,(R Z7539 u88 88),Z270⟩,⟨Z1520,(R Z5058 u78 78),Z1520,Z1520⟩,⟨(R u49 Z2510 49),(R Z5801 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3392,(R (R (R Z6987 u44 44) u94 94) u108 108),Z3392,Z3392⟩⟩,⟨⟨Z691,Z4644,(R Z7710 u94 94),Z691⟩,⟨Z1856,(R Z5181 u78 78),Z1856,Z1856⟩,⟨(R Z2670 u56 56),(R (R Z6331 u44 44) u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3641,Z7098,Z3641,Z3641⟩⟩,⟨⟨(R u92 Z1010 92),(R Z4792 u72 72),(R (R Z7826 u44 44) u108 108),(R u92 Z1010 92)⟩,⟨Z2032,Z5312,Z2032,Z2032⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R Z6743 u44 44) u108 108),(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨Z3811,(R Z7213 u88 88),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4119 u76 76),(R Z7407 u88 88),(R u65 Z67 65)⟩,⟨(R u26 Z1294 26),(R (R Z4948 u76 76) u112 112),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2327,(R Z5623 u102 102),Z2327,Z2327⟩,⟨Z3194,(R (R Z6896 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z372,Z4310,(R (R (R Z7558 u44 44) u88 88) u108 108),Z372⟩,⟨Z1734,(R (R Z5079 u78 78) u102 102),Z1734,Z1734⟩,⟨(R u113 Z2535 113),(R Z5849 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,Z7012,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4718 u112 112),Z7737,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1894,(R Z5204 u112 112),Z1894,Z1894⟩,⟨Z2700,(R Z6519 u94 94),Z2700,Z2700⟩,⟨Z3680,Z7135,Z3680,Z3680⟩⟩,⟨⟨Z1072,(R Z4831 u72 72),Z1072,Z1072⟩,⟨Z2084,Z5350,Z2084,Z2084⟩,⟨(R u26 Z2972 26),Z6763,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3868,(R Z7245 u94 94),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4173 u78 78) u112 112),(R (R Z7481 u44 44) u108 108),Z152⟩,⟨(R Z1366 u28 28),(R (R Z4993 u76 76) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2356,(R Z5694 u112 112),Z2356,Z2356⟩,⟨(R (R Z3229 u94 94) u128 128),(R Z6921 u94 94),(R (R Z3229 u94 94) u128 128),(R (R Z3229 u94 94) u128 128)⟩⟩,⟨⟨(R u26 Z473 26),Z4424,Z7593,(R u26 Z473 26)⟩,⟨Z1789,(R Z5117 u78 78),Z1789,Z1789⟩,⟨(R u49 Z2551 49),Z6023,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3506,Z7033,Z3506,Z3506⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4751 u72 72) u78 78),(R (R Z7761 u44 44) u108 108),(R Z915 u90 90)⟩,⟨Z1930,Z5251,Z1930,Z1930⟩,⟨Z2773,Z6623,Z2773,Z2773⟩,⟨Z3708,Z7162,Z3708,Z3708⟩⟩,⟨⟨Z1090,(R (R Z4871 u72 72) u102 102),Z1090,Z1090⟩,⟨Z2134,(R Z5393 u112 112),Z2134,Z2134⟩,⟨(R Z3013 u90 90),Z6791,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨(R Z3982 u72 72),(R (R Z7283 u44 44) u108 108),(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4046 u72 72),(R Z7314 u88 88),(R u65 Z22 65)⟩,⟨Z1141,(R (R Z4908 u76 76) u78 78),Z1141,Z1141⟩,⟨Z2172,Z5466,Z2172,Z2172⟩,⟨Z3068,(R Z6838 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z226 65),(R Z4238 u112 112),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u65 Z226 65)⟩,⟨(R (R (R Z1496 u77 77) u94 94) u95 95),(R Z5036 u76 76),(R (R (R Z1496 u77 77) u94 94) u95 95),(R (R (R Z1496 u77 77) u94 94) u95 95)⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z5784 u112 112),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3321,(R Z6955 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4576 u112 112),Z7629,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1831,(R (R Z5159 u78 78) u102 102),Z1831,Z1831⟩,⟨(R u113 Z2624 113),Z6155,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3579,Z7078,Z3579,Z3579⟩⟩,⟨⟨Z977,(R Z4777 u72 72),Z7804,Z977⟩,⟨Z2002,(R Z5288 u112 112),Z2002,Z2002⟩,⟨(R u127 Z2847 127),Z6724,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3763,(R Z7191 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4086 u76 76) u102 102),(R (R Z7378 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4933 u76 76) u112 112),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R (R (R Z2237 u75 75) u108 108) u111 111),(R Z5495 u112 112),(R (R (R Z2237 u75 75) u108 108) u111 111),(R (R (R Z2237 u75 75) u108 108) u111 111)⟩,⟨(R u63 Z3140 63),(R (R Z6877 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4278 u102 102),(R Z7543 u88 88),(R (R Z296 u72 72) u102 102)⟩,⟨Z1659,(R (R Z5064 u78 78) u102 102),Z1659,Z1659⟩,⟨(R u49 Z2522 49),(R (R Z5812 u102 102) u112 112),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3397,(R Z6991 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R Z695 u16 16),(R Z4660 u112 112),(R (R (R Z7718 u44 44) u94 94) u108 108),(R Z695 u16 16)⟩,⟨(R Z1865 u108 108),(R (R Z5188 u78 78) u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2679 120),(R Z6371 u88 88),(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3647,Z7103,Z3647,Z3647⟩⟩,⟨⟨(R Z1019 u88 88),(R Z4797 u72 72),(R (R Z7836 u44 44) u108 108),(R Z1019 u88 88)⟩,⟨Z2039,(R Z5318 u102 102),Z2039,Z2039⟩,⟨(R u113 Z2940 113),Z6747,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3817,Z7218,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4126 u78 78),(R Z7412 u94 94),(R u65 Z71 65)⟩,⟨(R u26 Z1298 26),(R Z4954 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R Z2343 u77 77) u111 111),(R Z5643 u112 112),(R (R Z2343 u77 77) u111 111),(R (R Z2343 u77 77) u111 111)⟩,⟨Z3198,Z6900,Z3198,Z3198⟩⟩,⟨⟨(R Z379 u16 16),(R Z4336 u102 102),(R Z7562 u88 88),(R Z379 u16 16)⟩,⟨Z1753,(R Z5083 u78 78),Z1753,Z1753⟩,⟨(R u113 Z2539 113),(R Z5864 u112 112),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3463,(R (R Z7017 u44 44) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z864,(R (R Z4734 u72 72) u76 76),Z7745,Z864⟩,⟨Z1912,(R Z5213 u102 102),Z1912,Z1912⟩,⟨(R u49 Z2719 49),(R (R Z6551 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3686,Z7144,Z3686,Z3686⟩⟩,⟨⟨Z1077,(R (R Z4845 u72 72) u112 112),Z1077,Z1077⟩,⟨Z2107,(R Z5373 u102 102),Z2107,Z2107⟩,⟨(R u26 Z2981 26),(R Z6768 u94 94),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3878,Z7253,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z161,(R Z4184 u78 78),(R Z7491 u88 88),Z161⟩,⟨(R (R Z1393 u75 75) u95 95),(R Z5001 u76 76),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨Z2360,Z5707,Z2360,Z2360⟩,⟨(R u63 Z3235 63),Z6930,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4452,Z7601,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1798,(R Z5121 u78 78),Z1798,Z1798⟩,⟨(R u113 Z2571 113),(R Z6047 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3525,(R Z7039 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z941,(R (R Z4756 u72 72) u78 78),Z7765,Z941⟩,⟨Z1934,Z5257,Z1934,Z1934⟩,⟨(R Z2777 u56 56),Z6663,(R Z2777 u56 56),(R Z2777 u56 56)⟩,⟨Z3719,(R (R Z7166 u44 44) u108 108),Z3719,Z3719⟩⟩,⟨⟨Z1095,(R Z4876 u72 72),Z1095,Z1095⟩,⟨Z2142,Z5401,Z2142,Z2142⟩,⟨(R Z3017 u90 90),(R Z6799 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨(R Z3990 u72 72),Z7287,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4056 u76 76),(R Z7319 u88 88),(R u65 Z26 65)⟩,⟨Z1168,(R (R Z4913 u76 76) u78 78),Z1168,Z1168⟩,⟨Z2182,(R Z5476 u102 102),Z2182,Z2182⟩,⟨(R (R Z3094 u28 28) u44 44),Z6845,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z249,Z4247,(R Z7530 u88 88),Z249⟩,⟨(R u26 Z1506 26),(R Z5041 u76 76),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5791 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3328,(R Z6960 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z622 15),(R Z4604 u102 102),(R (R (R Z7692 u44 44) u94 94) u108 108),(R u15 Z622 15)⟩,⟨(R Z1843 u44 44),(R (R Z5164 u78 78) u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2635 113),Z6203,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3596,(R Z7085 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z986,(R Z4782 u72 72),(R (R Z7811 u44 44) u108 108),Z986⟩,⟨Z2015,Z5296,Z2015,Z2015⟩,⟨(R u120 Z2886 120),Z6729,(R u120 Z2886 120),(R u120 Z2886 120)⟩,⟨Z3773,(R (R Z7204 u88 88) u94 94),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4096 u76 76),(R (R Z7390 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z1274,(R Z4939 u76 76),Z1274,Z1274⟩,⟨Z2295,Z5508,Z2295,Z2295⟩,⟨(R u127 Z3154 127),Z6882,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4290,(R Z7548 u88 88),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5068 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),(R Z5824 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3436,Z6997,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z734 15),(R Z4678 u112 112),(R (R (R Z7725 u44 44) u94 94) u108 108),(R u15 Z734 15)⟩,⟨(R Z1869 u108 108),Z5195,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2685 120),(R Z6387 u88 88),(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3656,(R (R (R Z7123 u44 44) u94 94) u108 108),Z3656,Z3656⟩⟩,⟨⟨Z1048,(R Z4803 u72 72),(R (R Z7844 u44 44) u108 108),Z1048⟩,⟨Z2048,Z5322,Z2048,Z2048⟩,⟨(R u113 Z2952 113),Z6751,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3854,Z7223,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4140 u78 78),(R Z7441 u94 94),(R u1 Z104 1)⟩,⟨(R u26 Z1308 26),(R (R Z4962 u76 76) u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2348,(R Z5668 u112 112),Z2348,Z2348⟩,⟨Z3208,Z6909,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z440 65),Z4344,(R Z7566 u88 88),(R u65 Z440 65)⟩,⟨Z1762,(R Z5089 u78 78),Z1762,Z1762⟩,⟨(R u49 Z2543 49),Z5959,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,Z7021,Z3488,Z3488⟩⟩,⟨⟨Z887,(R (R Z4739 u72 72) u76 76),Z7750,Z887⟩,⟨(R Z1920 u102 102),(R Z5218 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2733 113),Z6571,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3692,Z7149,Z3692,Z3692⟩⟩,⟨⟨Z1081,(R Z4861 u72 72),Z1081,Z1081⟩,⟨Z2112,(R Z5382 u102 102),Z2112,Z2112⟩,⟨Z2992,(R (R Z6774 u44 44) u108 108),Z2992,Z2992⟩,⟨Z3882,(R (R Z7260 u44 44) u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z183,Z4192,(R (R Z7512 u88 88) u94 94),Z183⟩,⟨(R u96 (R u92 Z1438 92) 96),(R (R Z5017 u76 76) u112 112),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z2364,(R Z5756 u102 102),Z2364,Z2364⟩,⟨(R u63 Z3242 63),Z6936,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4476,Z7608,(R (R Z510 u78 78) u90 90)⟩,⟨Z1812,(R Z5126 u78 78),Z1812,Z1812⟩,⟨(R u113 Z2575 113),Z6071,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3542,Z7045,Z3542,Z3542⟩⟩,⟨⟨Z960,(R (R Z4761 u72 72) u78 78),Z7772,Z960⟩,⟨Z1938,Z5271,Z1938,Z1938⟩,⟨(R u120 Z2783 120),(R (R Z6683 u44 44) u108 108),(R u120 Z2783 120),(R u120 Z2783 120)⟩,⟨Z3733,Z7170,Z3733,Z3733⟩⟩,⟨⟨Z1109,(R (R Z4885 u72 72) u112 112),Z1109,Z1109⟩,⟨Z2146,(R Z5408 u112 112),Z2146,Z2146⟩,⟨(R u63 Z3024 63),(R Z6804 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z4004 u72 72),Z7291,(R Z4004 u72 72),(R Z4004 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4024 u72 72),Z7305,(R u1 Z4 1)⟩,⟨(R Z1125 u88 88),(R Z4897 u72 72),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2159 u44 44),Z5417,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3050 127),Z6816,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4216,(R (R Z7519 u88 88) u94 94),(R (R Z192 u72 72) u76 76)⟩,⟨Z1469,(R (R (R Z5025 u76 76) u102 102) u112 112),Z1469,Z1469⟩,⟨Z2369,Z5762,Z2369,Z2369⟩,⟨(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),Z6945,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩⟩,⟨⟨(R u15 Z519 15),Z4508,Z7614,(R u15 Z519 15)⟩,⟨Z1819,(R (R Z5148 u78 78) u102 102),Z1819,Z1819⟩,⟨(R u49 Z2595 49),Z6095,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3564,Z7052,Z3564,Z3564⟩⟩,⟨⟨Z967,(R Z4768 u72 72),(R (R Z7789 u44 44) u108 108),Z967⟩,⟨Z1943,(R Z5277 u102 102),Z1943,Z1943⟩,⟨Z2806,Z6714,Z2806,Z2806⟩,⟨Z3746,Z7178,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4061 u76 76),(R Z7351 u94 94),(R u65 Z31 65)⟩,⟨(R (R Z1181 u71 71) u95 95),(R Z4921 u76 76),(R (R Z1181 u71 71) u95 95),(R (R Z1181 u71 71) u95 95)⟩,⟨Z2187,(R Z5484 u112 112),Z2187,Z2187⟩,⟨(R u92 Z3101 92),Z6866,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z262,Z4256,(R Z7535 u88 88),Z262⟩,⟨(R u26 Z1517 26),(R (R Z5053 u76 76) u112 112),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R Z2478 u16 16),(R Z5797 u102 102),(R Z2478 u16 16),(R Z2478 u16 16)⟩,⟨Z3372,(R Z6982 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z688,Z4628,(R Z7706 u94 94),Z688⟩,⟨Z1850,(R Z5176 u78 78),Z1850,Z1850⟩,⟨Z2667,Z6255,Z2667,Z2667⟩,⟨Z3635,(R Z7093 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u92 Z1004 92),(R Z4789 u72 72),(R (R Z7823 u44 44) u108 108),(R u92 Z1004 92)⟩,⟨(R (R Z2029 u71 71) u111 111),Z5305,(R (R Z2029 u71 71) u111 111),(R (R Z2029 u71 71) u111 111)⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z6735,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩,⟨Z3799,(R (R (R Z7210 u44 44) u88 88) u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4114 u76 76),(R (R Z7400 u88 88) u94 94),(R u65 Z64 65)⟩,⟨(R Z1286 u90 90),(R Z4945 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2319,Z5616,Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z6891,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z365,(R Z4300 u112 112),(R Z7553 u88 88),Z365⟩,⟨Z1712,(R Z5075 u78 78),Z1712,Z1712⟩,⟨(R u113 Z2532 113),(R Z5839 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,Z7009,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4704,(R Z7730 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1875,Z5201,Z1875,Z1875⟩,⟨(R u120 Z2692 120),(R Z6507 u94 94),(R u120 Z2692 120),(R u120 Z2692 120)⟩,⟨Z3668,Z7131,Z3668,Z3668⟩⟩,⟨⟨Z1058,(R Z4812 u72 72),Z7849,Z1058⟩,⟨(R u120 Z2062 120),(R Z5343 u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z2961,Z6760,Z2961,Z2961⟩,⟨Z3862,(R Z7240 u94 94),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z141,(R Z4160 u78 78),Z7451,Z141⟩,⟨(R Z1362 u28 28),(R Z4984 u76 76),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2353,(R Z5679 u102 102),Z2353,Z2353⟩,⟨(R (R Z3225 u94 94) u128 128),Z6916,(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩,⟨⟨(R u26 Z465 26),Z4364,(R Z7587 u94 94),(R u26 Z465 26)⟩,⟨Z1786,(R Z5100 u78 78),Z1786,Z1786⟩,⟨(R u49 Z2548 49),(R (R Z6011 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3498,(R (R Z7030 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z912 u90 90),(R (R (R Z4747 u72 72) u76 76) u112 112),Z7758,(R Z912 u90 90)⟩,⟨Z1927,Z5246,Z1927,Z1927⟩,⟨(R u113 Z2745 113),(R (R Z6611 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3703,Z7157,Z3703,Z3703⟩⟩,⟨⟨Z1087,(R (R Z4868 u72 72) u102 102),Z1087,Z1087⟩,⟨Z2122,(R Z5388 u102 102),Z2122,Z2122⟩,⟨Z3005,(R Z6782 u94 94),Z3005,Z3005⟩,⟨(R (R Z3976 u72 72) u76 76),(R (R Z7273 u44 44) u108 108),(R (R Z3976 u72 72) u76 76),(R (R Z3976 u72 72) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4036 u72 72) u112 112),(R Z7311 u88 88),(R u65 Z19 65)⟩,⟨Z1130,(R (R Z4904 u76 76) u78 78),Z1130,Z1130⟩,⟨Z2169,Z5442,Z2169,Z2169⟩,⟨(R u127 Z3061 127),(R Z6835 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4224,(R Z7523 u88 88),(R u1 Z201 1)⟩,⟨Z1491,(R (R Z5032 u76 76) u112 112),Z1491,Z1491⟩,⟨(R (R Z2395 u102 102) u112 112),Z5773,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3317,(R Z6951 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4560,(R (R Z7625 u44 44) u108 108),(R (R Z587 u16 16) u44 44)⟩,⟨Z1825,(R Z5156 u78 78),Z1825,Z1825⟩,⟨(R u113 Z2621 113),Z6139,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3574,(R Z7068 u88 88),Z3574,Z3574⟩⟩,⟨⟨Z973,(R Z4774 u72 72),Z7799,Z973⟩,⟨Z1977,(R Z5283 u102 102),Z1977,Z1977⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6718,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,⟨Z3760,Z7185,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4076 u76 76),(R (R Z7365 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1194,(R Z4927 u76 76),Z1194,Z1194⟩,⟨(R Z2214 u44 44),(R Z5490 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,(R (R Z6874 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z272,Z4268,(R Z7540 u88 88),Z272⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5060 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),(R (R Z5803 u102 102) u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3393,(R Z6988 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R Z692 u16 16),Z4648,(R Z7711 u94 94),(R Z692 u16 16)⟩,⟨Z1857,(R (R Z5183 u78 78) u112 112),Z1857,Z1857⟩,⟨Z2671,Z6335,Z2671,Z2671⟩,⟨Z3642,Z7099,Z3642,Z3642⟩⟩,⟨⟨(R u92 Z1011 92),(R Z4793 u72 72),Z7828,(R u92 Z1011 92)⟩,⟨Z2034,Z5314,Z2034,Z2034⟩,⟨(R u49 Z2920 49),Z6744,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3813,(R Z7214 u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4120 u76 76),(R Z7408 u88 88),(R u65 Z68 65)⟩,⟨(R u26 Z1295 26),(R Z4950 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2329,(R Z5624 u102 102),Z2329,Z2329⟩,⟨Z3195,Z6897,Z3195,Z3195⟩⟩,⟨⟨(R Z375 u16 16),Z4312,(R (R (R Z7559 u44 44) u88 88) u108 108),(R Z375 u16 16)⟩,⟨Z1735,(R Z5080 u78 78),Z1735,Z1735⟩,⟨(R u113 Z2536 113),(R Z5853 u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3458,Z7013,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4720 u112 112),Z7741,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1896,Z5206,Z1896,Z1896⟩,⟨(R u49 Z2706 49),Z6535,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3682,Z7136,Z3682,Z3682⟩⟩,⟨⟨Z1074,(R (R Z4834 u72 72) u112 112),Z1074,Z1074⟩,⟨Z2099,Z5351,Z2099,Z2099⟩,⟨Z2977,Z6764,Z2977,Z2977⟩,⟨Z3873,(R Z7247 u94 94),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4174 u78 78) u112 112),(R (R Z7482 u44 44) u108 108),Z158⟩,⟨(R u92 Z1369 92),(R Z4995 u76 76),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2357,(R Z5698 u112 112),Z2357,Z2357⟩,⟨(R u63 Z3232 63),Z6925,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4432,Z7595,(R u26 Z475 26)⟩,⟨Z1791,(R (R Z5118 u78 78) u102 102),Z1791,Z1791⟩,⟨(R u113 Z2568 113),Z6031,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3517,Z7034,Z3517,Z3517⟩⟩,⟨⟨Z917,(R (R Z4752 u72 72) u78 78),(R (R Z7762 u44 44) u108 108),Z917⟩,⟨Z1931,Z5253,Z1931,Z1931⟩,⟨(R Z2774 u56 56),(R (R Z6635 u44 44) u108 108),(R Z2774 u56 56),(R Z2774 u56 56)⟩,⟨Z3710,(R (R Z7163 u44 44) u108 108),Z3710,Z3710⟩⟩,⟨⟨Z1091,(R (R (R Z4872 u72 72) u102 102) u112 112),Z1091,Z1091⟩,⟨Z2135,Z5395,Z2135,Z2135⟩,⟨(R Z3014 u90 90),(R (R Z6795 u88 88) u94 94),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨(R Z3984 u72 72),(R (R Z7284 u44 44) u108 108),(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4048 u72 72),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u65 Z23 65)⟩,⟨Z1153,(R (R Z4909 u76 76) u78 78),Z1153,Z1153⟩,⟨Z2179,Z5471,Z2179,Z2179⟩,⟨Z3071,Z6841,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z227 65),(R Z4240 u112 112),(R Z7527 u88 88),(R u65 Z227 65)⟩,⟨(R (R (R Z1497 u77 77) u94 94) u95 95),(R Z5037 u76 76),(R (R (R Z1497 u77 77) u94 94) u95 95),(R (R (R Z1497 u77 77) u94 94) u95 95)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R Z5785 u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3324,(R Z6956 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z619 15),Z4586,Z7631,(R u15 Z619 15)⟩,⟨Z1834,(R (R Z5160 u78 78) u102 102),Z1834,Z1834⟩,⟨(R u113 Z2632 113),Z6163,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,Z7081,Z3589,Z3589⟩⟩,⟨⟨Z980,(R Z4778 u72 72),(R (R Z7808 u44 44) u108 108),Z980⟩,⟨Z2004,Z5290,Z2004,Z2004⟩,⟨(R u127 Z2849 127),(R (R Z6726 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3764,Z7195,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4088 u76 76) u102 102),Z7380,(R u1 Z40 1)⟩,⟨Z1235,(R Z4935 u76 76),Z1235,Z1235⟩,⟨(R (R (R Z2238 u75 75) u108 108) u111 111),Z5498,(R (R (R Z2238 u75 75) u108 108) u111 111),(R (R (R Z2238 u75 75) u108 108) u111 111)⟩,⟨(R u127 Z3151 127),Z6878,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4280 u102 102),(R Z7544 u88 88),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5065 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z5813 u102 102) u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,Z6993,Z3432,Z3432⟩⟩,⟨⟨(R Z697 u16 16),Z4668,(R Z7722 u94 94),(R Z697 u16 16)⟩,⟨(R Z1866 u108 108),(R (R Z5189 u78 78) u112 112),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2680 120),(R Z6375 u88 88),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3649,Z7104,Z3649,Z3649⟩⟩,⟨⟨Z1023,(R Z4798 u72 72),Z7839,Z1023⟩,⟨Z2041,Z5319,Z2041,Z2041⟩,⟨(R u113 Z2943 113),Z6748,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3823,Z7219,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z87,(R Z4128 u78 78),(R (R Z7418 u44 44) u108 108),Z87⟩,⟨(R u26 Z1305 26),(R (R Z4957 u76 76) u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z5648 u112 112),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3200,(R Z6903 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z411 1),Z4338,(R Z7563 u88 88),(R u1 Z411 1)⟩,⟨(R Z1759 u102 102),(R (R Z5084 u78 78) u112 112),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2540 113),(R Z5865 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3464,Z7018,Z3464,Z3464⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z4735 u72 72) u76 76),Z7746,(R u26 Z875 26)⟩,⟨Z1917,Z5214,Z1917,Z1917⟩,⟨(R u113 Z2727 113),Z6555,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3689,Z7145,Z3689,Z3689⟩⟩,⟨⟨Z1078,(R Z4847 u72 72),Z1078,Z1078⟩,⟨Z2108,Z5375,Z2108,Z2108⟩,⟨(R u26 Z2983 26),Z6769,(R u26 Z2983 26),(R u26 Z2983 26)⟩,⟨Z3879,Z7254,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z164,(R Z4186 u78 78),(R Z7495 u88 88),Z164⟩,⟨(R u96 (R u92 Z1425 92) 96),(R (R Z5012 u76 76) u102 102),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨Z2361,(R Z5753 u102 102),Z2361,Z2361⟩,⟨(R u63 Z3236 63),Z6931,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4456 u112 112),Z7604,(R (R Z507 u76 76) u78 78)⟩,⟨Z1799,(R Z5122 u78 78),Z1799,Z1799⟩,⟨(R u113 Z2572 113),Z6051,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3530,Z7040,Z3530,Z3530⟩⟩,⟨⟨Z949,(R (R Z4758 u72 72) u78 78),Z7766,Z949⟩,⟨Z1935,(R Z5268 u102 102),Z1935,Z1935⟩,⟨Z2778,Z6667,Z2778,Z2778⟩,⟨Z3721,Z7167,Z3721,Z3721⟩⟩,⟨⟨Z1096,(R (R Z4879 u72 72) u112 112),Z1096,Z1096⟩,⟨Z2143,Z5402,Z2143,Z2143⟩,⟨Z3018,(R (R (R Z6801 u44 44) u88 88) u108 108),Z3018,Z3018⟩,⟨(R Z3998 u72 72),Z7288,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4057 u76 76),(R Z7321 u94 94),(R u65 Z27 65)⟩,⟨(R (R (R Z1176 u71 71) u88 88) u95 95),(R (R Z4914 u76 76) u78 78),(R (R (R Z1176 u71 71) u88 88) u95 95),(R (R (R Z1176 u71 71) u88 88) u95 95)⟩,⟨(R Z2183 u108 108),(R (R Z5477 u102 102) u112 112),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z6851 u44 44) u108 108),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z251,Z4248,(R Z7531 u88 88),Z251⟩,⟨(R u26 Z1507 26),(R (R Z5043 u76 76) u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5792 u102 102) u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3351,Z6961,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4606 u102 102) u112 112),(R Z7693 u94 94),(R u15 Z634 15)⟩,⟨(R Z1844 u44 44),(R (R Z5168 u78 78) u112 112),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2636 113),Z6207,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3613,(R Z7088 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z989,(R Z4783 u72 72),Z7813,Z989⟩,⟨(R Z2024 u111 111),Z5297,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u120 Z2888 120),Z6730,(R u120 Z2888 120),(R u120 Z2888 120)⟩,⟨Z3774,(R Z7205 u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4098 u76 76),(R (R Z7391 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1280,(R Z4940 u76 76),Z1280,Z1280⟩,⟨Z2300,(R Z5594 u112 112),Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z6883,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4296,(R Z7549 u88 88),(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5069 u78 78) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2528 113),(R Z5828 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,Z6998,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z735 15),(R Z4680 u112 112),(R (R (R Z7726 u44 44) u94 94) u108 108),(R u15 Z735 15)⟩,⟨(R Z1870 u108 108),Z5196,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2686 120),Z6411,(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3661,(R Z7124 u94 94),Z3661,Z3661⟩⟩,⟨⟨Z1051,(R (R Z4804 u72 72) u102 102),(R (R Z7845 u44 44) u108 108),Z1051⟩,⟨(R Z2051 u56 56),(R Z5323 u112 112),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u113 Z2953 113),(R Z6753 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3858,Z7224,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4142 u78 78),(R Z7442 u94 94),(R u65 Z117 65)⟩,⟨(R (R u26 Z1309 26) u28 28),(R Z4964 u76 76),(R (R u26 Z1309 26) u28 28),(R (R u26 Z1309 26) u28 28)⟩,⟨Z2349,Z5670,Z2349,Z2349⟩,⟨Z3209,Z6910,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z441 65),Z4352,(R Z7578 u94 94),(R u65 Z441 65)⟩,⟨(R Z1763 u102 102),(R (R Z5093 u78 78) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2544 49),Z5963,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,Z7024,Z3489,Z3489⟩⟩,⟨⟨Z902,(R (R (R Z4742 u72 72) u76 76) u102 102),Z7751,Z902⟩,⟨(R Z1922 u102 102),Z5220,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2738 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3694,Z7150,Z3694,Z3694⟩⟩,⟨⟨Z1082,(R Z4862 u72 72),Z1082,Z1082⟩,⟨Z2115,(R Z5383 u102 102),Z2115,Z2115⟩,⟨Z2994,Z6775,Z2994,Z2994⟩,⟨Z3883,(R (R Z7267 u44 44) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4194,(R (R Z7514 u88 88) u94 94),(R (R Z188 u72 72) u76 76)⟩,⟨(R u92 (R (R Z1444 u76 76) u90 90) 92),(R Z5019 u76 76),(R u92 (R (R Z1444 u76 76) u90 90) 92),(R u92 (R (R Z1444 u76 76) u90 90) 92)⟩,⟨Z2365,(R (R Z5757 u102 102) u112 112),Z2365,Z2365⟩,⟨(R u63 Z3247 63),Z6939,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4480 u102 102),Z7609,(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1814,(R Z5128 u78 78),Z1814,Z1814⟩,⟨(R u113 Z2576 113),Z6079,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3546,Z7046,Z3546,Z3546⟩⟩,⟨⟨Z961,(R (R Z4763 u72 72) u78 78),(R (R Z7777 u44 44) u108 108),Z961⟩,⟨Z1939,Z5272,Z1939,Z1939⟩,⟨(R u120 Z2790 120),(R (R Z6687 u44 44) u108 108),(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3735,Z7171,Z3735,Z3735⟩⟩,⟨⟨Z1112,(R Z4887 u72 72),Z1112,Z1112⟩,⟨Z2153,Z5410,Z2153,Z2153⟩,⟨(R u63 Z3025 63),(R Z6805 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4010 u72 72),Z7292,(R Z4010 u72 72),(R Z4010 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4028 u72 72),(R Z7307 u88 88),(R u1 Z5 1)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z4899 u72 72) u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2162 u44 44),Z5436,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3051 127),Z6817,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4217 u102 102),(R (R Z7520 u88 88) u94 94),(R (R Z193 u72 72) u76 76)⟩,⟨Z1470,(R (R Z5027 u76 76) u102 102),Z1470,Z1470⟩,⟨Z2370,(R Z5764 u112 112),Z2370,Z2370⟩,⟨(R u63 Z3265 63),(R (R Z6948 u88 88) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4510,(R (R Z7618 u44 44) u108 108),(R u15 Z524 15)⟩,⟨Z1821,(R Z5150 u78 78),Z1821,Z1821⟩,⟨(R u49 Z2597 49),Z6103,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3566,(R Z7054 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z969,(R Z4769 u72 72),(R (R Z7790 u44 44) u108 108),Z969⟩,⟨Z1944,(R Z5278 u102 102),Z1944,Z1944⟩,⟨(R u63 Z2826 63),Z6715,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3756,Z7181,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4062 u76 76),Z7355,(R u65 Z32 65)⟩,⟨Z1183,(R Z4922 u76 76),Z1183,Z1183⟩,⟨(R Z2188 u108 108),Z5486,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u92 Z3106 92),Z6867,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z263,Z4262,(R Z7536 u88 88),Z263⟩,⟨(R u26 Z1518 26),(R Z5056 u76 76),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R Z2479 u16 16) u44 44),(R (R Z5798 u102 102) u112 112),(R (R Z2479 u16 16) u44 44),(R (R Z2479 u16 16) u44 44)⟩,⟨Z3378,(R Z6984 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z689,(R Z4634 u112 112),(R (R (R Z7707 u44 44) u94 94) u108 108),Z689⟩,⟨Z1851,(R Z5177 u78 78),Z1851,Z1851⟩,⟨(R Z2668 u56 56),(R (R Z6275 u44 44) u108 108),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3637,(R Z7094 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u92 Z1005 92),(R (R Z4790 u72 72) u102 102),(R (R Z7824 u44 44) u108 108),(R u92 Z1005 92)⟩,⟨Z2030,(R Z5308 u112 112),Z2030,Z2030⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),(R Z6737 u94 94),(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩,⟨Z3800,(R Z7211 u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4116 u76 76),(R Z7404 u88 88),(R u65 Z65 65)⟩,⟨Z1287,(R Z4946 u76 76),Z1287,Z1287⟩,⟨Z2321,(R Z5618 u102 102),Z2321,Z2321⟩,⟨Z3175,Z6893,Z3175,Z3175⟩⟩,⟨⟨Z366,Z4306,(R Z7556 u88 88),Z366⟩,⟨Z1723,(R Z5076 u78 78),Z1723,Z1723⟩,⟨(R u113 Z2533 113),(R Z5843 u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3454,Z7010,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4708,(R Z7731 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1892,Z5202,Z1892,Z1892⟩,⟨Z2693,(R Z6511 u94 94),Z2693,Z2693⟩,⟨Z3670,(R (R Z7132 u44 44) u108 108),Z3670,Z3670⟩⟩,⟨⟨Z1070,(R Z4828 u72 72),Z7850,Z1070⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),Z5345,(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨Z2965,Z6761,Z2965,Z2965⟩,⟨Z3863,(R (R (R Z7243 u44 44) u94 94) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z146,(R Z4164 u78 78),(R (R Z7469 u44 44) u108 108),Z146⟩,⟨(R Z1363 u28 28),(R (R Z4987 u76 76) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2354,(R Z5683 u112 112),Z2354,Z2354⟩,⟨(R (R Z3226 u94 94) u128 128),Z6917,(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨(R u26 Z471 26),Z4366,Z7591,(R u26 Z471 26)⟩,⟨Z1787,(R Z5101 u78 78),Z1787,Z1787⟩,⟨(R u49 Z2549 49),Z6015,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,Z7031,Z3500,Z3500⟩⟩,⟨⟨Z913,(R (R Z4749 u72 72) u76 76),(R (R Z7759 u44 44) u108 108),Z913⟩,⟨Z1928,Z5248,Z1928,Z1928⟩,⟨Z2750,Z6615,Z2750,Z2750⟩,⟨Z3706,(R (R Z7158 u44 44) u108 108),Z3706,Z3706⟩⟩,⟨⟨Z1088,(R (R Z4869 u72 72) u102 102),Z1088,Z1088⟩,⟨Z2130,(R Z5389 u102 102),Z2130,Z2130⟩,⟨Z3008,(R (R Z6788 u44 44) u108 108),Z3008,Z3008⟩,⟨(R (R Z3978 u72 72) u78 78),Z7275,(R (R Z3978 u72 72) u78 78),(R (R Z3978 u72 72) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4042 u72 72),(R Z7312 u88 88),(R u65 Z20 65)⟩,⟨Z1132,(R (R Z4905 u76 76) u78 78),Z1132,Z1132⟩,⟨Z2170,(R Z5450 u112 112),Z2170,Z2170⟩,⟨(R u127 Z3062 127),(R Z6836 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4232,(R Z7524 u88 88),(R u1 Z212 1)⟩,⟨(R (R (R Z1494 u77 77) u94 94) u95 95),(R Z5034 u76 76),(R (R (R Z1494 u77 77) u94 94) u95 95),(R (R (R Z1494 u77 77) u94 94) u95 95)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u112 112),(R Z5775 u112 112),(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R (R Z2396 u78 78) u102 102) u112 112)⟩,⟨Z3318,(R Z6952 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4572,(R (R Z7626 u44 44) u108 108),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z1828,(R (R Z5157 u78 78) u102 102),Z1828,Z1828⟩,⟨(R u113 Z2622 113),Z6147,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3575,Z7069,Z3575,Z3575⟩⟩,⟨⟨Z974,(R (R Z4775 u72 72) u102 102),Z7800,Z974⟩,⟨Z1978,(R Z5284 u102 102),Z1978,Z1978⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z6720 u94 94),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,⟨Z3761,Z7187,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4082 u76 76),(R (R Z7372 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R Z4928 u76 76) u102 102),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2229,Z5492,Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R (R Z6875 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4274,(R (R (R Z7541 u44 44) u88 88) u108 108),(R (R Z294 u72 72) u78 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5061 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),(R (R Z5807 u102 102) u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3394,(R Z6989 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R Z693 u16 16),Z4656,(R Z7714 u94 94),(R Z693 u16 16)⟩,⟨Z1860,(R Z5185 u78 78),Z1860,Z1860⟩,⟨(R Z2673 u56 56),(R (R Z6359 u88 88) u94 94),(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3644,Z7100,Z3644,Z3644⟩⟩,⟨⟨Z1012,(R Z4794 u72 72),(R (R Z7833 u44 44) u108 108),Z1012⟩,⟨Z2035,Z5315,Z2035,Z2035⟩,⟨(R u49 Z2921 49),Z6745,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3814,(R Z7216 u94 94),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4122 u78 78),(R Z7409 u88 88),(R u65 Z69 65)⟩,⟨(R u26 Z1296 26),(R Z4951 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2338,(R Z5628 u112 112),Z2338,Z2338⟩,⟨Z3196,Z6898,Z3196,Z3196⟩⟩,⟨⟨(R Z377 u16 16),Z4318,(R (R (R Z7560 u44 44) u88 88) u108 108),(R Z377 u16 16)⟩,⟨Z1736,(R Z5081 u78 78),Z1736,Z1736⟩,⟨(R u113 Z2537 113),(R Z5858 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,Z7014,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4732,(R (R Z7743 u44 44) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,Z5207,Z1897,Z1897⟩,⟨(R u49 Z2707 49),Z6539,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3683,Z7137,Z3683,Z3683⟩⟩,⟨⟨Z1075,(R Z4836 u72 72),Z1075,Z1075⟩,⟨Z2104,(R Z5359 u112 112),Z2104,Z2104⟩,⟨(R u26 Z2978 26),(R Z6765 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3874,Z7249,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4175 u78 78) u112 112),Z7486,Z159⟩,⟨(R u92 Z1371 92),(R (R Z4998 u76 76) u112 112),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2358,(R Z5703 u112 112),Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R (R Z6927 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u26 Z476 26),Z4440,Z7596,(R u26 Z476 26)⟩,⟨Z1796,(R Z5119 u78 78),Z1796,Z1796⟩,⟨(R u113 Z2569 113),Z6035,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3519,Z7037,Z3519,Z3519⟩⟩,⟨⟨Z922,(R (R Z4753 u72 72) u78 78),Z7763,Z922⟩,⟨Z1932,(R Z5254 u112 112),Z1932,Z1932⟩,⟨(R Z2775 u56 56),(R (R Z6655 u44 44) u108 108),(R Z2775 u56 56),(R Z2775 u56 56)⟩,⟨Z3715,(R (R Z7164 u44 44) u108 108),Z3715,Z3715⟩⟩,⟨⟨Z1092,(R (R Z4874 u72 72) u102 102),Z1092,Z1092⟩,⟨Z2136,Z5396,Z2136,Z2136⟩,⟨(R Z3015 u90 90),(R Z6796 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨(R Z3986 u72 72),(R (R Z7285 u44 44) u108 108),(R Z3986 u72 72),(R Z3986 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4052 u76 76) u78 78),(R Z7316 u88 88),(R u65 Z24 65)⟩,⟨Z1154,(R (R Z4911 u76 76) u78 78),Z1154,Z1154⟩,⟨Z2180,(R Z5473 u102 102),Z2180,Z2180⟩,⟨Z3082,(R (R Z6843 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z239 65),Z4245,(R Z7528 u88 88),(R u65 Z239 65)⟩,⟨(R (R Z1499 u77 77) u95 95),(R (R Z5038 u76 76) u112 112),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5788,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,(R Z6957 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z620 15),(R Z4596 u102 102),(R Z7689 u94 94),(R u15 Z620 15)⟩,⟨Z1837,(R (R (R Z5161 u78 78) u102 102) u112 112),Z1837,Z1837⟩,⟨(R u113 Z2633 113),(R Z6179 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,(R Z7082 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z982,(R Z4779 u72 72),(R (R Z7809 u44 44) u108 108),Z982⟩,⟨Z2006,Z5293,Z2006,Z2006⟩,⟨(R u127 Z2850 127),Z6727,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3765,(R (R Z7197 u44 44) u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4092 u76 76),(R (R Z7388 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u26 Z1236 26),(R Z4936 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R (R Z2240 u75 75) u108 108) u111 111),(R Z5504 u112 112),(R (R (R Z2240 u75 75) u108 108) u111 111),(R (R (R Z2240 u75 75) u108 108) u111 111)⟩,⟨(R u127 Z3152 127),Z6880,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4284,(R Z7545 u88 88),(R (R Z298 u78 78) u102 102)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5066 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),(R Z5816 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3433,Z6994,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z731 15),Z4672,(R (R (R Z7723 u44 44) u94 94) u108 108),(R u15 Z731 15)⟩,⟨Z1867,(R Z5192 u78 78),Z1867,Z1867⟩,⟨Z2681,(R Z6379 u88 88),Z2681,Z2681⟩,⟨Z3651,Z7106,Z3651,Z3651⟩⟩,⟨⟨Z1025,(R Z4800 u72 72),Z7840,Z1025⟩,⟨Z2043,Z5320,Z2043,Z2043⟩,⟨(R u113 Z2946 113),Z6749,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3830,Z7220,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4130 u78 78),(R Z7434 u94 94),(R u1 Z91 1)⟩,⟨(R u26 Z1306 26),(R Z4958 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z5649 u112 112),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3201,(R Z6906 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z415 1),Z4341,(R Z7564 u88 88),(R u1 Z415 1)⟩,⟨(R Z1760 u102 102),(R Z5086 u78 78),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2541,Z5868,Z2541,Z2541⟩,⟨Z3465,Z7019,Z3465,Z3465⟩⟩,⟨⟨(R u26 Z881 26),(R (R Z4736 u72 72) u76 76),Z7747,(R u26 Z881 26)⟩,⟨(R Z1918 u102 102),Z5215,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2731 113),Z6559,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3690,(R (R Z7147 u44 44) u108 108),Z3690,Z3690⟩⟩,⟨⟨Z1079,(R (R Z4859 u72 72) u102 102),Z1079,Z1079⟩,⟨Z2109,(R Z5378 u112 112),Z2109,Z2109⟩,⟨(R u26 Z2984 26),Z6771,(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3880,Z7255,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z165,(R Z4188 u78 78),(R (R (R Z7496 u44 44) u88 88) u108 108),Z165⟩,⟨(R u96 (R u92 Z1427 92) 96),(R Z5014 u76 76),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨Z2362,(R Z5754 u102 102),Z2362,Z2362⟩,⟨(R u63 Z3237 63),(R Z6932 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4464,Z7606,(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1800,(R (R Z5123 u78 78) u112 112),Z1800,Z1800⟩,⟨(R u113 Z2573 113),(R Z6059 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3536,Z7043,Z3536,Z3536⟩⟩,⟨⟨Z950,(R (R (R Z4759 u72 72) u78 78) u102 102),Z7767,Z950⟩,⟨Z1936,Z5269,Z1936,Z1936⟩,⟨(R Z2779 u56 56),(R (R Z6675 u44 44) u108 108),(R Z2779 u56 56),(R Z2779 u56 56)⟩,⟨Z3722,Z7168,Z3722,Z3722⟩⟩,⟨⟨Z1101,(R Z4881 u72 72),Z1101,Z1101⟩,⟨Z2144,(R Z5404 u112 112),Z2144,Z2144⟩,⟨(R u63 Z3019 63),(R Z6802 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R Z4000 u72 72),Z7289,(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4058 u76 76),Z7329,(R u65 Z28 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R (R Z4917 u76 76) u78 78) u112 112),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2184 u108 108),(R Z5479 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z6858 u44 44) u108 108),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z256,Z4250,(R Z7532 u88 88),Z256⟩,⟨Z1508,(R (R Z5047 u76 76) u112 112),Z1508,Z1508⟩,⟨(R Z2475 u44 44),(R Z5794 u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3352,Z6965,Z3352,Z3352⟩⟩,⟨⟨Z643,(R (R Z4608 u102 102) u112 112),(R Z7695 u94 94),Z643⟩,⟨Z1845,(R Z5170 u78 78),Z1845,Z1845⟩,⟨Z2645,Z6211,Z2645,Z2645⟩,⟨Z3620,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u92 Z998 92),(R Z4784 u72 72),Z7814,(R u92 Z998 92)⟩,⟨(R (R Z2025 u71 71) u111 111),(R Z5299 u112 112),(R (R Z2025 u71 71) u111 111),(R (R Z2025 u71 71) u111 111)⟩,⟨(R u120 Z2891 120),Z6731,(R u120 Z2891 120),(R u120 Z2891 120)⟩,⟨Z3793,(R Z7206 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4100 u76 76),Z7392,(R u1 Z45 1)⟩,⟨(R Z1282 u90 90),(R Z4942 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2313,(R Z5608 u102 102),Z2313,Z2313⟩,⟨(R u127 Z3163 127),Z6884,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4297 u112 112),(R Z7550 u88 88),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5071 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),(R Z5833 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3439,Z6999,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z737 15),Z4692,(R Z7727 u94 94),(R u15 Z737 15)⟩,⟨Z1871,Z5198,Z1871,Z1871⟩,⟨Z2687,(R (R Z6431 u44 44) u108 108),Z2687,Z2687⟩,⟨Z3663,(R Z7127 u94 94),Z3663,Z3663⟩⟩,⟨⟨Z1052,(R Z4806 u72 72),(R (R Z7846 u44 44) u108 108),Z1052⟩,⟨Z2052,Z5325,Z2052,Z2052⟩,⟨(R u113 Z2955 113),Z6754,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3859,Z7226,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4152 u78 78),(R Z7443 u94 94),(R u65 Z118 65)⟩,⟨(R (R u26 Z1311 26) u28 28),(R Z4965 u76 76),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨Z2350,Z5671,Z2350,Z2350⟩,⟨Z3211,(R (R Z6912 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z452 65),(R Z4354 u112 112),(R Z7580 u94 94),(R u65 Z452 65)⟩,⟨Z1765,(R Z5094 u78 78),Z1765,Z1765⟩,⟨(R u49 Z2545 49),Z5991,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3491,(R (R Z7027 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z903,(R (R Z4743 u72 72) u76 76),Z7752,Z903⟩,⟨Z1923,Z5221,Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6587,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3697,Z7151,Z3697,Z3697⟩⟩,⟨⟨Z1083,(R (R Z4864 u72 72) u112 112),Z1083,Z1083⟩,⟨Z2116,(R Z5384 u102 102),Z2116,Z2116⟩,⟨Z2997,Z6776,Z2997,Z2997⟩,⟨Z3886,Z7268,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4204,(R (R Z7515 u88 88) u94 94),(R (R Z189 u72 72) u76 76)⟩,⟨Z1447,(R Z5020 u76 76),Z1447,Z1447⟩,⟨Z2366,(R Z5759 u102 102),Z2366,Z2366⟩,⟨(R u127 Z3253 127),(R (R Z6941 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4484,Z7611,(R u15 Z513 15)⟩,⟨Z1815,(R (R Z5129 u78 78) u102 102),Z1815,Z1815⟩,⟨(R u113 Z2577 113),(R (R Z6083 u44 44) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3547,Z7047,Z3547,Z3547⟩⟩,⟨⟨Z964,(R (R (R Z4764 u72 72) u78 78) u112 112),(R (R Z7782 u44 44) u108 108),Z964⟩,⟨Z1940,(R Z5273 u112 112),Z1940,Z1940⟩,⟨(R u120 Z2792 120),Z6695,(R u120 Z2792 120),(R u120 Z2792 120)⟩,⟨Z3742,Z7172,Z3742,Z3742⟩⟩,⟨⟨Z1121,(R Z4888 u72 72),Z1121,Z1121⟩,⟨Z2154,Z5411,Z2154,Z2154⟩,⟨(R u63 Z3037 63),Z6812,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4012 u72 72),(R Z7293 u88 88),(R Z4012 u72 72),(R Z4012 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4032 u72 72),(R (R Z7309 u88 88) u94 94),(R u1 Z9 1)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z4900 u72 72) u112 112),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2167,(R Z5439 u112 112),Z2167,Z2167⟩,⟨(R u127 Z3056 127),(R Z6832 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z194,(R Z4219 u102 102),(R (R Z7521 u88 88) u94 94),Z194⟩,⟨Z1471,(R (R Z5028 u76 76) u102 102),Z1471,Z1471⟩,⟨Z2373,(R Z5770 u112 112),Z2373,Z2373⟩,⟨(R u63 Z3267 63),(R Z6949 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4512,(R (R Z7623 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1822,(R (R Z5153 u78 78) u112 112),Z1822,Z1822⟩,⟨(R u49 Z2598 49),(R Z6115 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3569,Z7064,Z3569,Z3569⟩⟩,⟨⟨Z970,(R Z4771 u72 72),Z7792,Z970⟩,⟨Z1948,(R Z5279 u102 102),Z1948,Z1948⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6716,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,⟨Z3758,(R (R Z7183 u44 44) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4063 u76 76),(R (R Z7357 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1185,(R Z4924 u76 76),Z1185,Z1185⟩,⟨Z2189,Z5487,Z2189,Z2189⟩,⟨(R u92 Z3112 92),Z6868,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z267,Z4264,(R Z7538 u88 88),Z267⟩,⟨(R u26 Z1519 26),(R Z5057 u78 78),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2509 49),(R Z5800 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3380,(R Z6985 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z690,(R Z4636 u112 112),(R Z7708 u94 94),Z690⟩,⟨Z1854,(R (R Z5179 u78 78) u112 112),Z1854,Z1854⟩,⟨(R Z2669 u56 56),Z6311,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3639,Z7097,Z3639,Z3639⟩⟩,⟨⟨Z1006,(R Z4791 u72 72),(R (R Z7825 u44 44) u108 108),Z1006⟩,⟨Z2031,(R Z5309 u112 112),Z2031,Z2031⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),Z6741,(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩,⟨Z3810,(R Z7212 u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4117 u76 76),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u65 Z66 65)⟩,⟨(R u26 Z1293 26),(R Z4947 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2326,(R (R Z5621 u102 102) u112 112),Z2326,Z2326⟩,⟨Z3177,Z6894,Z3177,Z3177⟩⟩,⟨⟨Z369,Z4308,(R (R (R Z7557 u44 44) u88 88) u108 108),Z369⟩,⟨Z1733,(R Z5078 u78 78),Z1733,Z1733⟩,⟨(R u113 Z2534 113),Z5846,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3455,(R (R Z7011 u44 44) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4716 u112 112),(R (R Z7736 u44 44) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1893,Z5203,Z1893,Z1893⟩,⟨Z2697,(R (R (R Z6515 u44 44) u94 94) u108 108),Z2697,Z2697⟩,⟨Z3672,Z7133,Z3672,Z3672⟩⟩,⟨⟨Z1071,(R (R Z4829 u72 72) u102 102),Z1071,Z1071⟩,⟨Z2083,(R Z5348 u112 112),Z2083,Z2083⟩,⟨(R u26 Z2969 26),Z6762,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3866,(R Z7244 u94 94),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z148,(R Z4168 u78 78),(R (R Z7480 u44 44) u108 108),Z148⟩,⟨(R Z1364 u28 28),(R Z4990 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2355,(R Z5689 u112 112),Z2355,Z2355⟩,⟨(R (R Z3227 u94 94) u128 128),(R Z6918 u88 88),(R (R Z3227 u94 94) u128 128),(R (R Z3227 u94 94) u128 128)⟩⟩,⟨⟨Z472,Z4368,(R (R Z7592 u44 44) u108 108),Z472⟩,⟨Z1788,(R Z5115 u78 78),Z1788,Z1788⟩,⟨(R u49 Z2550 49),Z6019,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,Z7032,Z3505,Z3505⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4750 u72 72) u76 76),(R (R Z7760 u44 44) u108 108),(R Z914 u90 90)⟩,⟨Z1929,(R Z5249 u102 102),Z1929,Z1929⟩,⟨Z2753,Z6619,Z2753,Z2753⟩,⟨Z3707,Z7159,Z3707,Z3707⟩⟩,⟨⟨Z1089,(R (R Z4870 u72 72) u102 102),Z1089,Z1089⟩,⟨Z2133,Z5390,Z2133,Z2133⟩,⟨Z3012,Z6790,Z3012,Z3012⟩,⟨(R (R Z3980 u72 72) u78 78),(R (R Z7278 u44 44) u108 108),(R (R Z3980 u72 72) u78 78),(R (R Z3980 u72 72) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4044 u72 72),(R Z7313 u88 88),(R u65 Z21 65)⟩,⟨Z1135,(R (R Z4906 u76 76) u78 78),Z1135,Z1135⟩,⟨Z2171,(R Z5464 u102 102),Z2171,Z2171⟩,⟨(R u127 Z3063 127),(R Z6837 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4236,(R Z7525 u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5035 u76 76),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),(R Z5779 u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,⟨Z3320,(R (R (R Z6954 u44 44) u88 88) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4574 u112 112),Z7627,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1830,(R (R Z5158 u78 78) u102 102),Z1830,Z1830⟩,⟨(R u113 Z2623 113),(R (R Z6151 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3578,(R Z7071 u94 94),Z3578,Z3578⟩⟩,⟨⟨Z976,(R Z4776 u72 72),Z7801,Z976⟩,⟨Z2001,Z5285,Z2001,Z2001⟩,⟨(R u127 Z2846 127),Z6723,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3762,(R Z7188 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4084 u76 76),Z7376,(R u1 Z38 1)⟩,⟨(R Z1205 u56 56),(R Z4930 u76 76),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2236 u108 108) u111 111),Z5493,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u63 Z3128 63),(R (R Z6876 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4276,(R Z7542 u88 88),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5063 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),(R Z5810 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,(R Z6990 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R Z694 u16 16),(R Z4658 u112 112),(R Z7716 u94 94),(R Z694 u16 16)⟩,⟨Z1863,(R Z5186 u78 78),Z1863,Z1863⟩,⟨(R u120 Z2678 120),(R Z6363 u88 88),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3645,(R (R Z7102 u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u92 Z1016 92),(R (R Z4795 u72 72) u112 112),(R (R Z7835 u44 44) u108 108),(R u92 Z1016 92)⟩,⟨Z2037,Z5317,Z2037,Z2037⟩,⟨(R u49 Z2932 49),Z6746,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3816,Z7217,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4124 u78 78),(R Z7410 u88 88),(R u65 Z70 65)⟩,⟨(R u26 Z1297 26),(R Z4953 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2342 u111 111),(R Z5639 u112 112),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3197,Z6899,Z3197,Z3197⟩⟩,⟨⟨(R Z378 u16 16),Z4322,(R Z7561 u88 88),(R Z378 u16 16)⟩,⟨Z1737,(R Z5082 u78 78),Z1737,Z1737⟩,⟨(R u113 Z2538 113),(R Z5859 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3462,Z7015,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4733 u72 72) u76 76) u78 78),Z7744,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,Z5212,Z1911,Z1911⟩,⟨(R u49 Z2717 49),Z6543,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3684,(R (R Z7140 u44 44) u108 108),Z3684,Z3684⟩⟩,⟨⟨Z1076,(R Z4837 u72 72),Z1076,Z1076⟩,⟨Z2105,Z5361,Z2105,Z2105⟩,⟨(R u26 Z2980 26),Z6766,(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3875,(R (R Z7252 u44 44) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4176 u78 78) u112 112),(R (R Z7490 u88 88) u94 94),Z160⟩,⟨(R u92 Z1376 92),(R Z5000 u76 76),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2359,(R Z5704 u112 112),Z2359,Z2359⟩,⟨(R u63 Z3234 63),Z6929,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4448,(R (R Z7600 u44 44) u108 108),(R u26 Z478 26)⟩,⟨Z1797,(R Z5120 u78 78),Z1797,Z1797⟩,⟨(R u113 Z2570 113),Z6043,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3524,Z7038,Z3524,Z3524⟩⟩,⟨⟨Z940,(R (R Z4755 u72 72) u78 78),Z7764,Z940⟩,⟨Z1933,Z5256,Z1933,Z1933⟩,⟨(R Z2776 u56 56),Z6659,(R Z2776 u56 56),(R Z2776 u56 56)⟩,⟨Z3716,(R (R Z7165 u44 44) u108 108),Z3716,Z3716⟩⟩,⟨⟨Z1094,(R (R Z4875 u72 72) u102 102),Z1094,Z1094⟩,⟨Z2141,(R Z5399 u112 112),Z2141,Z2141⟩,⟨(R Z3016 u90 90),(R Z6798 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨(R Z3988 u72 72),(R (R Z7286 u44 44) u108 108),(R Z3988 u72 72),(R Z3988 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4054 u76 76),(R Z7317 u88 88),(R u65 Z25 65)⟩,⟨Z1155,(R (R (R Z4912 u76 76) u78 78) u102 102),Z1155,Z1155⟩,⟨Z2181,(R Z5474 u102 102),Z2181,Z2181⟩,⟨(R Z3093 u28 28),Z6844,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z247,Z4246,(R Z7529 u88 88),Z247⟩,⟨(R u26 Z1505 26),(R Z5040 u76 76),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5789 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3326,(R Z6958 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z621 15),(R Z4600 u102 102),(R Z7690 u94 94),(R u15 Z621 15)⟩,⟨(R Z1839 u44 44),(R (R Z5163 u78 78) u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2634 113),Z6195,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3595,(R (R Z7084 u88 88) u94 94),Z3595,Z3595⟩⟩,⟨⟨Z983,(R (R Z4780 u72 72) u112 112),(R (R Z7810 u44 44) u108 108),Z983⟩,⟨Z2009,(R Z5294 u112 112),Z2009,Z2009⟩,⟨(R u127 Z2852 127),Z6728,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3767,(R Z7202 u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4094 u76 76),(R (R Z7389 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u26 Z1239 26),(R Z4937 u76 76),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R (R Z2241 u75 75) u111 111),(R Z5505 u112 112),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨(R u127 Z3153 127),Z6881,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4288,(R (R (R Z7547 u44 44) u88 88) u108 108),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5067 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),(R Z5819 u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,(R (R Z6996 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z732 15),Z4676,(R (R (R Z7724 u44 44) u94 94) u108 108),(R u15 Z732 15)⟩,⟨(R Z1868 u108 108),Z5193,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2684 120),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3654,(R Z7121 u94 94),Z3654,Z3654⟩⟩,⟨⟨Z1046,(R Z4801 u72 72),(R (R Z7843 u44 44) u108 108),Z1046⟩,⟨Z2045,Z5321,Z2045,Z2045⟩,⟨(R u113 Z2947 113),(R Z6750 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3847,(R (R Z7222 u44 44) u108 108),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4132 u78 78),(R (R (R Z7439 u44 44) u94 94) u108 108),(R u1 Z92 1)⟩,⟨(R u26 Z1307 26),(R Z4959 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R (R Z2347 u77 77) u111 111),(R Z5663 u102 102),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3203,Z6907,Z3203,Z3203⟩⟩,⟨⟨(R u1 Z426 1),Z4343,(R Z7565 u88 88),(R u1 Z426 1)⟩,⟨(R Z1761 u102 102),(R Z5087 u78 78),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2542 49),(R Z5871 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,Z7020,Z3467,Z3467⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4738 u72 72) u76 76),(R (R Z7749 u44 44) u108 108),(R u26 Z882 26)⟩,⟨(R Z1919 u102 102),Z5217,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2732 113),Z6563,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3691,Z7148,Z3691,Z3691⟩⟩,⟨⟨Z1080,(R Z4860 u72 72),Z1080,Z1080⟩,⟨Z2110,Z5380,Z2110,Z2110⟩,⟨Z2986,Z6773,Z2986,Z2986⟩,⟨Z3881,Z7256,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z177,Z4190,(R Z7500 u88 88),Z177⟩,⟨(R u92 Z1429 92),(R Z5015 u76 76),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2363,(R Z5755 u102 102),Z2363,Z2363⟩,⟨(R u63 Z3239 63),(R Z6935 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4468,(R (R Z7607 u44 44) u108 108),(R (R Z509 u76 76) u90 90)⟩,⟨Z1808,(R Z5125 u78 78),Z1808,Z1808⟩,⟨(R u113 Z2574 113),Z6063,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3539,Z7044,Z3539,Z3539⟩⟩,⟨⟨Z952,(R (R Z4760 u72 72) u78 78),(R (R Z7771 u44 44) u108 108),Z952⟩,⟨Z1937,Z5270,Z1937,Z1937⟩,⟨(R u120 Z2781 120),(R (R Z6679 u44 44) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3724,Z7169,Z3724,Z3724⟩⟩,⟨⟨Z1108,(R Z4882 u72 72),Z1108,Z1108⟩,⟨Z2145,Z5406,Z2145,Z2145⟩,⟨(R u63 Z3023 63),(R Z6803 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨(R Z4002 u72 72),Z7290,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4059 u76 76),(R Z7343 u94 94),(R u65 Z29 65)⟩,⟨(R (R (R Z1179 u71 71) u88 88) u95 95),(R (R Z4919 u76 76) u78 78),(R (R (R Z1179 u71 71) u88 88) u95 95),(R (R (R Z1179 u71 71) u88 88) u95 95)⟩,⟨(R Z2185 u108 108),(R Z5480 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z6864 u44 44) u108 108),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z258,Z4252,(R Z7533 u88 88),Z258⟩,⟨Z1509,(R Z5049 u76 76),Z1509,Z1509⟩,⟨(R (R Z2476 u16 16) u44 44),(R Z5795 u102 102),(R (R Z2476 u16 16) u44 44),(R (R Z2476 u16 16) u44 44)⟩,⟨Z3357,(R (R Z6966 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z676,(R Z4616 u102 102),(R Z7696 u94 94),Z676⟩,⟨Z1847,(R Z5173 u78 78),Z1847,Z1847⟩,⟨Z2647,(R (R Z6215 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3632,(R Z7091 u88 88),Z3632,Z3632⟩⟩,⟨⟨Z999,(R Z4786 u72 72),Z7815,Z999⟩,⟨(R (R Z2027 u71 71) u111 111),Z5302,(R (R Z2027 u71 71) u111 111),(R (R Z2027 u71 71) u111 111)⟩,⟨(R u120 Z2897 120),Z6732,(R u120 Z2897 120),(R u120 Z2897 120)⟩,⟨Z3794,(R Z7207 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4104 u76 76),Z7395,(R u65 Z62 65)⟩,⟨(R Z1283 u90 90),(R (R Z4943 u76 76) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2315,Z5611,Z2315,Z2315⟩,⟨(R u127 Z3164 127),(R Z6887 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z356,(R Z4298 u112 112),(R Z7551 u88 88),Z356⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5072 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),(R Z5834 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3445,Z7000,Z3445,Z3445⟩⟩,⟨⟨(R (R u15 Z741 15) u16 16),(R Z4694 u112 112),(R Z7728 u94 94),(R (R u15 Z741 15) u16 16)⟩,⟨Z1873,(R Z5199 u102 102),Z1873,Z1873⟩,⟨(R u120 Z2690 120),(R Z6495 u94 94),(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3665,Z7129,Z3665,Z3665⟩⟩,⟨⟨Z1053,(R (R Z4809 u72 72) u112 112),(R (R Z7847 u44 44) u108 108),Z1053⟩,⟨(R Z2054 u56 56),Z5326,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u113 Z2956 113),Z6757,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3860,(R Z7238 u94 94),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4154 u78 78) u102 102),(R (R Z7448 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R (R u26 Z1314 26) u28 28),(R Z4981 u76 76),(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨Z2351,(R (R Z5676 u102 102) u112 112),Z2351,Z2351⟩,⟨Z3220,Z6913,Z3220,Z3220⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),(R Z4356 u112 112),(R (R (R Z7583 u44 44) u94 94) u108 108),(R (R Z455 u75 75) u77 77)⟩,⟨Z1770,(R Z5095 u78 78),Z1770,Z1770⟩,⟨(R u49 Z2546 49),Z5995,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,(R (R Z7028 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z909,(R (R Z4744 u72 72) u76 76),(R (R Z7754 u44 44) u108 108),Z909⟩,⟨Z1925,Z5237,Z1925,Z1925⟩,⟨(R u113 Z2743 113),Z6591,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3699,(R (R Z7153 u44 44) u108 108),Z3699,Z3699⟩⟩,⟨⟨Z1085,(R Z4866 u72 72),Z1085,Z1085⟩,⟨Z2119,(R Z5385 u102 102),Z2119,Z2119⟩,⟨Z3002,Z6777,Z3002,Z3002⟩,⟨Z3934,Z7269,Z3934,Z3934⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4208,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R Z190 u72 72)⟩,⟨Z1452,(R (R Z5021 u76 76) u102 102),Z1452,Z1452⟩,⟨Z2367,(R Z5760 u102 102),Z2367,Z2367⟩,⟨(R u127 Z3254 127),Z6943,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4496,Z7612,(R u15 Z517 15)⟩,⟨Z1817,(R (R Z5134 u78 78) u112 112),Z1817,Z1817⟩,⟨Z2593,Z6087,Z2593,Z2593⟩,⟨Z3550,(R (R Z7048 u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z965,(R (R Z4766 u72 72) u78 78),(R (R Z7787 u44 44) u108 108),Z965⟩,⟨Z1941,Z5275,Z1941,Z1941⟩,⟨(R u120 Z2794 120),Z6703,(R u120 Z2794 120),(R u120 Z2794 120)⟩,⟨Z3743,(R Z7174 u88 88),Z3743,Z3743⟩⟩,⟨⟨(R (R Z1123 u88 88) u94 94),(R (R Z4890 u72 72) u112 112),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2155,(R Z5413 u112 112),Z2155,Z2155⟩,⟨(R u127 Z3045 127),(R (R Z6813 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R (R Z4016 u72 72) u102 102),(R Z7296 u94 94),(R (R Z4016 u72 72) u102 102),(R (R Z4016 u72 72) u102 102)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33164 ok33164)
