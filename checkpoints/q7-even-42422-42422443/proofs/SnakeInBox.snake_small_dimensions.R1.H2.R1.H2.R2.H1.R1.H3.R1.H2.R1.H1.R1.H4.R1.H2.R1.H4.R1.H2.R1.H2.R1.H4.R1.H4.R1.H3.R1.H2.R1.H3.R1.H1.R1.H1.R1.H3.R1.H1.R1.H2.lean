import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s33866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 909834881834975244) (lf 57349)) (node (lf 25841275035655) (lf 8265069165716397735952) (lf 891820485607211076) (lf 25841275035655)) (node (lf 1026930679425286276) (lf 1135017065582231596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798663) (lf 105014501179430) (lf 7986798663) (lf 7986798663))) (node (node (lf 79791760605869320014209028) (lf 3277139) (lf 8117540251321749930004) (lf 79791760605869320014209028)) (node (lf 16107552912) (lf 900822184887795736) (lf 16107552912) (lf 16107552912)) (node (lf 5436383245) (lf 1135009369000771642) (lf 5436383245) (lf 5436383245)) (node (lf 1974511) (lf 107764958199876) (lf 1974511) (lf 1974511))) (node (node (lf 10182728842672787832836) (lf 100066497314840) (lf 6567806593440074252326) (lf 10182728842672787832836)) (node (lf 9002857885867424759956) (lf 10469507100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164759) (lf 123159664394326) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710259286072) (lf 6789140484234552836104) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 8117414157133615939732) (lf 136352529055808) (lf 7969876243231931924530) (lf 8117414157133615939732)) (node (lf 138001260109995) (lf 1080977167783411752) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218653) (lf 108858027065356) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007711) (lf 738671705165299724) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1335435) (lf 3457321) (lf 7248412684) (lf 1335435)) (node (lf 31338833174565) (lf 85766202163224) (lf 972886378411655238) (lf 31338833174565)) (node (lf 8486430125394151096454) (lf 1117024657037197356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711983305) (lf 1004413779524010034) (lf 16711983305) (lf 16711983305))) (node (node (lf 909820593553129611) (lf 3490145) (lf 7231889378995314442276) (lf 909820593553129611)) (node (lf 6863008549520194945170) (lf 1117002666804314136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1071978770998051014) (lf 1008919572671742016) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315731) (lf 118760074313808) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 10939105320) (lf 846767996659007526) (lf 5838921751)) (node (lf 135801968418983) (lf 100059182366760) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769369) (lf 9150666042126304673878) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956054201) (lf 6789167505832317108232) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1564833) (lf 1008923975214694486) (lf 7305757431078695960632) (lf 1564833)) (node (lf 35738221977645) (lf 1135039055815114792) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555800657) (lf 860278798225293332) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023615) (lf 891802890870751244) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 9002749779680795328532) (lf 11074084997)) (node (lf 129204361715851) (lf 136347495235608) (lf 129204361715851) (lf 129204361715851)) (node (lf 13490512069) (lf 963869282075672628) (lf 13490512069) (lf 13490512069)) (node (lf 1126030764498567338) (lf 122607895183416) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13892706443) (lf 3506545) (lf 7305739405685070168100) (lf 13892706443)) (node (lf 33538930286629) (lf 1080981565829988376) (lf 33538930286629) (lf 33538930286629)) (node (lf 7583965257) (lf 113263120072776) (lf 7583965257) (lf 7583965257)) (node (lf 136905641205941) (lf 122610042896472) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3959660571) (lf 10939269164) (lf 6936804527508742930474) (lf 3959660571)) (node (lf 66524279136281) (lf 12080021544) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794139) (lf 74773166129160) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 9002839845076273135624) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214797329) (lf 85771570872336) (lf 909828285167910968) (lf 2214797329)) (node (lf 103916332548252) (lf 963869282075574316) (lf 103916332548252) (lf 103916332548252)) (node (lf 942183) (lf 105013293449236) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 1098969576328445964) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 828743702544842772) (lf 11208417415)) (node (lf 11068316684945203691532) (lf 900815587817930776) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 981897982089117834) (lf 9298122882434240004148) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194347) (lf 103361341546556) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 3416479) (lf 882795694166409252) (lf 3422724115)) (node (lf 134702859460787) (lf 10469343260) (lf 134702859460787) (lf 134702859460787)) (node (lf 1089990970954113218) (lf 9150593976835685220424) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 74772159496200) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129237020685) (lf 100066497396790) (lf 972870985248866346) (lf 51129237020685)) (node (lf 136351858475188) (lf 524328) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029675162) (lf 122604673957896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 891787498379329544) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1400995) (lf 900799095143497744) (lf 7969885255928744820796) (lf 1400995)) (node (lf 11806492703664705601568) (lf 1135009369000722476) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8929278100447367282850) (lf 90166329475108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 1098976173398310924) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3522847) (lf 107759387836428) (lf 155659)) (node (lf 56628540203047) (lf 119856431841296) (lf 909834884116725828) (lf 56628540203047)) (node (lf 98531217821735768226848834) (lf 14362001452) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892551) (lf 105014501408806) (lf 1892551) (lf 1892551))) (node (node (lf 900799099506311300) (lf 3408215) (lf 6272640672762163413028) (lf 900799099506311300)) (node (lf 32439284441139) (lf 524312) (lf 32439284441139) (lf 32439284441139)) (node (lf 7315628101) (lf 136351925076026) (lf 7315628101) (lf 7315628101)) (node (lf 7852679251) (lf 1099000917779185732) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182836931263069331460) (lf 109962102112280) (lf 6936777503711955402790) (lf 10182836931263069331460)) (node (lf 1499191) (lf 7600959364060951412764) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 123159932829786) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554745) (lf 7453223270889304653832) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270363) (lf 13825761358) (lf 909824986633027634) (lf 270363)) (node (lf 9224227824150619963546) (lf 14630469672) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553297944732) (lf 14965932044) (lf 138553297944732) (lf 138553297944732)) (node (lf 115457138689183988937637950) (lf 882786895388639244) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1089541) (lf 3309867) (lf 118754504278028) (lf 1089541)) (node (lf 1333096278779019300) (lf 1116978477548142616) (lf 990902975944425546) (lf 1333096278779019300)) (node (lf 44535120453701) (lf 109962840309806) (lf 44535120453701) (lf 44535120453701)) (node (lf 131956832239816) (lf 1004421476105519154) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 3020136461) (lf 3195235) (lf 7748398213060121411620) (lf 3020136461)) (node (lf 8929061901273685835922) (lf 981897974504865816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 14630469696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 122610311200848) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 10939269160) (lf 891803991053746214) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 113254932512808) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987498008) (lf 9298276029010826690656) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8389615731) (lf 7969759126551875895304) (lf 8389615731) (lf 8389615731))) (node (node (lf 1564827) (lf 1135030262339436640) (lf 7969840217733447778360) (lf 1564827)) (node (lf 68723839311917) (lf 95661806960684) (lf 68723839311917) (lf 68723839311917)) (node (lf 106390194929471083827036192) (lf 1004403881905946644) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105473) (lf 972867685371379724) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 6789167512429386874900) (lf 13221798021)) (node (lf 1053944578863022218) (lf 100059182366744) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14564270277) (lf 109963242962996) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 101162318291000) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187857) (lf 3309941) (lf 7969822192339821985828) (lf 1187857)) (node (lf 64325255864357) (lf 1117015860944044056) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965201) (lf 8855365006862502707272) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863540) (lf 134153237332076) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10537361547) (lf 117658683621420) (lf 828755797172748330) (lf 10537361547)) (node (lf 31339638497305) (lf 1080962874132037672) (lf 31339638497305) (lf 31339638497305)) (node (lf 104576584825608357357895706) (lf 860278797419986952) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084797) (lf 7969840191345168711688) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6509830161) (lf 79169132494864) (lf 101162318168120) (lf 6509830161)) (node (lf 1564735) (lf 1135006070465789996) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1004393987374891044) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 891806189405683724) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1122313) (lf 3342661) (lf 9002857866071852417044) (lf 1122313)) (node (lf 11142328850567594852366) (lf 927840484519739416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436432453) (lf 900819985864589366) (lf 5436432453) (lf 5436432453)) (node (lf 16040943823) (lf 909834889686761540) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 3383707) (lf 891802893421166628) (lf 10403094675)) (node (lf 103916265447589) (lf 1116978477548273692) (lf 103916265447589) (lf 103916265447589)) (node (lf 8929206034056095482002) (lf 123159127523406) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 74774038544392) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280076) (lf 1116992774085738550) (lf 7969822200036403380274) (lf 85837127663781805736280076)) (node (lf 33539064487979) (lf 136347495432232) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321755) (lf 74774039224328) (lf 6510321755) (lf 6510321755)) (node (lf 139104664395965) (lf 909801898767892488) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528357437477) (lf 7379508356586416799760) (lf 103361341423676) (lf 55528357437477)) (node (lf 614467) (lf 117653516058668) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 105014367191076) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 101160438923276) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 108858899480588) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 138548129792016) (lf 107759387934788) (lf 88859811120685952352403462)) (node (lf 118211393167559) (lf 16912449580) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 105014769614890) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3277145) (lf 7231871364596804927524) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 136347495432216) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12249124504285399777292) (lf 927851479636181056) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 8255332403) (lf 1099000917913403462) (lf 8255332403) (lf 8255332403))) (node (node (lf 85771907383428) (lf 123156241842200) (lf 828753596270444582) (lf 85771907383428)) (node (lf 93696104730989123407757334) (lf 117658213859356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348809) (lf 136354475212896) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018101) (lf 8117306057544056471560) (lf 17249018101) (lf 17249018101))) (node (node (lf 221207) (lf 1117005968225271886) (lf 97863783284786) (lf 221207)) (node (lf 35738222026797) (lf 16912449576) (lf 35738222026797) (lf 35738222026797)) (node (lf 778331) (lf 120952655151116) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 81371108376588) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630585349) (lf 3408175) (lf 6272631656766815633428) (lf 4630585349)) (node (lf 32438747504683) (lf 100059182333976) (lf 1098997064119550032) (lf 32438747504683)) (node (lf 44535120453641) (lf 138550143057966) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 122607492759602) (lf 1925227) (lf 1925227))) (node (node (lf 5301723147) (lf 3178861) (lf 6789203550022498926628) (lf 5301723147)) (node (lf 31339638579221) (lf 1135020364117164056) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465169) (lf 16912449600) (lf 5436465169) (lf 5436465169)) (node (lf 13724918087124272316468) (lf 134148203995216) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 31337759285257) (lf 117658683621416) (lf 945847186716491814) (lf 31337759285257)) (node (lf 35737953558581) (lf 131948911886376) (lf 35737953558581) (lf 35737953558581)) (node (lf 136903762043081) (lf 105014769737770) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599027) (lf 7969795155348894924808) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826967) (lf 810727101253746704) (lf 7453367412465659838520) (lf 1826967)) (node (lf 68723570810909) (lf 1008901980485435436) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714764448) (lf 1004411578487455764) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658067521) (lf 801731996492808204) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 6936777493816350752788) (lf 4764803079)) (node (lf 59926403964965) (lf 113254932512792) (lf 59926403964965) (lf 59926403964965)) (node (lf 972888033719779464) (lf 9298086853637220974644) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110016824881924623630630956) (lf 1004410481660166204) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10035389081661512728588) (lf 3424633) (lf 846766895268331556) (lf 10035389081661512728588)) (node (lf 64325524299797) (lf 927827290380107804) (lf 64325524299797) (lf 64325524299797)) (node (lf 62128917192721) (lf 131954818023496) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 747672307484426248) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 11678277678) (lf 7969840210036866383914) (lf 14698111123)) (node (lf 66524816023593) (lf 927841584031383592) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003542139083) (lf 1004403881100640264) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 7305793433487435923464) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15100813457) (lf 963849490866176016) (lf 9002983986652628320312) (lf 15100813457)) (node (lf 516143) (lf 12214255660) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 1004403882979688484) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 1098971775351734284) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133852274697) (lf 3342663) (lf 882786898073387028) (lf 40133852274697)) (node (lf 16040452267) (lf 1080962874132037656) (lf 16040452267) (lf 16040452267)) (node (lf 6241738821) (lf 109963377180726) (lf 6241738821) (lf 6241738821)) (node (lf 16040714415) (lf 122608700489796) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 13087408144) (lf 945846087204864036) (lf 14161207443)) (node (lf 134702591025317) (lf 98966515908636) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215052822) (lf 8043744299713359953998) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 6272559592575707807752) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230805) (lf 1008908582051905594) (lf 846774591849726002) (lf 121506572230805)) (node (lf 94905178124558541550600218) (lf 963880277192015912) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869853) (lf 122606552645644) (lf 6241869853) (lf 6241869853)) (node (lf 1139548161054572732) (lf 1098953083654373384) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88255274414894044026257412) (lf 1008885487811166224) (lf 9002983988851651575868) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 138546787123244) (lf 1663171) (lf 1663171)) (node (lf 2007269) (lf 860285396503117862) (lf 2007269) (lf 2007269)) (node (lf 3195157) (lf 1098979471933243404) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 111057922768908) (lf 1138823)) (node (lf 1035927981531652258) (lf 8855446040869469945872) (lf 990899677409542212) (lf 1035927981531652258)) (node (lf 127008023109831) (lf 1135026961187029036) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175128777) (lf 846774592856358962) (lf 16175128777) (lf 16175128777))) (node (node (lf 13624270987) (lf 3318163) (lf 9002758795676143108132) (lf 13624270987)) (node (lf 102816485367955) (lf 963880277192015896) (lf 102816485367955) (lf 102816485367955)) (node (lf 100949364644900102929432590) (lf 1080973869248479296) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 111057922941002) (lf 16443662547) (lf 16443662547))) (node (node (lf 98966516703364) (lf 837759151358033948) (lf 7231970444888118886438) (lf 98966516703364)) (node (lf 101717107859607) (lf 136349911810076) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 138555109113976) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712114361) (lf 6936723444023752441864) (lf 16712114361) (lf 16712114361))) (node (node (lf 86441664369572614215221262) (lf 15033720928) (lf 9002983983354093436978) (lf 86441664369572614215221262)) (node (lf 68723570860085) (lf 1080987063388209192) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827035) (lf 14966161420) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 801730896981164044) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483200005) (lf 3277107) (lf 7453223277486374420500) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 327704) (lf 1098997064119713880) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 102266661453876) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943787) (lf 1004410481391730744) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3375473) (lf 801730900873592868) (lf 9731956871)) (node (lf 64325524299827) (lf 16107044888) (lf 64325524299827) (lf 64325524299827)) (node (lf 62128917192783) (lf 1117015860944044096) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905641320629) (lf 115455969452114) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 84628054252200188107210772) (lf 98960543219756) (lf 972868786225610790) (lf 84628054252200188107210772)) (node (lf 35737953558553) (lf 819754091852234792) (lf 35737953558553) (lf 35737953558553)) (node (lf 136354476007638) (lf 107764958093380) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846315739) (lf 828737103596027912) (lf 16846315739) (lf 16846315739))) (node (node (lf 1318945) (lf 963849490866044944) (lf 882806689282687032) (lf 1318945)) (node (lf 103916399665309) (lf 98960341893164) (lf 103916399665309) (lf 103916399665309)) (node (lf 843877) (lf 122605479264276) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 909818389160312844) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 9002812830075578630164) (lf 11208302727)) (node (lf 33538124849165) (lf 123151745122328) (lf 33538124849165) (lf 33538124849165)) (node (lf 129207314800843) (lf 136351522422836) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 122608163618876) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715081) (lf 3539321) (lf 7305793448880598712356) (lf 10805715081)) (node (lf 101716973740181) (lf 810733698323677212) (lf 101716973740181) (lf 101716973740181)) (node (lf 12470512451469747699730) (lf 8265105225299742343240) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147447) (lf 846751500762972168) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618171440365453450) (lf 12080930868) (lf 882798992701292586) (lf 8043618171440365453450)) (node (lf 136901614297269) (lf 1116992771199516712) (lf 136901614297269) (lf 136901614297269)) (node (lf 138003407855771) (lf 1004410478170505224) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 7969876220142187741192) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 352291) (lf 1134986279256391696) (lf 882808886426894396) (lf 352291)) (node (lf 35738222010401) (lf 102258876825644) (lf 35738222010401) (lf 35738222010401)) (node (lf 1990891) (lf 1004410480049553444) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 891810587452260364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760533807327459983364) (lf 3408207) (lf 972858889278717972) (lf 79791760533807327459983364)) (node (lf 8781505959233624260750) (lf 12214255640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241738765) (lf 136351656640566) (lf 6241738765) (lf 6241738765)) (node (lf 1657386792662171728) (lf 972885284470063172) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7748434236364146507923) (lf 10939105304) (lf 945846088949710884) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 102265050841116) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415303) (lf 8855446074954330406990) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259515480) (lf 8117233999950018412552) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 121508719763613) (lf 1335360) (lf 846774593728774194) (lf 121508719763613)) (node (lf 138001394393267) (lf 1135017065582231592) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369885) (lf 122608163454988) (lf 8389369885) (lf 8389369885)) (node (lf 1056879) (lf 9002983960264349253640) (lf 1056879) (lf 1056879))) (node (node (lf 1026919682161262724) (lf 7896107262643771342864) (lf 891820483728162884) (lf 1026919682161262724)) (node (lf 11953940559313576148996) (lf 981894675969933356) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 860290894061338662) (lf 16443547813) (lf 16443547813)) (node (lf 3375385) (lf 972880879511109644) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 107757508788236) (lf 155653)) (node (lf 30239321546759) (lf 8855364976076177129488) (lf 909834882237677636) (lf 30239321546759)) (node (lf 125357547602052) (lf 13825065004) (lf 125357547602052) (lf 125357547602052)) (node (lf 6912794663) (lf 945860936248999974) (lf 6912794663) (lf 6912794663))) (node (node (lf 110510650499207) (lf 3293523) (lf 972858890620960788) (lf 110510650499207)) (node (lf 16107552912) (lf 12482723864) (lf 16107552912) (lf 16107552912)) (node (lf 7315628113) (lf 113262180548666) (lf 7315628113) (lf 7315628113)) (node (lf 2105585) (lf 107759388057668) (lf 2105585) (lf 2105585))) (node (node (lf 10182836931263069331474) (lf 102265520603160) (lf 6789167522324991524902) (lf 10182836931263069331474)) (node (lf 9002839869819446395028) (lf 1008892084880932892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 131955757547606) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710125068344) (lf 6936714436824497684488) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 990895282853224602) (lf 138549404860480) (lf 882803390747803698) (lf 990895282853224602)) (node (lf 7010609527555859234970) (lf 1117005965339246632) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553499295962) (lf 122609103093772) (lf 138553499295962) (lf 138553499295962)) (node (lf 974959) (lf 765693303332175884) (lf 974959) (lf 974959)))) (node (node (node (lf 1597579) (lf 3162411) (lf 134148203872268) (lf 1597579)) (node (lf 22542605918217) (lf 927827290380009496) (lf 972888576092667978) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 1135043453861691436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712081609) (lf 105015306485810) (lf 16712081609) (lf 16712081609))) (node (node (lf 24740957921293) (lf 3514795) (lf 7305676355290286866468) (lf 24740957921293)) (node (lf 8929061901273753084066) (lf 1135017065582231576) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 999912930287337614) (lf 1080977167783411776) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315699) (lf 118753631862864) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 4496654376) (lf 882796791798988838) (lf 12282159251)) (node (lf 135801968320663) (lf 102258474057768) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426767385) (lf 9150593986731289870426) (lf 66526426767385) (lf 66526426767385)) (node (lf 16711884985) (lf 6936741458422261956616) (lf 16711884985) (lf 16711884985))) (node (node (lf 1826977) (lf 1117010366271782998) (lf 7453331383668640809016) (lf 1826977)) (node (lf 35738221977629) (lf 810743593928343596) (lf 35738221977629) (lf 35738221977629)) (node (lf 106389051217826615441096736) (lf 1004393986301149204) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1958111) (lf 909817289648668684) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221568645) (lf 3473719) (lf 6272640663966070390804) (lf 13221568645)) (node (lf 837765199679471754) (lf 138546786926616) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14564270279) (lf 1008905279020466228) (lf 14564270279) (lf 14564270279)) (node (lf 7584194667) (lf 1004418177973239864) (lf 7584194667) (lf 7584194667))) (node (node (lf 11745222791) (lf 3539313) (lf 7453313358275015016484) (lf 11745222791)) (node (lf 33538930286613) (lf 1117010363385823256) (lf 33538930286613) (lf 33538930286613)) (node (lf 5436416017) (lf 7896134315027861192776) (lf 5436416017) (lf 5436416017)) (node (lf 139104664461493) (lf 1099000919121363032) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6107144219) (lf 113260637044780) (lf 7231952432688632627242) (lf 6107144219)) (node (lf 35737953542185) (lf 963869282075574312) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398278219) (lf 1004384089891045384) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 7231970428395444469768) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 4362346521) (lf 79167790317584) (lf 909828287046959160) (lf 4362346521)) (node (lf 138551150198964) (lf 981883680853491756) (lf 138551150198964) (lf 138551150198964)) (node (lf 942187) (lf 81371108990996) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 828755793682972684) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355901063) (lf 3227973) (lf 846758099175309332) (lf 13355901063)) (node (lf 11068532865973856059428) (lf 819754091852234776) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1053955576127045770) (lf 8855446060660679245876) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194343) (lf 1099000917242314812) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 3441021) (lf 9002893903664964468772) (lf 5570207763)) (node (lf 99517816152213) (lf 963856087935975452) (lf 99517816152213) (lf 99517816152213)) (node (lf 981902380672499858) (lf 9298239987019668127816) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 945830694041518088) (lf 16712130743) (lf 16712130743))) (node (node (lf 51131384569877) (lf 900819991971561526) (lf 1098971775352274986) (lf 51131384569877)) (node (lf 16644513974) (lf 117653516058664) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956933029609626) (lf 1004418174752014344) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 7969885227341442498568) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1466531) (lf 927820693310373904) (lf 909830486070214716) (lf 1466531)) (node (lf 11806492703664705568800) (lf 109955995140140) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 122606553006116) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 846777889042399244) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548875) (lf 3178789) (lf 1098986069003108364) (lf 548875)) (node (lf 88858040197222780681601030) (lf 123154966773776) (lf 945863679390908484) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 15033172012) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892519) (lf 1098983323579875366) (lf 1892519) (lf 1892519))) (node (node (lf 109960357789828) (lf 3424599) (lf 6567788577942053109796) (lf 109960357789828)) (node (lf 32439284424723) (lf 117653516058648) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241689613) (lf 138550948364346) (lf 6241689613) (lf 6241689613)) (node (lf 7852679219) (lf 122608834707526) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516339626131) (lf 113260637044760) (lf 801731998506172454) (lf 99516339626131)) (node (lf 31339772796967) (lf 109961632350236) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 131956025983066) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130777) (lf 738665111048454152) (lf 16712130777) (lf 16712130777))) (node (node (lf 270359) (lf 13825065027) (lf 945853783786258482) (lf 270359)) (node (lf 9224227823600260169882) (lf 15033172008) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553499295900) (lf 118760074313740) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105595) (lf 909808493555515404) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3391789) (lf 1098997064119549964) (lf 872488965)) (node (lf 1333096278779019272) (lf 1134992876326060056) (lf 972892974139195472) (lf 1333096278779019272)) (node (lf 48933166964805) (lf 113261375242286) (lf 48933166964805) (lf 48933166964805)) (node (lf 136354878750920) (lf 97863783145522) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 80999653353768227677749252) (lf 3260771) (lf 7969759141945038684196) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 1008919572671741976) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 15033172032) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 7248535632) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429905047) (lf 13086752808) (lf 909818389563260966) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 360488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601495359512) (lf 105012488036360) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389615707) (lf 765686710691774472) (lf 8389615707) (lf 8389615707))) (node (node (lf 1826971) (lf 702640708586242064) (lf 846777892263657528) (lf 1826971)) (node (lf 68723839311901) (lf 900815587817930796) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345474265) (lf 1004406080929234964) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067577) (lf 90167201529868) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 882795696851320965) (lf 3178813) (lf 765693305882492948) (lf 882795696851320965)) (node (lf 8633913991695749628042) (lf 102258474057752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119310502109321) (lf 8265042163909842763828) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930605) (lf 122607895412792) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361882121) (lf 3342709) (lf 8117396144929766834212) (lf 44531361882121)) (node (lf 64325255864341) (lf 1117024657037197336) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192777) (lf 117661166649416) (lf 62128917192777) (lf 62128917192777)) (node (lf 1117027414004498612) (lf 134148204101727) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12550643867) (lf 123156241842220) (lf 9002839863767970807850) (lf 12550643867)) (node (lf 66524279119913) (lf 1135006070465789992) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439179) (lf 1004393985495842824) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889558125) (lf 8117414143935113560072) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6510092321) (lf 900799095143464976) (lf 1098979471933440056) (lf 6510092321)) (node (lf 532543) (lf 837769590141796396) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 860280998322323492) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281824) (lf 93463857414156) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 13745036271621) (lf 3162439) (lf 7453367392674450538516) (lf 13745036271621)) (node (lf 11142328850567594819598) (lf 12080021528) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241787979) (lf 12214337590) (lf 6241787979) (lf 6241787979)) (node (lf 16040943791) (lf 909834883244310596) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 3441023) (lf 909817290051633188) (lf 12013707411)) (node (lf 103916265447573) (lf 1134992876326191132) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 131955220676686) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1098953083653816328) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663780156267462668) (lf 102265520652346) (lf 828760195219259442) (lf 85837127663780156267462668)) (node (lf 33539064487963) (lf 138546787123240) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725987057755) (lf 1099000913752653832) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975708) (lf 945830694042075144) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88253503491431971867082756) (lf 98965710602256) (lf 1098981670956695612) (lf 88253503491431971867082756)) (node (lf 680003) (lf 123151745286188) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 122606553235492) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 972878680487821324) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 111056043720716) (lf 1204357)) (node (lf 100617059360903) (lf 8043744265628499492880) (lf 1098986069003206724) (lf 100617059360903)) (node (lf 127007486189767) (lf 1008923970718318636) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781927) (lf 105014769844266) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 3293529) (lf 747687703466000420) (lf 2885787659)) (node (lf 102816619602099) (lf 138546787123224) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523139655) (lf 13422362688) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 111057050402890) (lf 7718199347) (lf 7718199347))) (node (node (lf 98966516703378) (lf 136350381572120) (lf 7969822193439333613606) (lf 98966516703378)) (node (lf 101717107957927) (lf 119857237147676) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 138553498501216) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283609) (lf 738665112927502344) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 778267) (lf 14362001443) (lf 1098976173398556722) (lf 778267)) (node (lf 35738222026781) (lf 1008923970718318632) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 122610311200780) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 1098959680723648524) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 6567779561946705330196) (lf 1409392645)) (node (lf 58827026571307) (lf 4295295000) (lf 120953527566416) (lf 58827026571307)) (node (lf 48933166964745) (lf 819754092523339828) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742795) (lf 1099000916571226162) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301723143) (lf 3244397) (lf 6936777502612443775012) (lf 5301723143)) (node (lf 64325255864371) (lf 14362001432) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412361) (lf 1135024762163740736) (lf 53331750412361) (lf 53331750412361)) (node (lf 13724936101522781798452) (lf 134155384815696) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 48929945329673) (lf 123156241842216) (lf 972868784883367974) (lf 48929945329673)) (node (lf 31339772813353) (lf 136347495268392) (lf 31339772813353) (lf 31339772813353)) (node (lf 136904298930377) (lf 105015306608690) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980599019) (lf 801715507710803976) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564815) (lf 79169132363792) (lf 882806687403638840) (lf 1564815)) (node (lf 68723570745373) (lf 1116988373152940076) (lf 68723570745373) (lf 68723570745373)) (node (lf 9445746397716005191840) (lf 1004413777510744084) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034801) (lf 828753594659684364) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 801722102901522452) (lf 4765048839)) (node (lf 33538124898317) (lf 360472) (lf 33538124898317) (lf 33538124898317)) (node (lf 1663051) (lf 117659824472116) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1004411581171810364) (lf 1957999) (lf 1957999))) (node (node (lf 10035389081661512728584) (lf 3449251) (lf 7969840206738331500580) (lf 10035389081661512728584)) (node (lf 64324987297813) (lf 10469310492) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 136352864600136) (lf 1728595) (lf 1728595)) (node (lf 8121147507) (lf 765686706262343688) (lf 8121147507) (lf 8121147507))) (node (node (lf 12550627467) (lf 819754099167117364) (lf 846770195682263082) (lf 12550627467)) (node (lf 66524816023577) (lf 12214255656) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733373595) (lf 860290892048072712) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 7453367386077380771848) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 123156108116112) (lf 1008885487810969616) (lf 1098979471933669432) (lf 123156108116112)) (node (lf 1564859) (lf 963870381587218476) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 860290893927120932) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 828760191729549324) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926016521) (lf 3424585) (lf 891794095449096212) (lf 40134926016521)) (node (lf 11745419407) (lf 1135006070465789976) (lf 11745419407) (lf 11745419407)) (node (lf 7315480645) (lf 117659958689846) (lf 7315480645) (lf 7315480645)) (node (lf 8855513644349823500462) (lf 945863686705791044) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013756563) (lf 1008895936393117712) (lf 972867685371740196) (lf 12013756563)) (node (lf 134702591025301) (lf 9297969746852769595420) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 8265105228598277226574) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393785) (lf 6936642379230459625480) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121508719730843) (lf 1116994973108994106) (lf 7748479285549995622450) (lf 121508719730843)) (node (lf 94905178124557991190806554) (lf 1008916274136809512) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389402717) (lf 105014500835340) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609204125884) (lf 945830695786921992) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 98967120789636) (lf 1116971880478670864) (lf 990895279363031100) (lf 98967120789636)) (node (lf 1728707) (lf 927851479636181036) (lf 1728707) (lf 1728707)) (node (lf 1876165) (lf 1004400584578973734) (lf 1876165) (lf 1876165)) (node (lf 3277077) (lf 882808885621522444) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 115454224498700) (lf 1204359)) (node (lf 1035923583015338118) (lf 9150593946049359642640) (lf 1098986069003436100) (lf 1035923583015338118)) (node (lf 118211393151111) (lf 1080987063388209196) (lf 118211393151111) (lf 118211393151111)) (node (lf 16711999689) (lf 1004406082942500914) (lf 16711999689) (lf 16711999689))) (node (node (lf 11476885643) (lf 3408225) (lf 6567806592340562624548) (lf 11476885643)) (node (lf 133603213615283) (lf 981894675969933336) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405532717255) (lf 1117002666804314176) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 1099000918181838922) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 89620667170844) (lf 7305757421183091310630) (lf 1237015)) (node (lf 135802102669479) (lf 138548935098396) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882073) (lf 8265123247394833252438) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905641107641) (lf 747672310303211528) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319067) (lf 15033172035) (lf 990889781804892210) (lf 1319067)) (node (lf 33539064438813) (lf 1117015860944044072) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 134148203995148) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 828752495148040204) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630683653) (lf 3309875) (lf 738671708118220820) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 117653515862040) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48933703852041) (lf 9297996781644673400884) (lf 48933703852041) (lf 48933703852041)) (node (lf 16846250187) (lf 1004411580903374904) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 3408241) (lf 9002812838871671652388) (lf 11745239183)) (node (lf 29140480991253) (lf 16643981336) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412305) (lf 1135030259721961536) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664576181) (lf 1099000918718709842) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84628054252196339615170568) (lf 100066497314860) (lf 1098969576329019430) (lf 84628054252196339615170568)) (node (lf 66524816023607) (lf 98960341893160) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354006221000) (lf 115461539487826) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846315707) (lf 7969822176946659196936) (lf 16846315707) (lf 16846315707))) (node (node (lf 2214830105) (lf 1008885487810838544) (lf 891813886658396216) (lf 2214830105)) (node (lf 139100906021045) (lf 900818886352863276) (lf 139100906021045) (lf 139100906021045)) (node (lf 876645) (lf 1004418175557320724) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 91264834125836) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 6936804515414115024916) (lf 13355786375)) (node (lf 59927477723173) (lf 131948911886360) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410416439435) (lf 138550545711156) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 1004418178241675324) (lf 7584210991) (lf 7584210991))) (node (node (lf 87970662170760) (lf 3187075) (lf 7453367401470543560740) (lf 87970662170760)) (node (lf 134702591025331) (lf 837755296490553372) (lf 134702591025331) (lf 134702591025331)) (node (lf 12470512453668770955282) (lf 8855401035659521736776) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986667575) (lf 882780298318807048) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 1008905283517022260) (lf 891806191956049962) (lf 1286173)) (node (lf 12416630964) (lf 12482723880) (lf 12416630964) (lf 12416630964)) (node (lf 138003407790235) (lf 891787499385962504) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792886373586534460) (lf 8117450172732132589576) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 417827) (lf 810727101253910544) (lf 7969876248729490063420) (lf 417827)) (node (lf 11806208975238779568160) (lf 900822184887795756) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925283) (lf 1004411579561197604) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 97861903990796) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605864921497911300) (lf 3440975) (lf 990873288056635412) (lf 79791760605864921497911300)) (node (lf 16174669969) (lf 963870381587218456) (lf 16174669969) (lf 16174669969)) (node (lf 7315480589) (lf 900822184887844922) (lf 7315480589) (lf 7315480589)) (node (lf 13577380161132323242064) (lf 972885278027612228) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1220629) (lf 13086588952) (lf 972867686713983012) (lf 1220629)) (node (lf 134702322458773) (lf 8264979100320919928860) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 9150593980134220103758) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710259515448) (lf 666607518889443336) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121508719730837) (lf 117658683621440) (lf 9002857882564526833714) (lf 121508719730837)) (node (lf 103916399583387) (lf 13825065000) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218715) (lf 107764957872140) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056863) (lf 990866692060708872) (lf 1056863) (lf 1056863))) (node (node (lf 1026919682161262724) (lf 8265042144118633463824) (lf 7748524331441874059332) (lf 1026919682161262724)) (node (lf 125357748953282) (lf 1008916274136809516) (lf 125357748953282) (lf 125357748953282)) (node (lf 15369543845) (lf 1004406082137194534) (lf 15369543845) (lf 15369543845)) (node (lf 3424537) (lf 990895278289027084) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 972885277557686284) (lf 286725)) (node (lf 56628540153895) (lf 9150512881256066826256) (lf 7969903274725300846660) (lf 56628540153895)) (node (lf 1630279) (lf 1008919572671741996) (lf 1630279) (lf 1630279)) (node (lf 1958119) (lf 972882534013272102) (lf 1958119) (lf 1958119))) (node (node (lf 110510650499205) (lf 3342675) (lf 9002983966861419020308) (lf 110510650499205)) (node (lf 1966224) (lf 109955995140120) (lf 1966224) (lf 1966224)) (node (lf 6241787917) (lf 117660227125306) (lf 6241787917) (lf 6241787917)) (node (lf 1990771) (lf 122608700719172) (lf 1990771) (lf 1990771))) (node (node (lf 10182836929063844724740) (lf 10939269144) (lf 765703201487142950) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 1116978477548437532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 136353804124246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130805) (lf 7231862342004387381256) (lf 16712130805) (lf 16712130805))) (node (node (lf 990895282651873428) (lf 963880282359513160) (lf 891810588123512882) (lf 990895282651873428)) (node (lf 9224227824150620029098) (lf 1135020364117164072) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123160135155868) (lf 12818448396) (lf 123160135155868) (lf 123160135155868)) (node (lf 974943) (lf 828743699054886924) (lf 974943) (lf 974943)))) (node (node (node (lf 1335443) (lf 3195179) (lf 115455969345548) (lf 1335443)) (node (lf 31338833174537) (lf 10469212184) (lf 111057922818122) (lf 31338833174537)) (node (lf 8486466157489704943750) (lf 102266258800686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664420122824) (lf 1004418177570586674) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1946296333) (lf 3539297) (lf 7453250307880231714852) (lf 1946296333)) (node (lf 8929043885775664726162) (lf 13825064984) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978770998050958) (lf 1117005965339246656) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16309182643) (lf 122610042732624) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642899) (lf 98966985670696) (lf 7969876236634862157862) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 4295327784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449987498056) (lf 9150666047623862812768) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9445854497302812229816) (lf 7231889363602151653384) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1269911) (lf 1080987066810892384) (lf 846777890384609336) (lf 1269911)) (node (lf 68723839311925) (lf 819750793317302316) (lf 68723839311925) (lf 68723839311925)) (node (lf 106390194929471084095537184) (lf 1004396185324437524) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 90165322481676) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 7453232284685629177876) (lf 11074183301)) (node (lf 1053944579064422562) (lf 95660598984728) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 119310502125705) (lf 1080962874132135988) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722712109) (lf 972882535221231672) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13892706439) (lf 3178869) (lf 828752496758816804) (lf 13892706439)) (node (lf 64325524332597) (lf 1008926169741606936) (lf 64325524332597) (lf 64325524332597)) (node (lf 7584096337) (lf 8043708267617806041160) (lf 7584096337) (lf 7584096337)) (node (lf 1135043461982863588) (lf 120953527591004) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107389979) (lf 1335340) (lf 828755795293700138) (lf 6107389979)) (node (lf 35737953542169) (lf 981883680853491752) (lf 35737953542169) (lf 35737953542169)) (node (lf 104575551798932480008470554) (lf 860277697908342792) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2072701) (lf 7305757404690416893960) (lf 2072701) (lf 2072701))) (node (node (lf 6509830169) (lf 810727101253877776) (lf 972878680488017976) (lf 6509830169)) (node (lf 138551150198940) (lf 1008905279020367916) (lf 138551150198940) (lf 138551150198940)) (node (lf 106994141370981130044981282) (lf 1099000914557960212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 846770192460890124) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 7969840197942238478356) (lf 13356032135)) (node (lf 11068532865973856010252) (lf 98960341893144) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1053962173196812426) (lf 9298167918430513791028) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194319) (lf 891820484734795844) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570453523) (lf 3539325) (lf 891802891542118436) (lf 5570453523)) (node (lf 134702322573477) (lf 981870486713892892) (lf 134702322573477) (lf 134702322573477)) (node (lf 1089988771729391762) (lf 117661569302606) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 972852292208394248) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569869) (lf 963870386754863158) (lf 6936804531906789441586) (lf 51131384569869)) (node (lf 16644513972) (lf 123151745286184) (lf 16644513972) (lf 16644513972)) (node (lf 9224371956382669815962) (lf 972852292678778888) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719037) (lf 891787500258377736) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1351717) (lf 9664036880) (lf 972880879511273532) (lf 1351717)) (node (lf 565315) (lf 113254932676652) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1004418176631062564) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 882806686598234124) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 108857020432396) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 131951059927056) (lf 972885277557784644) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 16107044908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 1099000915765919782) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960827576454) (lf 3539287) (lf 6789149506826970382372) (lf 109960827576454)) (node (lf 92484965266054652776169490) (lf 123151745286168) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7315431437) (lf 9298140900131284402234) (lf 7315431437) (lf 7315431437)) (node (lf 7986896947) (lf 972886377539240006) (lf 7986896947) (lf 7986896947))) (node (node (lf 99516339626117) (lf 117658683621400) (lf 6936804525309719674918) (lf 99516339626117)) (node (lf 30239992635415) (lf 113260167282716) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 136354072559706) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130745) (lf 7748371176069194350600) (lf 16712130745) (lf 16712130745))) (node (node (lf 270351) (lf 963883580894396494) (lf 972875381953134642) (lf 270351)) (node (lf 1548349) (lf 16107044904) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 118753631862796) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 81369229328396) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 120953527566348) (lf 1409359877)) (node (lf 1333096278779002888) (lf 2953117720) (lf 990910671452045392) (lf 1333096278779002888)) (node (lf 40136939708425) (lf 123156980039726) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549855944) (lf 105015306715186) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 1171471) (lf 3309923) (lf 765702103854563364) (lf 1171471)) (node (lf 33538930286643) (lf 1080977167783411736) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510223439) (lf 16107044928) (lf 6510223439) (lf 6510223439)) (node (lf 112434676557187077582389300) (lf 14966161488) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 963870385950048390) (lf 109962102112296) (lf 7969903258232626429990) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 117653515894824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 12818571276) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389615675) (lf 6936777487219280986120) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237135) (lf 79167521751056) (lf 9002857885863061717048) (lf 1237135)) (node (lf 33538661785629) (lf 11677319212) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890961569) (lf 882810540257738772) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658067569) (lf 1098968476816801804) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1105927) (lf 3326269) (lf 765693307761541140) (lf 1105927)) (node (lf 33538124898341) (lf 4295327768) (lf 33538124898341) (lf 33538124898341)) (node (lf 13490495625) (lf 9298059832039456702516) (lf 13490495625) (lf 13490495625)) (node (lf 7584194605) (lf 1099000916973879352) (lf 7584194605) (lf 7584194605))) (node (node (lf 82209907356971112272592904) (lf 3252619) (lf 828752498637864996) (lf 82209907356971112272592904)) (node (lf 33538661720085) (lf 1135039055815114776) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750363153) (lf 119860189937736) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135041812513980596) (lf 666607512983797768) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14698127515) (lf 123158389325868) (lf 7231970447087142141994) (lf 14698127515)) (node (lf 66524279119897) (lf 100059853537320) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003542139091) (lf 1004400582565707784) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366109) (lf 846751503984590856) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805813393) (lf 927820693310341136) (lf 8117540271112959230008) (lf 10805813393)) (node (lf 516155) (lf 100059853537324) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 1004400584444756004) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 972870983906312204) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666164741) (lf 3260743) (lf 882786896194338836) (lf 22541666164741)) (node (lf 11745452199) (lf 963869282075574296) (lf 11745452199) (lf 11745452199)) (node (lf 7315529803) (lf 1008906378532094006) (lf 7315529803) (lf 7315529803)) (node (lf 16040911055) (lf 107757508788287) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 3539327) (lf 7748542328248197529636) (lf 14161191059)) (node (lf 134702859493557) (lf 6862999529118679597084) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106587207) (lf 136353267253326) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 6051198663690790535176) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736230924) (lf 927843788759089210) (lf 9002839868166017318962) (lf 85837127663781805736230924)) (node (lf 67624059232299) (lf 927851479636181032) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555816989) (lf 81370235961356) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975676) (lf 972852292208951304) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88255274378863047984037892) (lf 927820693310537744) (lf 8117540273311982485564) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 131948912050220) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1099000915631702052) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 990893079265738764) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 972888576092618764) (lf 1335429)) (node (lf 127005875364007) (lf 8265105194513416765456) (lf 8117540277710028996676) (lf 127005875364007)) (node (lf 113812943986823) (lf 1117010363385823276) (lf 113812943986823) (lf 113812943986823)) (node (lf 15503777959) (lf 1004403883919212594) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033271307) (lf 3391835) (lf 7969741127546529169444) (lf 5033271307)) (node (lf 100617462112403) (lf 927851479636181016) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535523106831) (lf 963880277192015936) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577896691) (lf 122609103142986) (lf 16577896691) (lf 16577896691))) (node (node (lf 98966046916740) (lf 136352529055768) (lf 8117396146029278461990) (lf 98966046916740)) (node (lf 101717107957911) (lf 123155772080156) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348761) (lf 136355548954736) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956283577) (lf 9002749773083725561864) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 188431) (lf 14362632278) (lf 945853785531105330) (lf 188431)) (node (lf 68723839311931) (lf 1135024762163740712) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 12818677772) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 747687700647411724) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483134469) (lf 3162419) (lf 6789140490831622602772) (lf 2483134469)) (node (lf 58827831894059) (lf 109955994943512) (lf 134148204101712) (lf 58827831894059)) (node (lf 48933703852101) (lf 8264961099116549947444) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742763) (lf 1004406083345154104) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301985295) (lf 3342701) (lf 801730898994544676) (lf 5301985295)) (node (lf 33538661834789) (lf 14630469656) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843434569) (lf 1008926169741606976) (lf 62127843434569) (lf 62127843434569)) (node (lf 13724936103172250566708) (lf 972892974609006674) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 48932092846101) (lf 136352529055784) (lf 91266713518118) (lf 48932092846101)) (node (lf 31339772813337) (lf 138546786959400) (lf 31339772813337) (lf 31339772813337)) (node (lf 1117015867454570696) (lf 105015709261880) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980599003) (lf 6936804508817045258248) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826959) (lf 927820693310210064) (lf 7969876246530466807864) (lf 1826959)) (node (lf 95509714830349899919687708) (lf 819754091852234796) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1153045214564941984) (lf 105013293219860) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034785) (lf 846767993437601804) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 7969795161945964691476) (lf 9597689991)) (node (lf 59927477723179) (lf 117653515894808) (lf 59927477723179) (lf 59927477723179)) (node (lf 6107553867) (lf 123157382692916) (lf 6107553867) (lf 6107553867)) (node (lf 7584211051) (lf 105015977574460) (lf 7584211051) (lf 7584211051))) (node (node (lf 10035389081661512712200) (lf 3473785) (lf 846766897147379748) (lf 10035389081661512712200)) (node (lf 103916265447603) (lf 1116978477548240924) (lf 103916265447603) (lf 103916265447603)) (node (lf 12470512453668972421186) (lf 138551887888456) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147495) (lf 801715503818178568) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111115) (lf 98966985769012) (lf 7305793452179133595690) (lf 14698111115)) (node (lf 66524279021593) (lf 1008906378532012072) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003407855819) (lf 1004406080123928584) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 882780299124572168) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 303139) (lf 1080943082922639376) (lf 7305793462074738245692) (lf 303139)) (node (lf 1564855) (lf 1008906378532012076) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 1004406082002976804) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 846774590507466764) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134926082057) (lf 3490125) (lf 891794097328144404) (lf 40134926082057)) (node (lf 16040452263) (lf 100059853537304) (lf 16040452263) (lf 16040452263)) (node (lf 5033730061) (lf 123157516910646) (lf 5033730061) (lf 5033730061)) (node (lf 1974385) (lf 945863680263340100) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 10939072536) (lf 90167201890340) (lf 14161240211)) (node (lf 103915996881045) (lf 837755296893321244) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415315) (lf 9150548944137946316878) (lf 135804250415315) (lf 135804250415315)) (node (lf 70926621122617) (lf 666607517010395144) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 103914654638229) (lf 1135009371618508858) (lf 7969840214434912895026) (lf 103914654638229)) (node (lf 103916399648939) (lf 1080973869248479272) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321693) (lf 122607492284428) (lf 6510321693) (lf 6510321693)) (node (lf 1056891) (lf 8117540244724680163336) (lf 1056891) (lf 1056891))) (node (node (lf 125356406513826) (lf 7600959357463881646096) (lf 1098981670956924988) (lf 125356406513826)) (node (lf 1613893) (lf 13422362668) (lf 1613893) (lf 1613893)) (node (lf 1876133) (lf 860288695038050342) (lf 1876133) (lf 1876133)) (node (lf 3293461) (lf 909830483788398604) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 118753162035212) (lf 1335431)) (node (lf 1035927981061849222) (lf 85764591550488) (lf 972886377069412422) (lf 1035927981061849222)) (node (lf 8486466157489772093634) (lf 1117015860944044076) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712081637) (lf 882810542271004722) (lf 16712081637) (lf 16712081637))) (node (node (lf 13624369291) (lf 3440993) (lf 6789167521225479897124) (lf 13624369291)) (node (lf 102816619585683) (lf 1008916274136809496) (lf 102816619585683) (lf 102816619585683)) (node (lf 113813078204559) (lf 1135017065582231616) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 115455096930384) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691192343) (lf 10940022812) (lf 846767994779959334) (lf 3691192343)) (node (lf 135802102669463) (lf 95660598984744) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769417) (lf 8855446079352376918102) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018073) (lf 7969741112153366380552) (lf 17249018073) (lf 17249018073))) (node (node (lf 1319063) (lf 15033983072) (lf 1098976173398786098) (lf 1319063)) (node (lf 68723570860077) (lf 1135030259721961512) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 134155384815628) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 846766893925957644) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630814725) (lf 3326259) (lf 7969732111551181389844) (lf 4630814725)) (node (lf 102816082649227) (lf 123151745089560) (lf 102816082649227) (lf 102816082649227)) (node (lf 12101460473106039095304) (lf 900818886352961588) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16846250155) (lf 1004413779926663224) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 3457393) (lf 6936804524210208047140) (lf 13892722831)) (node (lf 64324987412517) (lf 16912449560) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434513) (lf 1117024657037197376) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028069) (lf 118760074477656) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 84628054252200188107210760) (lf 100060054863916) (lf 6789203553321033809962) (lf 84628054252200188107210760)) (node (lf 31339772715033) (lf 900818886352863272) (lf 31339772715033) (lf 31339772715033)) (node (lf 1117015867454570696) (lf 118760074371160) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846250203) (lf 8117396129536604045320) (lf 16846250203) (lf 16846250203))) (node (node (lf 4362346525) (lf 1116971880478343184) (lf 7969885253729721565240) (lf 4362346525)) (node (lf 139100906021021) (lf 927840484519739436) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 972858889748545556) (lf 942181) (lf 942181)) (node (lf 8657838145) (lf 972868784883023884) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 828743700665794580) (lf 11208351879)) (node (lf 59926403915789) (lf 136347495268376) (lf 59926403915789) (lf 59926403915789)) (node (lf 129206509461643) (lf 8265105214304626065460) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449927759) (lf 1004421476776607804) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 3219847) (lf 882795692287361060) (lf 1204243)) (node (lf 103915996995749) (lf 85766202294300) (lf 103915996995749) (lf 103915996995749)) (node (lf 133605361377491) (lf 9150548940839411433544) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 891787497707765768) (lf 16712130803) (lf 16712130803))) (node (node (lf 51129237069845) (lf 1008905279020490804) (lf 972870983906623530) (lf 51129237069845)) (node (lf 136351858475188) (lf 109955995140136) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029675210) (lf 1004411577682149384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 882780301003620360) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1351843) (lf 837748699420786704) (lf 882808888305942588) (lf 1351843)) (node (lf 11806492703664705601592) (lf 12482723884) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990851) (lf 1004413778584485924) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 945853783786012684) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869319544422404) (lf 3539279) (lf 81371108868116) (lf 79791760605869319544422404)) (node (lf 1425552) (lf 1008906378532012056) (lf 1425552) (lf 1425552)) (node (lf 6241787973) (lf 12482773050) (lf 6241787973) (lf 6241787973)) (node (lf 1657395039200723024) (lf 1004421477313478724) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 29139004497941) (lf 98966985670680) (lf 9002983975657512042532) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 9297996768450533867548) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 9150666037728258162766) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 6272631650169745866760) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 846764701413228692) (lf 123156241842240) (lf 7305793456577180106802) (lf 846764701413228692)) (node (lf 138001394393259) (lf 981897974504865832) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890977949) (lf 107758515421196) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007735) (lf 9003001974662858768392) (lf 1007735) (lf 1007735))) (node (node (lf 1368103) (lf 9298059812248247402512) (lf 7969885260326791331908) (lf 1368103)) (node (lf 109964384813188) (lf 1080973869248479276) (lf 109964384813188) (lf 109964384813188)) (node (lf 1892455) (lf 882810541465698342) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 103361341259788) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 990899676335603724) (lf 155655)) (node (lf 30239724199943) (lf 117657408552976) (lf 8117477227315245695044) (lf 30239724199943)) (node (lf 47834058006599) (lf 1117005965339246636) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023655) (lf 990896932522786854) (lf 2023655) (lf 2023655))) (node (node (lf 79174032212100) (lf 3359063) (lf 1098959680724369428) (lf 79174032212100)) (node (lf 1466419) (lf 113254932676632) (lf 1466419) (lf 1466419)) (node (lf 7315529741) (lf 123157785346106) (lf 7315529741) (lf 7315529741)) (node (lf 8255348851) (lf 1098986074036666436) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182836931262867980292) (lf 13086752792) (lf 765703203366191142) (lf 10182836931262867980292)) (node (lf 9002857885867424645268) (lf 1134992876326354972) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 138552827412566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554777) (lf 7305649318299359805448) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 990895282853224596) (lf 1008916278633300040) (lf 891810590002561074) (lf 990895282853224596)) (node (lf 9224227824150620029082) (lf 14362001448) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232520860) (lf 6375997452) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 909407) (lf 846758097832804364) (lf 909407) (lf 909407)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 990910671452045324) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 1008892084880637976) (lf 972888577434910794) (lf 31338833158153)) (node (lf 1646665) (lf 11677466670) (lf 1646665) (lf 1646665)) (node (lf 136355549855972) (lf 972875382422962226) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 3020038157) (lf 3162467) (lf 765702101975515172) (lf 3020038157)) (node (lf 8929061900174174208146) (lf 963883575726948376) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1071978770998018190) (lf 14362001472) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9224480056519836713138) (lf 120952655151184) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 100066497314856) (lf 882796793678037030) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 109955994976296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438467608) (lf 9298240000213807661152) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056315) (lf 765686708812726280) (lf 2056315) (lf 2056315))) (node (node (lf 1269903) (lf 1117015863829921888) (lf 7748479288848530505784) (lf 1269903)) (node (lf 35738221912093) (lf 837765192095219756) (lf 35738221912093) (lf 35738221912093)) (node (lf 106390194929471084095471648) (lf 1004400583371014164) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 945846087204503564) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 747678907372978196) (lf 13221666949)) (node (lf 1053937981793255562) (lf 98959536521240) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13490512009) (lf 1135006070465888308) (lf 13490512009) (lf 13490512009)) (node (lf 62129722662957) (lf 1004421476508172344) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13892968591) (lf 3277173) (lf 7748461263454904713252) (lf 13892968591)) (node (lf 31339638464533) (lf 1080987063388209176) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223377) (lf 8265069196502723313736) (lf 6510223377) (lf 6510223377)) (node (lf 9298276040563618513076) (lf 122610311331932) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537361555) (lf 1597484) (lf 7969822195638356869162) (lf 10537361555)) (node (lf 66524816023605) (lf 1008905279020367912) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608357357961242) (lf 1004392885984198664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 846751502105542664) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 4362346513) (lf 819734300642836496) (lf 990893079265935416) (lf 4362346513)) (node (lf 138551150149788) (lf 1080962874132037676) (lf 138551150149788) (lf 138551150149788)) (node (lf 1892581) (lf 860278799299035172) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 882798990016725004) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 846758101054357524) (lf 7305658333200028598407)) (node (lf 1433647) (lf 900818886352863256) (lf 1433647) (lf 1433647)) (node (lf 8634058124478159274122) (lf 102266795671606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 1004411581708681284) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 3359103) (lf 7969885242734605287460) (lf 10134659219)) (node (lf 134702322573461) (lf 1008892084880769052) (lf 134702322573461) (lf 134702322573461)) (node (lf 1089990970752647314) (lf 119860592590926) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 990866690986311688) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736280084) (lf 1008906383028650038) (lf 828760193340211250) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 131948912050216) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1004421473286946824) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 909801896888844296) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 29140078370853) (lf 1008885487811002384) (lf 990895278289190972) (lf 29140078370853)) (node (lf 581699) (lf 524332) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1004421475165995044) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 909828284765110284) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 972886377069330444) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 136349106503696) (lf 990899676335702084) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 16643981356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 882810541734133802) (lf 16040911015) (lf 16040911015))) (node (node (lf 109960827576452) (lf 3178841) (lf 6936723459416915230756) (lf 109960827576452)) (node (lf 92487031301390908245950482) (lf 131948912050200) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7315628045) (lf 9298167921729048674362) (lf 7315628045) (lf 7315628045)) (node (lf 8255332435) (lf 1004421477447696454) (lf 8255332435) (lf 8255332435))) (node (node (lf 810733704834072708) (lf 117660831105048) (lf 7231952430489609371686) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 9150512887853136592924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 131956428636256) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 7969732104954111623176) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 778273) (lf 1008919577168183374) (lf 990889780731052082) (lf 778273)) (node (lf 35738222026805) (lf 16643981352) (lf 35738222026805) (lf 35738222026805)) (node (lf 794719) (lf 122610042732556) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 972858889278226444) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 134148204101644) (lf 2483101701)) (node (lf 1400875) (lf 98959536488472) (lf 118754504278096) (lf 1400875)) (node (lf 48933703852103) (lf 131953073193006) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355549839560) (lf 97863783407666) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 5301739535) (lf 3342691) (lf 9002776810074652622884) (lf 5301739535)) (node (lf 31339638579237) (lf 1117005965339246616) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965263) (lf 16643981376) (lf 7583965263) (lf 7583965263)) (node (lf 13724936103172250681396) (lf 134153237332048) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 18143619751945) (lf 1335336) (lf 909818391442309158) (lf 18143619751945)) (node (lf 1515577) (lf 123151745122344) (lf 1515577) (lf 1515577)) (node (lf 136904298930391) (lf 105014501302310) (lf 136904298930391) (lf 136904298930391)) (node (lf 8255135803) (lf 801715505831755784) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564823) (lf 79167790186512) (lf 7305793459875714990136) (lf 1564823)) (node (lf 68723570810925) (lf 963865983540641836) (lf 68723570810925) (lf 68723570810925)) (node (lf 1153045214564942040) (lf 1004410478975811604) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658067553) (lf 765703198936973324) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 6789203541226405904404) (lf 2617319431)) (node (lf 24741897609229) (lf 109955994976280) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270217) (lf 113261777895476) (lf 14564270217) (lf 14564270217)) (node (lf 8389500973) (lf 882810542942093372) (lf 8389500973) (lf 8389500973))) (node (node (lf 10035389073414974177288) (lf 3375481) (lf 9002839860469435924516) (lf 10035389073414974177288)) (node (lf 64325524299813) (lf 85766202261532) (lf 64325524299813) (lf 64325524299813)) (node (lf 62127843385361) (lf 123158724870216) (lf 62127843385361) (lf 62127843385361)) (node (lf 1135043461982748852) (lf 738665108095467528) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12550627475) (lf 131952334995500) (lf 846770193803214890) (lf 12550627475)) (node (lf 35737953443865) (lf 900819985864507432) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733439131) (lf 860288693024784392) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366077) (lf 9002857859474782650376) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15100813469) (lf 9664004112) (lf 972878681830260792) (lf 15100813469)) (node (lf 516151) (lf 900819985864507436) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 860288694903832612) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 93465736462348) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541666230281) (lf 3293511) (lf 7969876226739257507860) (lf 22541666230281)) (node (lf 11745452175) (lf 1008905279020367896) (lf 11745452175) (lf 11745452175)) (node (lf 5436432397) (lf 1116992771199598646) (lf 5436432397) (lf 5436432397)) (node (lf 16040911023) (lf 107758515519556) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 10939924496) (lf 909817291930681380) (lf 12013723795)) (node (lf 101716973625493) (lf 810733699129049116) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 138552290541646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150697582724241866934) (lf 6124985639985762959368) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914386186389) (lf 963872585778118714) (lf 7305757427780161077298) (lf 103914386186389)) (node (lf 32439015923739) (lf 13422362664) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369947) (lf 105014366601228) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606779068) (lf 74774039101448) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 88255274414891845003001860) (lf 9664200720) (lf 972880880853516348) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 136347495432236) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 860280998456541222) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 101162317971468) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 990902974870536204) (lf 1597573)) (node (lf 819750800901554310) (lf 9150548910053085855760) (lf 972885278900027460) (lf 819750800901554310)) (node (lf 127008023060679) (lf 1135024762163740716) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712081639) (lf 846774590708875314) (lf 16712081639) (lf 16712081639))) (node (node (lf 11476787339) (lf 3490139) (lf 747687705345048612) (lf 11476787339)) (node (lf 133602945179827) (lf 13422362648) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929465358) (lf 1008916274136809536) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 1004421477716131914) (lf 16846332147) (lf 16846332147))) (node (node (lf 810733704834072708) (lf 89620667007004) (lf 828753598149492774) (lf 810733704834072708)) (node (lf 135802102669491) (lf 131951865233436) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426882121) (lf 138554572243056) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712114393) (lf 6272640657369000624136) (lf 16712114393) (lf 16712114393))) (node (node (lf 778263) (lf 14362001475) (lf 972875383295377458) (lf 778263)) (node (lf 33539064504365) (lf 1008926169741606952) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843423) (lf 7248535564) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 765702099425329164) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630618117) (lf 3227955) (lf 6936714443421567451156) (lf 4630618117)) (node (lf 90068884532267570048622626) (lf 113254932480024) (lf 990910672525819992) (lf 90068884532267570048622626)) (node (lf 44535120437257) (lf 837768491032854580) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 882810542673657912) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3285391) (lf 7969795170742057713700) (lf 9731956875)) (node (lf 33538661834773) (lf 15033171992) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523123217) (lf 1080987063388209216) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104933028083) (lf 1004421478253002834) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 48932092846089) (lf 95662008287276) (lf 1098969576328790054) (lf 48932092846089)) (node (lf 35737953558569) (lf 11677319208) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159866687688) (lf 105015977697340) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980598971) (lf 7231952413996934955016) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627507527822) (lf 9663873040) (lf 8117450199120411656248) (lf 8191210140627507527822)) (node (lf 95509714816837451367415836) (lf 837768490630152236) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1153045214564909216) (lf 81370236452884) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658034753) (lf 882796790993436684) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 801722104780570644) (lf 10134560903)) (node (lf 59926403964941) (lf 119852807585816) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033081278475) (lf 131953475846196) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211047) (lf 103360469008444) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956873) (lf 3506553) (lf 9002857874867945439268) (lf 9731956873)) (node (lf 101716973740197) (lf 1134992876326158364) (lf 101716973740197) (lf 101716973740197)) (node (lf 12470404365078690807826) (lf 8043744296414825070664) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147479) (lf 828737101985054728) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 927840490224205876) (lf 882798990822244394) (lf 14698373275)) (node (lf 94300641436780481642561560) (lf 1080963973643681832) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 120410684874907) (lf 882780300131205128) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 7748515291257270468616) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 319523) (lf 1116971880478474256) (lf 7453367414664683094076) (lf 319523)) (node (lf 1564847) (lf 1116992771199516716) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 882810541331480612) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 882803388063301644) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79790579942186610048679940) (lf 3359055) (lf 909808495837659156) (lf 79790579942186610048679940)) (node (lf 131403384971407) (lf 900819985864507416) (lf 131403384971407) (lf 131403384971407)) (node (lf 7315628107) (lf 131953610063926) (lf 7315628107) (lf 7315628107)) (node (lf 1657395039200723052) (lf 1004418178778546244) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14161436819) (lf 13086556184) (lf 1098968476817162276) (lf 14161436819)) (node (lf 134702859460773) (lf 7379535384781250838556) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748119) (lf 9150566958536455831630) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528305946681) (lf 7969660047360073564168) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121506840682645) (lf 113260637044800) (lf 8117414167024857743410) (lf 121506840682645)) (node (lf 103916399648923) (lf 1117002666804314152) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057693) (lf 122607894986764) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 972852293551194120) (lf 1056887) (lf 1056887))) (node (node (lf 125355399856260) (lf 109960827043856) (lf 7453376426261984362564) (lf 125355399856260)) (node (lf 6778593349) (lf 963880277192015916) (lf 6778593349) (lf 6778593349)) (node (lf 16443547845) (lf 1004403883113906214) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 103359462211596) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204363) (lf 3424553) (lf 120952453726220) (lf 1204363)) (node (lf 8486322024707295297670) (lf 85764859985944) (lf 108858899562566) (lf 8486322024707295297670)) (node (lf 7896134315035445444742) (lf 1135030259721961516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175112393) (lf 1004410480989077554) (lf 16175112393) (lf 16175112393))) (node (node (lf 13624500363) (lf 3473761) (lf 6936741473815424745508) (lf 13624500363)) (node (lf 133603213631667) (lf 1080973869248479256) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532717199) (lf 13825065024) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 122609640030288) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838675991) (lf 1134996726765027356) (lf 7969840207837843128358) (lf 5838675991)) (node (lf 100617327796375) (lf 98959536521256) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 9150593984532266614870) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018041) (lf 747672312182259720) (lf 17249018041) (lf 17249018041))) (node (node (lf 1319055) (lf 16107462768) (lf 7231970454783723536440) (lf 1319055)) (node (lf 68723570860061) (lf 1117024657037197352) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 1004392886789505044) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 882795691481792524) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 738671709997269012) (lf 10000343173)) (node (lf 129205167055019) (lf 131948911853592) (lf 129205167055019) (lf 129205167055019)) (node (lf 119310502125765) (lf 12080119860) (lf 119310502125765) (lf 119310502125765)) (node (lf 15772246187) (lf 105015709139000) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3482023) (lf 7231952429390097743908) (lf 11745222795)) (node (lf 64324987412501) (lf 1008923970718318616) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223433) (lf 1135039055815114816) (lf 6510223433) (lf 6510223433)) (node (lf 139104933028021) (lf 118754504335448) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054252200188107194376) (lf 102265520603180) (lf 801734197529428010) (lf 84628054252200188107194376)) (node (lf 66524279136297) (lf 927840484519739432) (lf 66524279136297) (lf 66524279136297)) (node (lf 136354476007624) (lf 12818677855) (lf 136354476007624) (lf 136354476007624)) (node (lf 16846250171) (lf 828737105475076104) (lf 16846250171) (lf 16846250171))) (node (node (lf 6509830173) (lf 702640709391581200) (lf 891813888537444408) (lf 6509830173)) (node (lf 139100905971869) (lf 12080021548) (lf 139100905971869) (lf 139100905971869)) (node (lf 876647) (lf 1004421474092253204) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 91266713174028) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 8117396136133673811988) (lf 13355835527)) (node (lf 59927477723149) (lf 138546786959384) (lf 59927477723149) (lf 59927477723149)) (node (lf 1053962173398212802) (lf 8855401024664405458996) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449731119) (lf 105015977803836) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111379) (lf 3391869) (lf 7969876235535350530084) (lf 1812111379)) (node (lf 103915996995733) (lf 900805692213264412) (lf 103915996995733) (lf 103915996995733)) (node (lf 120410953375891) (lf 8855446071655795523656) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 909801896485683208) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537050976269) (lf 837769597188259894) (lf 93465736773674) (lf 33537050976269)) (node (lf 136351858475188) (lf 113254932676648) (lf 136351858475188) (lf 136351858475188)) (node (lf 8191345281055680184474) (lf 74773166686216) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 9002893888271801679880) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1368227) (lf 79169132527632) (lf 891816085681651772) (lf 1368227)) (node (lf 96718788228421268288241696) (lf 1008908577555300396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 105014366961700) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 97863783038988) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760605869320014209030) (lf 3162451) (lf 1098959680724140052) (lf 79791760605869320014209030)) (node (lf 1966254) (lf 1116992771199516696) (lf 1966254) (lf 1966254)) (node (lf 7315529797) (lf 1008908577555349562) (lf 7315529797) (lf 7315529797)) (node (lf 1657395039200706640) (lf 990899676537126980) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 83417800140907063963435012) (lf 98960543219736) (lf 1098968476817391652) (lf 83417800140907063963435012)) (node (lf 9002857885867424759972) (lf 900805692213428252) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 119861129461846) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466033208) (lf 6567779555349635563528) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 990879889489084564) (lf 136350381572160) (lf 882803388868755506) (lf 990879889489084564)) (node (lf 102816351084699) (lf 1008919572671741992) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766813) (lf 122608700391436) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 1098953083654602760) (lf 1007727) (lf 1007727))) (node (node (lf 30239724216359) (lf 113259361976336) (lf 8117459212916736180292) (lf 30239724216359)) (node (lf 1026930679425286276) (lf 1117002666804314156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 909832139229970470) (lf 7449927751) (lf 7449927751)) (node (lf 3391773) (lf 1098981670956531724) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p33866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2012991c1cb26454ce639b83848b53163c2d444018086100299bc60b0c553d2e33186610bc11be637c892b913a234646988d0920f241c4958a33067628c2495c35306822d32483c355067e0d4453a48f7920e23dc1a9892a920f0d541a889069df306f45ad8b8b07264c8a773cf4b1dce058c0b28ecc9dcf3be40af8ee6a66b182c3134f4b9de63b640b08f4aa6670164998c03f010d4cbe1368244a65b178431392bb253d4cae13a868104fd4bae2fd92eaa65320d442f53278f1a1e543b54b5987ca00ec08292ed07f1139635284e494ff2d6453f53258b361ba420b850a89cb03dc2724981971e2aec0378a0e926b1f0494f93170bc1245649a8981069e2452991c58f0f7a1694952924aa6430fc431f85e0870f0f4c1c34c6f808201640434b5998de0d3c19c8b5898df2da419e8c6e94ff29fc520833715214c7e07684e6a63b166c2cb8538a637016410e53198b32166c27053178c26183c3d3428f83b60a3a644cb1919120e4c657531587e603b427253138e6e0e1a94fc7c1253d4c461f984e4a61f29dc19b8a848fc322643f0530d807e022a985c1df0c1608621c4c3d307114c261e9873707114c1e31f809f04914c160eb804f04214c0e337866b0bc14c06276852aa5ff0764049823a8b6f1f242db52fd8a463362670c51b0a2a146467052fba5f604dc0998f84a5f73fac0988f8ea02f405c97d900708e640b297dd01725f611c480452fb88ee405e80c9017091240028a3cf21209204cc8a352f988f211d490c48679132219a0fcc5fb009207e297bc0e300720b4c93e92f5a4ee04123fac8990fe94bce34186810f4d4bc61aa86b0a5df1da436452ed90d21fde42787f6a5d701240fb524d8c2a4932974c79b0f2e1e5410a832d035a09e2252c597017a1292973c89f25cb22fc45e867c87c31ebc1e581cb07520f82971c7b107bd4b862c787b909a2169a887c1dd05f6443a96fc5e90c6a0764049928d0472208c40552dd8d160384082828f25b720d43f752d9a5761efc3d352d78e1a1c7c3d352d582660412969c2790132031c231483591b620d2968c64d0c92307a887c04503f142fe05e80daa12342fc1138225212142fe8878223217d438e87185ed0bd2486a871d0e10bca438a967d2cf242217ac91a52cf8bca179c90952cd81ee13a2187c3cf061d21863ee8860a5470f2c95152cb87de017c0638424a27f07640ed913ea5930c4c92652c78a2a2af2962d20d091248b2961d20d091a4072960c14d0292118295fc851105f23a441752bd834206cc06d47ff91c21ffa95dc7330e62178210dc1df043549360ef924ca573489490892ad24054896912847508e64082912d225091a404a95bc63b08c6117c01087390bc14ad611190f49ecf3d547b784731ecd4ace2f887190c4d4ac639a857f0edd4abe0a18548a55b11ec23990028ee716740638772a5573d547b7848d1dc14aa6954921109164082954c489091e400a919d01f2466123490752a78b1e072c95185a7254b2164450c8a311414a8e0e583e2a5430f4c39f929f8cc21e9a94ec59907a61d043d343ff808e0ffa94dc6a501ee0a920c3c6950bc21b7c3654185830a066c0c35299857e038408352978c06014c20745d58136175c2ea85d10496053c013529583da237603d880d901a1f7646e87dca5270b3c12d81f0a50f17cc8dad1b5250e473a948c7370f4d4a3e3a686b2a51b075401a825d03e123360ea82cf049a07c2431c86311672334459528b859e4a263a786b2a50f11fc8e247d38fa6231c35952858dda04ac194528384ba3faa940c01900220222011c0230022100293fc0e3020d49f62f682d303e149ee376812b0a1149e6083927790221fce45b87f2a4eb1c1438887a691af04f438087fd1146235a939c44f011920fe1e7811d0db20c44380883f11d2233a08cc7350ac1044e2fa81f4811f04640098112811b023c007808ca4e3165c2db526f8e161c743d3526987e249a2936c60b0632018410e526ba4ca043a934c63f013e118a933c1370dee26f2473c3ed08921002002c0050006239a932c0e901ce06da3b9c67109490ff61f683fc8ee31dc43c58772a48f078c173924691cf1a2c147481d8b3a12923ecc7d9103921be44c886e91731e2433e88e711d222e2435c3ed08051f3e3e7886aa4bf0fb492f482391b6208a931c2eb06c922063e9888090731f4c41c41f383ba0bbc0f9526187da100240cc8dd1031497e2fb8402904b206446e882483ef07740fb525d8bea17cc7cf481791b6205a92dc1dd0bea07da92ccf811f3a0bac7cd5257906e209e466882683f707740fd525583ba17d40fd5253824a04a40135251824e048c013524f8e6a05342b0524d80ca0872925c3cb07c11b3e16c80eb05491b2636785cb0d9149261cb8c7ca48f03ac34d82a4a48b06740d28182a3e705240a68464a36347cc8e1848d236147ce23d84752371475e24691d6a2db067c0d381829ff73fec7fe848b23e53fee24684891ff50d7e189835e83db07540f65165a2da459492290d7055e45ea8b6d16d058a0ab416090baa48b0acc16490b2a2cb45948b6d16d05720b3c858516da19e0ad48b65165a17a459415e91aca48712fc26184ab1401490626084c5095e331a91fc05d00c206da91ed23d247e00ac0178f80a47f48f477680351d9948f6016803300723b3a91dc1cb07bd) (ReplayFast.packedGroup 6 0x51e0a38149004d4f0608e813ca77f1a6498a53bd836e0c7c13c4879912a21e29ddc14b2611115622a865f092d4ee639d83870d3f1a7c3d353b78cbe08da9dad2e1113f227c45b8678a767216445085a8a7631cd42bd876ea75f1e7413c53ad8f9216d29d5c7b124961d649d4c8af10a54e9e44584f0a6e3072c9b853a5a6c219ea9aac5a926aa04f29d1c81510d14e8639784550a914e7e3fe813ca73b4944195539b8db6048427840d1a4964de406848e5a6ca19ea402c80511c94e6612e8fcaa72f3f3412e9160a72b05142a453938c164e3a9c8c4130bc14e3e02c821aa71b06241b8538b8c16086a9c4d37924954e1e08f813ca70b05342b153838c2a108a9bdc1a701b51de63d6937b25c119fe20884a70f3a142a33cc67f0ef219e29c0c1bd26fd4dee44d889f115e22dc9bd537f8f76492a9bec57d0b694dee3ac877f0cf54de63f6885884c3072c3de924b10a620ac1308263091e121c9b853778b024d4a9bac7bd24954dce02081faa6e31ef4925936fa54a169a9b6c7b90cb24d8433e536b8be218aa9b4c14102d14d9e39a8562a6cb216c461536383a216d29b0d32f0b514d4e0e785b48ffb1ff442c53478cb219f2997c8a111814be632f826aa5ef182c98d52e38c1218aa96fc88110c94b7645687d0a5ab22bc44d52d3839e49c295bc04524a94abe02a8057036d4ab633284a6a55317ac9a345c5915a1712953c1ff21194a7e208850aa53302bc069528f80824952945c0f70d4a0a9a08bc00f0036045a49ac1df126949f60ef9352a477076c96e523387e24b4a53fc02d25a920fe1a0883e922b179494748f78bda4a2a476c3cb254d23ae954923291d311ec97c48e18e664a7a46fc8f71229236e0ef932e88070fc420148d3920e29fa466c3cb25c5231e0ea92f6917f097496f48bd8b224aba451c03924f922662f688cc912f11b495643e387e24ada1e8c03b25310a360ed828c83d707540f5426987960f8a11bc3d104d107660ec82368477076411d423983b208e22d3c58f0b4d10261f38408881f0f9c2074311879e0c42107c1d7041d08360eb820c8417075c105421183ae0842135c3d104d507be0ea81ee83e307540f8429183b60a4242ec3cb24750f7e1e583de87bb0f2c1ee43db87960f6a26cc3eb09b1102e1f3840a881b0f9c20644d587d6135226bc3eb09ad15162c885448a9316442a444978b2a125a3ebc85d0fad216e42e885a908b2174422419991460662401c8a3100521d64518874909f228c44b47ed91461fb23fec8a30ff90036427800c909b213c4264815909e20523f4c84f0fd11f8e42787e2907b213c41e47d591321f52449c89911251f9e44c87e69107226444148b7917e22f2419c8bf106520b645f882c904322fc410488b91a6222a439c8d310e522be47088de912b238444a484991c22122415c8e11055221e474888690ef23a443b48ad916e231a448c8b71121211e45b8846914f236c45347cd91b61f3243fc8db10fd1e264768788915723ac3c445c591561712454c8a90b89229e45385c4901322bc2e24807915a17120ccc80703311f5e4048198801b1f5c00647d58faa00323e8c7d100191f363e6800ca52707542f29292879b011c4354373879a0dca1b8c3cd06e1151e2c8854689df164c27744f18b2613c224cc5950931136e1f584da8b4b163c2d245a38b1e168a9a0c1e1268131a60e58c68a6730f4c99c440187da100208cc599023116de2cb85b6a637077c98d532183c24c82989c3d326254c7e1f9931ea593185496452e183924b82951c7bd25454b061f892c0a59b1a94966528d8bd24a32089c1dd02254a5e1f3929687ff0fb41ff535f8be6239a927c57f249d07ce02281f284f30f5c13c41f583ba07d2254c59d0951090e0f08242848f0784123424583c209122aec5990ab90fee1f683fa88cf0fc4233446187e2118222fc3f108bd1b3e0f186ce8947167425144a18b3a1282253c59d094d0c9e1ea832686570f54195432d87aa0cb2270c3f309c10e2e1e9838a870b0f4c1c2438387a60e0a10ec1df043908660ef8218843f077c10f424983c20922150c1e305410a960f182a489d30fcc27444e387e6138a10bc1df042d108e1f784228a1b166c286450b8b36142a284c59b0a110c961ea832486530f5419442a983c60aa2151c1e305450a9e0f182a684970784125442587de1092210c3ef084110761f7841c883f0fbc20f446387e2118a232c3f108c9139e1f984e68a0b166c28245078b36141a2d9c5970b6515962cc85648ac316642b0455f8b32157a2b1c5990ac547ce1f891f28b63165c2d845af8b2e16ba2dac5970b694c3e1f7930ea6330fcc98c530783c24c1a887c5f9221d07e60ee81f8a4f7166c93d529b83c64a6a942c3d5250949b60ef926ca6bb011c92f535ba5b6041a9acc17b011d4d5e09c9355913a1fee46987faa6a7182c10e53518b4243129a7c64b1e7d4d3601d83f8a697041c9a4d2ed07f1207e469881e9083234c42053478d624d161fc886711914d0e0708b58a68309bc04b8246a67f1fd4464530f80ca185421245cd83c61cdc39882a88187030c05f802687f30f941fc4017802e17340fb4c698b1e1ef42d24b4f98d24c3c51a8339169d4c3e1a7930e98d32a14634833d16b913961f984e4a67b0774305925b001e087299dc1bd072605040b3480590ba)) (q (ReplayFast.packedGroup 6 0x51d40fc82ab07aa16cc70394311016204c40888350fea22b40838105289237fc705828d1bf21da41768df5026a0ce41a98e0518f21b046a4428d9c06519ca18880b106a204445681f905564bc46e3803910261fd40838105289237fc7058e090c66203c459943728ea34bc1e983c907ae0e4c1d586510f76319c6fa82db1be20a34348868d023a0c444208c250cb622aa633d467286207e415592f11b8e00e440987f5020a51d41e983d50672319a701d4672862202c41a8811115a07e415592f11b8e00e440987f5020e0414a248dff1c16380c6fc815f1ae5380ea3a81f905560bb41708df51be20ce41474dffa8ea06f40fc82ab26be1acc35883ab0f620d4c6fc83df1bea215416a88411be24bf41474c8b87260eac6454d49a89a3524a3381f905564bc46e380390b66381ca1888130fea041c0ad880b10fe50d46fe85890a8238042348dff0e2e152c3628e030d0a136aa26d2f11b8e00e4a3381f9055650c440987f5020a041c405883528ea04c40998df51c0a0bb416d871b1bf237c436283930d0a0a42a24d2f1289950c6a1b92f11b8e00e40fc82ab289207c22d9d2f11b8e07542d98e0b286250dc45154318b66382c9af92f11b8e17b4a33803903f20aac40988110fea22b4a3945b3a8ce4bc46e3803903f20aac2d98d492862204c3fa8107020a058c098947ea86335249788dc703f20aac1ea94372862089c6fa871906c55206224862ca8ff37e41768df48b6716cc6fe84891c1116ce2fb856701f61e4c0d081a9286a38142d98e010b4235cc0bf8161162951ce08386b30e8a51caa3ec769078951ee2a58582a8f30e7c5ec5477902222b4356547597ce50de97894371b8d51ce0ad83d302c60f146fc547188920feaa37c6990d8951b6224862aa6bf1a2c9af8df0a8cf038c0708e0328ce37c2a35c44928d317cc1fd546787a60f54a32c0f70d4a0aa29afc3d307aa1a1434482a901ee380a6f7c04726bd18ce31a86331bdd518e4598650a8c3152c2c4545f8b9200440fb545d808a496a978cd7325e24bac6fe52f1891a382219fc68b01c20cfc147883b106a1fd446292f102090cfe19e833f28b70414a2cd33f0d61515e34d82a28c670f4c1eb86310c66092c04f8dfea8ab0da431a92fea8a7014420754518072041493b81eea89f13cc221944b8c12108aa1cc69301ca1362a1ac44b080107e60fc8df1286a50e2a21c1f10d6250ee456881083f307e46e383d5287650e61ea943903f2371c5da94379c1209746b941f9a79e51446f881f91bfa512ca1c83d51c164adc6d094430076513c619868b051e20ec41a87f5118a04143588353286d51461e983d505460a842e5801303f5513ea1a82bf1be1512ea25944da892371aa25c5e303e951262f48e08a88f11349ef543987aa0d6ca1c54458d161ac2a21c3d307aa037407082a11be150e6a1c943f1be9510634c931ea87f50fc19b833d14c950fe5178339167550f61ea835aa87350d46f883d52872371ca1dc2af286d50e6a1a8df107aa50e470582b3286d50e6a1a8df107aa443c6d082b1286f0d6c6fa543587a60f5415182a127ea172c34d80131b4207ec70582d31b8d13be28d84ee81a3071c06853a3a74607b234fc6a30d3d50ce82e91cb05a64312a18c03903d550be3e49362a85b07442db542b834a15929c8c459272141be246906ea85307340c15427805e089c2f682c9284b01f440681eea847055c3a08560a8431f1c392541f816e02e40135379a6f209a2a0ec6eb0659506e0e89270a8331b6c090831089df047c36b84eea82f17bc1fc5415a4a2009c14a8328a8273cfc0999060a5a3349c9688c1aa5fb0d0408e86d90621349e968864f1a4d347e28d8d0099c333845648a9d0a2e2afa670cce125fa347aa02cc1d17f6148c52c4cdda80a2aea561cac319b950460b181651f1d503e5728c190ada2baa572c56b0aee2b92561c51f15851d6e325875aa81b04ac2865355838a4d5266ed40d19ba148454c540d8a2614545504ac38a3a1444561540b8dae1bf2914c5d10491481e80b88e9240e123491440f181ea03c40db5409a44e40a423a9216959b19345664a2b8ae615d451554078a3e334aa02c51d152d500e2b98575163550060a583b902f92816a008a1b095a2812a00c4c7096233ea9ffc3d3029606da9fec671018e129a43ec12110f94dd609681b68e5f011c08a437184620e44397814526ea0dc44248852846f4afc11b53bb877a4eea9fdc1cb26e94e56397939493eb12b426384bf13e94fe60a593128c5f1a6c365462d8c5a171c31753f780e204f23acc63d04911cae3958758a7eb03ac15048458256142a3c4c8450f114e9e1f983f10abd21f636d830e90f74e9c43d47d78fae21f29f9c151036d4fc63c5878f0ac620160d3881c82d320140b447798c9613443bc53ef834e158a9f6c7d510514fa63bf8758a2db06148b6818327d2036a9f5c1cf27594fa601f8083028d4f9e05e93e58cca1044253539fa73e09a29f1d26502294ee61e993b8a7c300fc9578026a7bf010c1fe53dd8ff6215413453db8c22108a890cf4d2242088c86a53d9807e04529ebc24d1f494f560a6857d03054f4e0ab8386a7a317242ec86caa79f17e40fa53cd8c9619e29e5c5f10d954f2644a889aa78f492c9e2c1692787200c42c5377a7460fe2109c7c326ed0526109829d004d) (ReplayFast.packedGroup 6 0x496aacbc0bd2559493e2cc924eab2b0f0c1e3959382960e2aac8c0930c6a08e2ac7c5eb08720fe2ac6c54b08c945b60e6916cab17016c222930c908b1bb442255898c0a181c3d355878d360b6c365549f8c16527aac2c6d9061d560e2be93eaab03073c2d851fd80c6107a7b1cf63086e10c48fe4f639ec610a47ac557f834a06740bf557d8c6e119aabdc60d084155e602f81b6aaef12fc26184c1143155d6689957399aa147c55e5571839a02e40db556f86b20862ab6cf271dc23dbc45f8f0aa933526415d82d323255266a4c907e80ef088c6128076aad71a7c15355698b3a02f40db5567838604e2487c1df07de185495d490d921a243c2f049a7837a071c0e189aa9347268c28a89a6aacb2c0461f80fd15113cc67878f31056a3d22ab1c63f013e15fc23255618cd21782aafc5b50336067c2b1955d8f2e2072476c7bd11d9556e34d86c4aab302742a98464aaaf1e3c3cb876aa7e716649f955558e6e0a4c1dd8387034a0c92aa9c1cd217d5546595806f13c94b8632c92e0aa9f229442d92a2a9eb00e416994f4aa9b1a2c1474ec785a60afc6e64ea99d8e121c754554b89da50e2aa4c4b917e5551e5c3851317151b1e34d86c6aa8b165c2ce954396f62e2c25c8b8caa8317e417b81f4aa7f221c467553d858e07baa9dc2ed06c954e6a9c8dcd059a386aa9cc2bb056e3752a9bc01324c154d61368388a9ef17e4a7b55338bf254aaa98c17d0b0d36860168da0aa5f1db42c354fd8b361674a7e552d887e1f5aa95c04103ed382e0718e0aa97320d40ed88a7052218c4a5c552986b214e2a93cc552a4b1454629552380720412a90c59b0b3a35749878d4aaa3f166c2ce8e3b261e37daa8ec8170fb5371e01e8dc6aa371c6c98e5519aa320abc1608e1aaa3338d415a8e14a84b013ca124c5daa32317453755198a261484536551786260a8aa8ac3452a2704e4a88c7fd07bd543e02281f6aa1b007c0088110aa171a2435855098556023aa83c2ab022954162768e3aaa0705ec175808ea9d705ec2cb859929d5540602294ff85ea4952a7ecdc9261e376aa7dc1cb0f7a09a49528c68a98f165c2cc94c70ed2160a3ebc5970b3614da24bc7d7092d4cbe997867aa9f31a6c07582e7054d523e2f7948e9157234445554c78b2e068c0d5859926ba531aa7bc2f103e92d4e5b0833916a553d634494d724fd33d62908cf4a9e71ed42d2892b92561c0268fc5211a3d53c60bd83c68fa71f4c43254ef84ce032413e54ed8d360a9aa75c7690b0d53a606584931369539e2cc859d08c2117c00885c910d553962cb859d29c72adc059caa509722ae2058c0b101661f32a70c3750785537e2cd8599259953761ba83c0a9b703ac08a54d9820a535e99f86b2a9ab1dbc176876a94af295c2b58a5ea76f02d49db54d38f321e440bd935d0ed908de05a865f046d53469728268a5c31ee426892e725c1533e3dd83dca5cb4b9442b54cd86260d6a62ec51b18b9532e2cd85992989532634c9318a98f05f42c254c581da138aa61c6f10a71522634580e107f2217c4348865106a1fdca4452cd87e64b32a60c2d303dd52fe1a98269297b21544688700a9771d040ab8388800b17ac46288c9106a219c00283f8a70701949c1531387764c4a948c7c125214dee07893109437066c9bd4a179436285aa5cc3670491220e3fa8883020a146c26c54b780a60832a5ac7230c55525e3059496a967097445154b1849e3caaa57c609084149e612c9278a95b176412454ab90fe1fbaa54c2cf04b207c2a53c37504915296168815f24fd528e37485e0a4f30b340af927903e1528631f8464a93f09b410d549d8f8a1e9aa4dc583029a162aa4cc2bd20a508d6168823502be23243fa927ea5ff18d412b92fea92f0c4c10e54958fb22022a49c68901c6075412e82d31146202c408887f115a136435884eb0de214ea97ad2f525195246361876ca81b1bb4a06548f807a07c2a46c035005e3b6aa42d48503e118be173862ea917152c98f5489915a521e14883d1073e1acaa42c8351015520e0fc822126be38daa3fc2ed0d9151d6176871b25dd4f1e0de93c6a8e717c4366546780120a42647c3951771236642d88d8991b3234647856d15f920f6148883d10114d6e9ad8290909720d44254ba78f6e09a2591cba703fe2c8aa2bc3ab17c151360768110a89317242ec86c4a87f17c436252db81c200ec08292db051d50de1cf8c7c9b2b1f343f74d859b2a35ec23f8d84a86b205c1065431970e2e2c28a8a38a6bf0f543918362a513013c0988076846b1a249444209841208d445352f18c6a1942921c5cb0ba618aa705c1350209382634c931091cf17c44734e0781c60412702c7170c49380e43083f89c03024c04a8e0f122a39a26ffc03107f2218403d434186820d4c5e64dfd81ca1f326fcc3d307aa37d607582a89be3152c2704b39a87e2ce26e3d37703dd3686028813100f935ce1e983d51d0e515c70e491587a60f5c125c63f013e092a348d43b122907e634881f89a93003c9304d2f87aa234a63cc4d918cf22044364a1b8a36148450a4a17942e26f428a8a1a984b20340f647d58faa204a4fac9f52486331c25889fa8d230f541eb930a8d1b016c04541f983f237f470084811ae507e60fc85b31b4118ce09b807c8b6717cc1e643c989e60a3602d842283f3519c9788dc70072))) (q (q (ReplayFast.packedGroup 6 0x3472560c513158111d623a90708e5b164c396569d817a128ab4dc7b50f6e32daaedc7b72bb5019e05c8066a52b00bc94a55dd8f6e5772b4cc1cb037e071451056978a36332aaf7d5ef0a32148c68255efabde2aeab4acf631eda4834216921cad2704c483c5691908a2b0ab47c5f12b555a3600f82a699c3183420e41278172049c0334ac3958633827c7d63f1f1d06ee54681bb160511c6911920d08e248b2b45c4ad1985328e6519689898a12bc65056878aca1622b42c63708c5273626384ad13995a0e2d08f10ad03017c210567f8c72091ab3ec09b036d59ee3b582f70edd59e691c82c921f559de2898ab2aceb0a4c9899673834a0ca29d0d3a11a2159c6095960f065959be64f84ab192559b60d3838aacd7148465556698b0250bab33c0190841599602b812cacc712e454a5661852e596ab2fc6050c5152f626696368db702d425986da827303f41d18138919b1edc1d594bd119904e60dd83df10aa21643fd8803027159761a28c589097067428443b790960edab2ac4ad17794f4e14d93d295b72b6c56c8393176d24d63d287970f461e747a5893503c2078cb2a4adb87460e3c56d565b86520c9c093821aacb31e5c3ce829f2cab595419648fb91f6302ab2bc533283559560d2838aaca7052c1dc965185260e1aafec1df03c60c9a44dc1bb0b4a227444d87fb0ffe04e6afe8138ac9f1e5c3c783bf0ed9593616e876cac97181431355ab8c0a1892ab0c66d2ac1478e8f195ab23b9544e1a2951287630ec456e564982ae0f12b23cc0f14a6148c5fa55138386544ab22c2f10ed956e608e81c5066a56e2a89c0fd0746544a9e2d3c507bd590e175876cac8314242828129084158fe1f983ef0a09583e0f183f30d4a178247dd60f14a523e647c88fb0bc125364a5894d0bc158f614b8328ac770cecad850b7857e42dab1cc063065941be28f8c0a9f1f494c2854703a10641bc7c746ff8e061ddc37f563793c612cc4f0561f8a16587c2824879812e091a22ad3110ac905160a2887908a958d62b281a50a191b6e09086daac6712ac676487b895a12fc54a416b815205aa36dc4070db621ea3c4c789097e12ac6025631ac620d4c1a38a46ac6329341a68bb8ac5f0eac573478997f612b45f9472d8e5a1e229c2c57f270958b61ba8244a6af1ed42d445a3a6ae168ab15c293250958a6095832cac4f2c5c07e8c56ac4b2b8407e8bbea933526487b903b057e42d23c4c3cf0db61e24a0c487b90f61262b11cd150a463342b10c577075656d29d2c4b9038a4e92b0fc12509cd587625a8c04a6d30e6c9b4536f8f7a4dbc42e4cfd99fa12b4692561b8dae13c2b0cc7b90b51585e2e286b28ac715ec2b1416b81fa05aab0ac5151a05584e932812cac2312d465053a58f724e92b07c521181d54460e180fd0746544409d560d8db2047446b51b1a3623fbc7f284731fcd582e0ab814f09cd5826095832aac0f00f40f75435a86a202ab02c3bd0edd518ea31880ea96f180ca5b5603833a142aae3c523107d2256ae38c1486ef03cc1bb45458a8a2254429560189722cbaaffd5ff1eee3d942158f5cabff57fc9008433242d57fe21684392441524625c8b5e83171c8c3164189889e022a0b6c375060505ae0b5818902d904fe3cb878f292104ee09f818b027557f60c88166abf71bc431655f981c229fa690cd251596145469052db86161a2c96d55f793aa2734afac4b913a557ce1aa8a8eabe3018410e4b57947e2d9c19c8b56abdf145c55955eda5160cb2af5d0e11f5611d487755e9ab5e43842408faaabcf0ba494755e3abc65796af2843b086a3c12af2d0dd08723c2aaf1cf0f21e610dc86f55d9abb23452651ccb7095a328aaf0c1570715577e032821aab87328c2598cb68e370bb438d836494330184ae14a03940612b450c55dd8386576ea5e83deabb32ae42908d0eabaf018c27d842286c30cb41b0437786ee0a9a66ed3a119b956160e285210db204743da85a9113a1fec42088d12b0a04e415f86fcabab148460d55d3848e574600880190115573e3da81c50a4216a2ae6d0f7056642d2ae5c3451649572652c851314a9571e290851b1825305652e8c1d0a2a3052412c8250419571640d886f252d570e18c821cab7f56fcae18f0508563c1aae1c43308724362ad9c1cb2b65570642a8841283156fe78790df085a439aadec85f0f9e103aaddc51d149d56e607e93570b5156de20384f0ab6b31a4952885cab671ef49d9885c8d572efc60886ab181d24ae49585a8ab631b643804be1888e016ca574bd989722f92455c8ab0e010e661cc83a5071e2f821cccbd907322fc27facff508e63fca86dd5b121b611ec7cf55b1891a11cc7d155af88fe121c7cf55ada1ba12347d255ab88ea3ff26cacd95020d56a60e6817cab4f2cc43278ba0ab4b00ecad1c68b2551568602d842085231a2c0708290ab3f2dac1d98aceaa9b0384aa6559d8032091a03bc02f00ed4bd601a92f4867f0b2c19f414983c60522a9ec63708c94a261129288a4f300d493c42358bca08d23adc7ad0eb548ee15f923aa4670f5c91954b3807254f2948c3d3252152960ea94b2a87b0bcca1e545580665292a03c25528a94e86290940688ab02d422a4145828a4e82ac8c2572b21566e1d39380a91b00f4a46537d839e4df29eac1cf27a9228e0ea88a290bb1ef442e55998082) (ReplayFast.packedGroup 6 0x267c92ecfef239212048dc52598f2e1e3c172964c9e3f3c7c88bc27104fd3c7e79496eb04fe19c405d925d267e3c4e78f90cd24b23c4a78fd11724b2088478f51179e7e088c88b533f81b607444cf8b312c02472292ecf2904fe02ec33896eb2962440492c899f81b606e40e8899ea4b3089c1129096a2034404866499f8f3a5ad419587970f1e194cb7186bf2dc21db4287838d133d44067f7824f2291427e91e87970f1e1db41c695ef0c0a1d1415580c9272e3b4cb75973d0de2189c821909f04ae4284b459030a13f0aac92e968b24b1410e12e96e69f830974b744fb18f2e1e3c17496449f33095c12f909e9e530cbc2138745055603243cb878f2dd65c0ca0d8b030de21afc3b6827f071a0ba416a82eb04ce09c491e973721723ca4b9a88292ada121c7758ecd1d9e3b54b9f88a290530aac7cc8fb1267e56442438829207657e485a4fb1844622fc82191010266038497a4f9985563e6411185e903e23f047d8973f90221a2c45686aeae6b5cf4769d7351da55cf6155973d04ae097499fd09b20624cfc857573d85565b9c7ccd2591f5a4cfc7cc56e784465b9a794d6f72e7a3b9478788bf1e515cf62438fbd15023ea29cbd3972156095c7d450b98f2e1e3c3b6838d2c9e1d1415586532e7a42e4b9f52b5a26a4ad47b7573f83762f9cb5c8c0ca17352c4ba0973f207e42e487f933f81c21a2c99f57419f7e088c7d5573f8446093c883573d9eee44e411190faae6f19c413387970f1e1db4174838d2c9e06eca6a8567065e109c15594912e6e55b4b9c973b964a23b45975739ae72095c12e90a6ae735ba47d257378ce2550ab9ac25704ba3bf2b00d6011651225e44b848708fe4002a48d4d50ace0cbc3298b8d2d7252445b25733a2c240a412790faae63121c2369014ae071c8c581d6eb0f3a2c0c09f964a96075ad416a97028b4707142d14afb95f62c0ab97d3652d855cb60e8827f0176036ab71d6b52dc55caeb63937e973f2e7c5b38353147d5ca603a813cae4f598c54f5725acd623b468f572397ce5c86a7d8c0aad8f4d94b63533f94fe4cfc357571f97ce2b841c98bdca9231ee433b88c11186228442d85a72d925242b8ecff921a6093c8a8537b8f4a1e8c9bd499f96ae5ae45198b5f274a2d924c4c99f131212e44cc571b981a5c6660584b918054ddea4785ef007a4dda4bcc97906c524ce47a89310a2a24cab8bc7a50f2e1e8c3ce92f2ae2b038c5ac57138062568ab62c3072d8a0bfab88c30712f30c4c182480d805e01e440681f0923b24744c48979133e266425c92e4ae1f3d9c234847f1ed15c36307821aae17183c13a821aabf31fd4afc570980624aa2881d11704a2440a77ccad31df22d82b72c2232dc95c1e34586b2adc70cac469568b87f221a43f1813300f22a6e0038b5890f7333c649936f10f61454b454a8184465b8a530c6bf0c550dc654e8a4f150a2a04530837115355c1654e88ed15095c0e1968362ae0304441824077809e01dab7fcf3b2192088c88956f3ab864c8cb7984b516fd5bf635f968eadf719c413f569987265a624d2c4bf09822692b7ccbed11da306a64ccc9911da337ab7bcf6d21e6088c8995111adde4442b7acb2f26462c92b79cb9926462d9ab77d6f32dde3c2ab79c225044e424a888d111218a088c79c56f186c60b54b1456ef84423c6a664c4ad19915bb6b76851d0a3e2902b76ca3d0a462e6ab75c27504fd3b4e76982511d9d5ba6b7196e784a23ebaa58cee929623c4ab72c04f11b94e5e1289396adc7013cb6f4d1f9a3e3442b70c78f0f3a5af2b6fc5e911b95b7681e81312191237601788dd03dd5b6e01d92a8adb31a2435656a98d4a5aa2b6bc5e903dd5a5e17e8769060557be2f390e296075b5c581501780a2013c8944aff8f3a58fc57f850498f71e5c3c7876d027e405a57fc4dd26052bde57b8aff17c60e6c63d4a27abde5a5a0ddca27037559ee3cb878f2cf553563cb878f29a94b9e3dc92e6a5cb1eec9729380adaf31fc1cd8bea95ef2bdc1d3839317b52bde56f839115ed5a660a093c6a3873fbc23791c287130eec1c441bbad3206eab6acffd22a6093c86a56d3a04247a4129915ead671edcb598268ada31e943d180f109c55a5e54b969719a55b3e3ce860d2c823382b66c1cb03862a72920d24119bd5b2e0e5961183862442648cc9719223262ae1d5c30996584266eccdd27422adab64c7bb04d1347e68f8ab6ad8f1eec33d53b3a7664a8ab62c0eb0221324625c8c90acd732bcb358a88ad6f072c952c7bd0b524a949fd4afbad6e2bec1c88ae6ad871eec33b56c18266416ab5fcd050a2a2aeab5ec6bf0e495aee52e851f17fd5ae63dd867726ca4dfab5bc3a707262f7ab3bcd1f2cee2adab5ac19d035a036aaddc3a70726292a903d4050a4256ea513d699038606f451350178d764c0a474d017240e23a4247848b24115ace46c86fe841f014c10748339066210ab58c4b119f15abe286853aad5b0b3483f56ab839616a2495c7b50dae144c49556a981ee139ab53c57b0ed559ce1499673070d580eb019270ad4b066c2da4c25984a01f29d0ccdd2742148c66756a39e1e10c487356939eda5a4c8e256a18a7650b2b1ac7970f3a58d243dc87b153a12ac5555663ad42598c54e56a1899612d4555569f825614ea690c7b707bd2b06690969f15822b1ab4fc5210a36)) (q (ReplayFast.packedGroup 6 0x244648689a31225243648689110a362682486c5210a2624324a3cf972da91516b7d854490f7294c8378bf48a8b21ec2a296fc90f721ec2a288f98c0a17cc314487b84fe1e3c00b8545222e036405d866f29aa55247d8832f11f2506c31686290de20d642e585cf10f5247699f915f2042093c87a487b8f2e1e3c3b6964f037657441dd838d2af6159c03487a50f461e7448e808b1f1e006c95781590aa6251c43d9396923b1e5c3c7876d0776593c3d287a3001e004c48e8949025a06dc0ac8553128d25263ce85052c3e152c4a3c78925712476009800f0f2e1e3c3b6964f03760eec1c685670f4a1e8c9cb891d025a06dc0ac855310f721ec67c92b8923b4e5c3cb878f0eda0e34b2785670e8a194c3ce85052c3e152c48e933f19f2428248ec91d19f24844215921e923b406464848f983161516b7d85448d4f294c60585151811178e5e881ff1759153e2f088f9129a14544a44545802e11343c7961d2836005c0428083084e53542b395491f620cbc3a282ab0f2e194c30292b3088e1db4b27838d05aa178c37883590c42035c06c827f222e15147e2933f2df22f9c47692e515cd15163cb878f0eda0e34b2785670e8a0aac3ce854517b224742a786a713122bfc981864d128d24763ce963f0a0a142c48e854b0b0942860dd82ab1f3e4284aa1822d1042215c1ed8ca2a143094412e8f832c2a3f427cfcf9f04ba095c8504f9f9f8e09447cf491d834a02844c492528a8b06ec2b386532456247485c879d0a1615147c781a508a60282915d239242e585484145e38f2e1e3c30292b30eda0b54b75961d2836109ca6a85671f620cbc3a282ab0f3a592cb78932f06c6178c2e5819d035a0c249bd91172e0a5c949159231241a463434995f8ae0b2b045ecd39717b2302ab68c22b1f33207c42a4f979f2e3e629bac63708bd406680c846f0902482280cd00908d240627e2d2352422585483e454f8f4a1e8c07896d10a9e4dd27cbc25f04aa096c7cb4f999f323e741288fc49f3309747cc4bd9a9f62f64656570396ea13145b95671ace249eab7ac09b06fe03cc0ac56f3a41a5bb6245901cadd3005400e808aaaf7016cabd4d1f85262bda560cac11a3e5b9e25c8ced0a422a92b63c1c322755a26208884499f7146c67d50b9ad122bfe85c8d0e8a8b19c40dd86530f3a1414269891d15fe5a2458b8cad1a160f6c0a18544ad1344ecb44568b979e07fc5d5567b89822e6267cc4c1097e12ac67c47fd827a1ff41ed564d80b25c32b22c5710aea3422b21c09d0aae0562b0ec44f002d5806b008b308423014c10856158bd600ec9a286b4abf3001435955c3adda2dba9cbd3972e653c7e78f9100aa931e5c3c782f32c854cbe9978362802f1a0400b549186a22b228afd33f22bd4cbe1ac87970f1e1e74997832d05aa1db29ccc2d7065932660e890be99235c1464c9399192e5b346485399838a267a997c38906c5183e3078218a2775cbcb6450b9ac2a2ae284fd11f1e92088c8694b7796ba2ddc1a98a3499235b1cb64499f8f724cbc2d3482994722e3c2908b8a802f20a400b86050bea18a2414d72d1052005c3cb878f133e42e435f96e10eda1dac287838d0ace427cb75827f0ce23244888509f9052267c30280170c5217ccb7591171e263b4c89d90431e3f427412b8f9a933f20a43cb878f21721afcb70876d0ed6143c1c685672dea20a413f86710f1e1e5c85c86bf0ed6159cb70850f0eda0e3400b8f1f2de6445c99f899e9e3f2d749918b72933f20a413f80bb0ce2445cb75899f220120a6b9688289607294c28c8c089053005c85c8f1f0f2e1e3c35f876d05d648f416a838d0de22c0c197874505565bac13f911704ce19c4391909f27321e24b7b88292ad9427e00b94d50ace2c0c85c86bf0f2e1e3c3b68f1f222e09fc338866f0c5217cc39182eb05aa0cbc84f8f2917fb2ff4aa48bfa99233244ae193232c3a306a648cc9126462fea78fd0b9160653542b3832f002e1c8c3c7941b04fe445c3388f1f27322cc4b00973aa7333b4c9cb843b267d3c7e5b68b7516e612e478f533fa67e09449cc533f9f4a095c85350b9802e18b2794cbe311da2fea78fcb5d11da2dca63dc2591f9d2c0e3cb878f2dd609fc88b86710176036c0dc81d116061bc435f876d05aa0bac63d8723217131ee3cb878f0d7e1db41c6949087130b6c19640179e3e0e2400b81dd1e5209fc63d82f7077e0eec1c680bb0ce249643ce96eb064e59ec2b392eb0f2e036cb7181d12dc214c4310925b0a1e4c0c00986a709c6152c77c933f19464ae299fc34f066e4c8c53e4f1f8712005c0ee8f2904fe31ec17b967b24b24bac3cb879d0bea496c78f930300265b8429886a709c6152c8d8513b844a089c848848d1f293f065cf864d120f2c94516835316650e264838f29055603243cb878f0f3a286cb75827f222e0e2413380bb01b607440e68fc12dc61afcb70876b0a1e11242b38ef9222244ecad782211e2e22fc768513b844a089c2438f949f83109c1558fc1222244ec7808ed7117e3c8289dd13b1502121c7d94fc1884e0aac5958ed31f825ce489dc4871f353c7e2fa964a920f3c7c0ee80171e52496413f8c7b05ee1e74b75832725d6109c155933f24ba5b8c483862124b64c0c0148685227608947ae92a91efd44ee89392a922754cfe78f8f2904fe02ec33896eb25d6) (q (ReplayFast.packedGroup 6 0x332c2618a068a6b13ec1f885950b26163c509854b0aa2335c69d8cf319b2126c69585350982347229ac5930b1e2684b9c858d0a6a1b7ca4e4d2bae72366c3049471051a34aa69dc5530a9613ecb9c8d9b0b1a16b41fd8d1b093a1824aeb828d036e34ae69c8d3b006234aa68dc6090839335e2e884590839284e27d85910b26335c2618a130b2616442ca8cf10b1e346c64c883f8c120a3227dd7392e8e20fc27d8465002236049308d7c9b0316442c7852d1a11235e30484a689f720fcba397391b0213ec0d3809d08ce235c296852f2b5620fc46b852d0a5e5d1c6c084fb013a119cb9c84190c55235e41f96fa832f1e140c781970ef6235aba6c79d093614326c0c83f0b22163c2d68d0889f720fcba385910b1a163c22f8d090a5a12046668d2d085213ec6c055ab894e1994ad544fb89f612740db57498b2a16446734d3b8bd634ec695843725bd5c1642f887f09aa3ae241fd705107d26964d28986907f15442a597492e7216542c6858f19d220fc29886e107f6333c69c84c10e3a1e9c3328d0e907f16542c78ce90a1e5ce46cd877b1a2214fc2138411156e503463a883f28e2164c73a8e6509aa319c94b57498aa25ce42c6852d0b5614bc1fd8d392b1218aaba3d74908b25d1cba5c5950b1e33a2ba4d6fb2e8f14b4297963cae8b13cc2a5958d0bb21382ba1c26d1fcd5d0624184871b215cfe2c8859319fd365e2428d96879311141e454db85c6536ab9ec7c328355cee33284a4a9471b94a51468d80821a32b9cc5f32e2d5cde3e185aeae6b006c0885733893a5a02b97c17b05be023ab96c011010d5c9601f944ca5bf0fe496f84d58b22164c34484d4ae2f5c146bece83090e35f2b86c94d02215c16240847f1b2d223e2c9858f0266149cb82887f111d5c2e2fe8628ae0b16442c980e309ad5bf62f9886aadf716442c78d089d971f242d74d9b9b36121c76546938d260a3ab7cc7b90b4d5bae3a785e50ca14dbe0e5936eadc31adc35e9560adab0f5437187a6a943027ca50566180ca5982b5fc61d0c2e1782b4dc7c90cca16d40cf84a6a47f48fc10f56618c2a10824fec9fd00de2a8ab2bc07500e626c2b27c6e90a151d661be8758ac7b17442e4862aac3b1a7c15154438bda510ab0dc6a10d3a1e9ab04c2e9022557b634b86950f4d4bbe176871925dd577e39b838aa5f30ea4925410b821604340614e47816a4be2722ce471c8a06da9d9c7bd039609a442a88d10dae1c023ffc1670ffe214c1ed4ec98f76072c26593b28dbf1b7c36e85e0832b09a40ca88550ff63b22ae4c77f0ea9034e0e380d2aa931b5c28d8700a9eb1b849fbc411253e4de60d684a681a74de406952f1823e146cb0d441f8ce2107c3b94ec983824fda3bbc77704d1384e30d8621257538463df876a9b8310449fe467d8f0619f26b7c35325451fa6acc80da8fcf02f413d95972aa6016ca7a83ef0cca20742ce87c10cea0324304828d0fce4c343f485f10c561b8493a88e125b21cd445ac02108c91fa60e68d6f0fd205fc45a876a9adf56a43b688b58e6647ca3f4c76102e61e9c28181b68fcf5664a23874502b61e6c48a8d6f2a921dac3b6817b1b0a1f9c70884871c251f9e6c28035049e024c05587e90fce22d44098dc12bde4bc26e0cdc111463b22aa4c915035e1e842f8862b0e2e1adc28495c908b255242f055c9929a139a6b7cd6f1bbe121c6f455499b0a552412e958f849e384aaa4c1f907aa178c4905511839a036aa7ac0bd2b2e073422380da84cb079c13240818dc2142a03fc081000201faa6ac5eb07a21a2ca6b549b868a54429fcc6110f4d4f4eac486248bf717ec93053bd83be09e2044c015003a022220fd30704f1017e02f841ea4ef196c3d9867ca49300e40f7927701fd30e634c84e0871f492461c8bbf071e2f7261cc3a1072230e2924cbe7249230fa9c4d389187a0ea4626538987420ebc64e5385a7120352647cbb7191e2f229bdc05b01114cbe1a896b2a65b18ec22f52e78cb212d433e52e58c32187c95d52b98256211493d8fe72bd9239630e8617257508de11b93fa82131f1c93841038f7623941ee40038212000c08147d58faa07aa702c6051c094a26a4d95a90b1540661f79018997f1ee43d78cbea4bb17b4a7a5259805a4a2211ac033046948e63d9969a8ac71cd42b1522b8dce58f28afc74127a54496018958ea22f1f1cb2b50b98e6a4e12837c6ed2c113f9e30a95de9f8b0ef49fc44978b2a125a41ec1db1079220e07188829f830f5c9de4a618f2e1e3c3028a610ed904fe338866504fd005e09f801727be1a0413f86712ba23be6b428fb0982b06f4b594a618d8629825e8d2e72c3104fe00b844d027d237e1a7835115752256243846d1fcd151660a88952b9104fe00b854517a23f1446980830f3a04fc92c970b064d04fe3ce8545002e2f447e288d32bfa237c3d287a30c0a41bcb0e80170a8a2f447e288d30f3a59d43c7941b0f2e194c361861f027e593c3b5838d0ace4cac77c8fc1217223ec32695d8a1734b0c23f90a1a24a088486f4ef983763be4b3596b92bb13be687d8ef9044244e2837d64b265a199cb3050198c1a17827e2c54519213ec695c8897912e4062648d25d192211fc2438fe499233fa424691b297b3097484e4bd1889e5b824c4c48b08fa3fa24a6c0130036022a2a2d7170a892526b3b96bf1a21) (ReplayFast.packedGroup 6 0x9a437dc8d90df5337e1f880891b3610024c3c9fb0992337a479c79509fa364220cc0bd036606b42c687a7130e0fbc20c84110112163c47985f111ad261e2868555094123ce4c384c311e5366e2fb8cd79b36335a69fc58d1b3634e43d3855119ad34e669c847f1a7d366e23e84831d0533b62fb83fa91e317c480c48ef8cda1064253478781121994b4746e5abda1a6434a84cf835e1422204c0890bee399474c84691d0502266cd808908121e1c93881a1033e0674267941b19da5ce42c68e6b09bb23c44778d570dca1e74ab084dd0a111b9646b87a7103a1b9422c85e09cd7366c04484090f0e49c40cf84cf0b5e15ec2b392d319da13242618e6b1cea13fc68b93e519a939d664993e5195939ae58593e5162d13fe0c9877b09fd366e04484cf08121e1c2d7857b0ace4b4ca0d859503261dec64f8cef161a13fc4ff4d7d88820fea3c3c089081216543e48d7d0f0e16c40e88ceb099227fa3c3c4cf011235f43e187c90f0e16540c7857d193e33bc6758b0d0c92366a732c46d08fe39aa6cdc3ab2d7135f62048ced1afa36063c7878d27ed35f6b9c8409099e33b43c6963f1aae02246b2c7c90f8e18926abc5d30bae10642004ced8112164c6768d570f8e34126abc089099e10242d7857b0ace4b4ca0d81930ef6164c5038b111a0e13fc6534ced8b2a164c67284cf011233b42048d9b0b26355c3e487c31a06341c26084c90c92332c50380bd03a2129425385b10a963afc22084471d0635a4b8291249aaf164c6538193031e1dec2d7941b25a6159c2bd8a071622341c0528ab307560d4c9e24ced811210242c9878f283633b427d4d3da172023a044d74b0112164c2c78d3d1aca5d2c20485930b1e355a6b2d74b099e1024b9c85930b1e0fcc6b2974b0112164c2c78d3c9acb340426e89990801355e6ad8d009a7b10446804a1382a2009a044d74b0b1e02246674401aac212842538459035a593c2f0408988125ce404483fb080239ec2148e8c880310bc21a8e64811310042678a1309ba0fccb9c858f0832022422c89990bc10226b9c83fb1426106420084fd099e0fccb9c8d3d086a355c466881d017a18a469c858d011134f65098419080213f426783f308125ce42c68d3d1cf610dc6b288cd103a02f431480898c561f143d3808911ad284e2c9858f142510062c9858f0802284e66c8a130c121024b9c8423051a003c9308d571cf610dc6b24d57887610d46ab449b834a06b4aae85648803133c2048d5b08021e743cb849b1a7750ac28444018812356c20c83ef099e5ce42c784011332235a200c4091ab63604281858f199e5ce42c681af0f4e34ec20096b50d0655da69dc4091a7635f26c0c4091ab61064b9c8d809b23069c24e85649b031424370862a9ab7141c28281ad0f3a129a267d6fb099e5cfa425c1090dc2212a267cd810812133c284819d24e21f2408485052e725d242088d5a9b0310243c685af25a636042c443dfa7860f7a45ac8b50bc1360620484cf2e721f0c938819d2e7e360428486e10dd25d24208862a899f5cfc20496fb099e16542c88d810822339a6c0c5950b2236040ce819f0a161e742538ce69b0349c43c6878f0a164de4ba444ff875602949e344cf9b02164420496fb099e13fc2618a089b03164466644ff8b1a506c0e8878f0f261f0c2d880f12e92162427184e7094a129c2ec84ff23e606da6adc4190c49133e2048591033e49c43e48ccd2e9202f42674d3b886a11fc75f4d2b8942128c3ce8d0b835a14324cec1a70ac92336332965e900b1284251879727dd15762ae855f0f2e2012204c8cd0b22163c68488cd0b2a163c674973908122334685858f133a12841f7899914292676332973908122334685899d0b1e333c2608d0e933b16542c8858f19d22664684899d08222854b1a84dd2ac1342e4668cd38b26163c68048cd881216542c988cd19a614cc6728ccb09822684b9d8d028ac71f0c2b14cd399a6233427d84090b26110c250969d19db199450384c91a05334e46684090b2a164c66985ab19ca268467684a499a72334b9f840919a64fc4aaf4cd3919a13ea2b1c57b2d4a158a50ac4a1103a13cc20c81a711ae1592508d63509412336297852d0a1e23346694a0d832e2e22267ca09099e342a46bc7390e7a1782466c8d70a5e102428787850b2a063c50a857b0afa28345088c9f154a33bc4668b0c94231654204852f11ae2854506852d0afa15ec2d5850f0f0a063c2618ced094a27bc4db8a11138223361a988cc99db5ce42c687970f4a19949e94a0d99da13042618d152e76283a46bc50f0a5a14bc66984092e72165426084c31a56235c2da9363033e283468ec6651039334e68e8cd29a5727fca178cea91af1e3c3e48a0d0c4a02f446b4d1d8f0a063c3bd8a97297e324a204c4090906365a204d73928e2102466bce7f0902364250ac50f0f0a16440c7877b1a1a2ad4a5f8ca8832f01d40cb4535817a129a0cbc355032d13ee2ca859319c91026b9c84fb0a9651c42048e7508fe3ae2204cd9b0a6a110cb9c844f28e2109c50a840910da220426a4a159cca28546ad44098b2a164c204840b0b72000402892df1aad285601885eb25bd13ee27d973e942716542c9858f19e6336426084c31a3a565c50a453589f616542c98ce509f614d42c98a130cca332c2608d029427164c25380bd1343))))) (q (q (q (ReplayFast.packedGroup 6 0x1a142ec8e87044209142f681eb1c1e202c40888ad0cde0cec1048ba886770e5419d86ac8cdf0aac1ea8bcd072a1ab41a08a488bf70f5415585dd164217741ea83d328ca39cc0718d850b62375c0d787a107ae520c13e827f1cf250b42848bd50bf62f4a2eec3d507a6519473980e31b0a16c46eb81f9035e1e841eb85dd290607fc13e827f1cf250b42848bb1175e17ee740851525e917761ea83d328ca39cc1f585b11bae07e46c280351c02038c0eb83d703d6202c3e68207163916ee2dd81f907a60f5c2dc8b228b770f541e98bcb0b7316c46eb8d7b04ba3a022d8c1b303420f5c3f4827c8b570f4c9838e6908f635ea2cac3d307aa0b64150459387ea23ac240847d2059164638b936a809301242fd44ff8b3616742208d1a89f70064b9644dd89a22dfa26dcea91b25116e224933688331314b7c41038f62192cae481028813038c34484da87e7024c1f9415182a203e21f9c3f30b7616e4412823887e707b40cb880b0b7e208c11c4197a86a07b20c9c1cf0b6d063e7f380c72cc105a63708504821b0f5c33787a681131654044810d0b2205a41f9859319e214b4662850f0a5e33dc554819716f9022622d816901121c5c1f985930b2a04340b4857d0326143c0c78b0914462c3c0cb8ad0831f16540868aa501120fcc2bd85930ef6063c2ca87810d5204340b481930ace33bc660966f2c660eac1a98418832714b4672416987e60224b8b85ab02d215742fb85b10b5e066c3e3946f09fd05a627d80892e2e17dc1f985ab10d60044086816924e213743c6878b0bb21a642318d3a82d35c5c04485f707e616ac43580430ace4d742c6855d021a1aa43c085950326063c3bd81d10812288c4da8a8715620eac05281688b5716442ca810d19cd13ee08684fa8b1b15f4ac0455d8f8615ec2d744ff8ac21e2c2d744dda4e216c408487630d8905560aa8a12893f498421fc00f295d10266b68409090e35040998d8c88133afc0998d6887e70434ba543ef85ca0e1a0b4c1690ead0436b9c840907de1e3424f963f1b0210fc1f9810d0f1e163c6ab84dd134a178422c881d017a55dc4c344dd87de043404487c50f821b1224fc43f19a5102604483ef0e2610fc1f9810d0f1e1e3422d87630d8a10242a584018a7e14e4208840088b75d046cb43f387de0fcc22d449ba50a5aa493d445b8b1e164422d849b196a0d445cb449b8936116c2c8858f196a02243548785031e1dec46c449b87de0fce3e1845b0de204341f9808888b710fc1f787930f1e1e2c04485910b1a163c93a8d22887f04341f780890f8e1f0c1f9d7390d89043608683f32e7d10663ab93a91a410fce1f783f30f921f1c04486990b96174c3c7878d0802104431243f3adf60436044869907de1e2c3c685930b1e04342b081a508320fcc2848d0087e70fbc3c5878f01121a640868561034e0fcc253441987de1e2c3c780890d3204342b0819b034e129c2d883f399ae10fc676410d821a334c1f780890ec61f243e3810d0afa022436485931a0e34146818ca716222acc32483ab06a639841768e48821b0fbc04486990bbe17742e585d30f1e1e2c3c684010822364440e845b07e614249298d6501121d8c3c9878f0f1616342c5927502b600a434c869b0d0a164c3648cdd055604347138eb51b7a038426c94ab020d0fce38985ab07e5100668584a687e7104429f43ef8112137427f83ef0b961a5c34c869507e634ac20896fb09363644284881d0cca38121f9c4dd0b22163c684845b01120fbc34c85df0bba157427f84dd0b1e0fcc332849f2e9a343c0ce9253099213045058ccf010a036a1f9c6950d3616342c795ed0dca4a741ea81f9122a34c46998c8718ea0da41858d3728ea34d21f7c4ff09ba163c37e83ef07e62664b9c9561142a11642f086e9083223ba1f9c0890be213fc37e83ef09ba16342c7899908010fbe1f983f107de2842200d5611aae100446b85e108b220740d988f30f4d1bf626e96fa8abb13742c8858f1a1213fc26e80890b1e1bf42ae88050d3213f44cc8753083220723a9c0890cd223c237ec4ff09ba02242c6858f0dfa069c0d9849f093a57b420c87950ac213d44cc8cde8dfb116427f808911de1bf43ca87970d2e129c2088753002a173c9308d3e8ea70fc404485e10bee34fa37ec58d011213fc37e88ef08b20fc43a98d9b0bc11d4e26e858f13311bf634c8561034a06a4ba695ec89ff334c26ec4dd132a159c04486a90f0a1e042c8877b0b2633fc2bd8d0709fe340c32484c109921d4c6658a0711c6445ca0d88d11566341428786fd06aa2e1a27fc4dd0112164c2f884ff140e506cacb871708864b8a27fc0890cca164c26e859119fe4df458889950af6163406480a5134213fc69695ec89ff17c431186c489bb1e1c938819d033e19fc50492d309ba26542b3859116163334649857b09fe3352504c4c309bb02242c8858d0f0e49c4a0d819d033e068450485f109b91e1e2c8850f0a5a14bc3c38ab5199a28346864787811214b467689950af614bc2c687870be21b1469c95ec932b26542d7852d011233b466b49958b22164c67f9363132a164c50349958b6a066c9d393630342067c044858d0b2613244ca8d0313421994b4d85f12bda4e4440e4e75888614ea6e1c86b1f6135b66e184871ad9365e6cb8ec49cd7055c3a083869ccb1b84298929e91b3) (ReplayFast.packedGroup 6 0x3d442178f54a01710cc21d843923f1316e7fb91e702c2418a2afc5650abe1cd42c54af195e20e941d18b1a95e3316c1d58af09fe314fc42249a7934e0f6a7e7c7bb29a13ede50d817c9f3f4304861849321893b4e2f583f88db7197c36d4ec5a2064232750c7bd1d413afe311808a9d7b072c26592a49d733b4ca584eb58dc60caa4d0c1430ae20e9c4d04ea983865b22147d257051d31a63d783a918d24b543954ea1aa9e5aaa0b5c3ad02d53a6608f95669d1b0d241aa8c58819b1fac0664e878f1a49c2741c25926ed3a063d883dc9cff06ac3d34e7b84ba434a73cc5ef2c0d39ce37183269cd3052c1c14e49a8123924902847b200939868b482bd23a139262398e4887e700d41f94e4f8c06065a724c48d202938de0e196b29c4f0af49544e1d8f2a1e2c3924e0f8f7e5af2107c603041d38163ca876c955310b48064a239552288a1f8c31b04390fb61f883ec830306940ce81809c031c5c9e54df98cca12826ebc2930511371ea76928b01e604626dec16d060d36b686d95ea9b370d541a88a929b2f56bcad64d93a39643dc16091ea993b327428f8a929b23419c86a82d323e936366c682cf144536366c69041057240ca6c6c2b705a242ea6c5ca470a3e2eea6bdc7a70aaa2c3a6b9cd730a4614745374d73989614845334d6d85260d926b4c6110dda0a325b6c4b916d9339e6738fb0962715a42ba8b129acb1844370828c9ab715cc5c84d5783a204225a6c345066a2d3266fccdf2de612148024d41869a2cea686c5ef1a1934fe37696709a771a643664d39a10a40f415e90549a6f0b2416091f09a6b2c5c6568d0f2c42345a699cb8109762e62698c0f724f534b63e392d29a5704946784d23812e0264320445d81821172690c6b70d7a1782686c03d27460fe2685d5d514b534261eb80bf013a06da682c6110dc2109267fc4871f6d33de9a286b299e31b842844ca189623282677c4b116fd339e05e80b708c511a62348473245d337e23e96ec99af0da4a33823a88bb117440e4cd38bde371a662c0bd1a39227632684c50aea267a439d2870c4d10f62659619113a21cc21e4cbd8f8e14bca0d443d899610f20e4c1c926ad32d69a48002987730ec65a89c300ea26ba65ac07300e228b261dcb2713c201bc5274bd38dda58a25e5c54b2d512ebe2088534927b474c49e8ff0974b0bc417292848c67013c3194b978aa60562319c2250c65231e2468487118e45fa5bec63b0aa21192591c61d0dbd2c7604f863f048d2c3eb0d84e69613154499648c7918e121c2d99052918f231c00996fc918f51ac5918b0925d6121c58790b5231a462c2f4825d0266038c463927925ea464c8b882c725de459a587cb23161e121c23d8b1c9647121c247918e963b2ac48c44b0f8b962c3c243947123192c3e2e5886b00221764584848708f6123c2878133231e46246be958d08c646148c58d5b09da2aca584c487288e3cba568c6991563152c2734aa9857a0b3c16990509447288c15d82cd22f5288e83482b520b1071e0e383a701464e1228bc6d70a2e1c0250ac3932701106e332841b094d284e19c93c0941b28346c54a11884e0fea506cebd090e3a82504cc3b188e0e445e449b5a80e0ad4411880b2519269634f82a8934302a49e349998d12038ca2d418d84e6086a06ac5ed2951033e067818d01a919f63d9885510ae234445b867d0e01169e373832b065a0a5c1b245498b4e4f242a44995844a1c024c3c4d1276924f612b914a9087090c04b967c9043208442147a38f2e1e8c3c79589256524e6296862c926f07fcae349238ba21764153965a8fab1f54817900b08fe408a48ad6a9281923ce2e985cb0c4d23c616c8364827704ec471c1c327b90fb61f68fb091b3121424190088d2703943494825889e16323eac7d50902201624692348fab486c24392128f0f584c0db47859f5609347e7478188fe164a3bdc3630bb916c6240848d21e916362d884470b191d5e961848708fe40123a9c3512be51bf6565834f197917764698c908b1b16c40e792710f1e50b42c681090bb919be3379731244611ec80e466fa45e40a423792268bf717442e486268bbb113429a85dd016e09fc7d894a108be09e42e493348bbb113429a85bb88c23ec22dcc5d70b9e189a2d8d42d039e042431645ab83c24ef219dc8451fce41ba145c3d70f92199c3d342898dc60ca2104c2950649081e2f98609088218aa101c14702f908067cf915921c2093c80441eb8b62375c1ea85bb0b7207ac6bd8e01006a081c6d682011c3a35cc16985dd176908060fc83d5057608041018bb4840f16c46eb8d7b006a38042dc81eb0b7607e41e983d527ea38741008203176a0af41578e87287a38da101c1d705160a240ff820712721f52100c3d507ae2e8c1448ba483d735ec15585b11bae07ac9468e8083d707ac70e820101c236b410483d5040607ac70e85bb0b62375c0fc83691c9e0bac71b82211641080640585b11bae00d470083d5040624f41eb8ba503f2075c3e682011641080e0f58e1d0b7616c46eb81f907ae0a2c1858e370676393c17582ed1b5a361474380391c02228c4058203126e07fc491420383f2075c1eb87cd040e080c58e433b8b760da4104ce0f0b563a020f5c2ab0b7616c46eb81f903ae0f4c1ea83d728ca3614739803507d617ec6d682d905be37e41738e371c9e)) (q (ReplayFast.packedGroup 6 0x740ef81e1002a26348bd808b1b0e25ec128825d1f8608847d7497b83ba078485c897a9b0f077c0f18bd30b56099c1b1862304fd25ee0ef81e112f526360ef81e1131935f60ef81e1031245ec4c6c223208625ee883824f1f7d25962d5826704fe243648b838d0b5600740ee85d703c24a2c9cb891112f624340ff83370bb60f6c1b1885510a2188c420882f0846506472395971319177e2d582670bbe09f249ac93512020d244a94935867a0ccc47e490d9202259428a89668bbf16ac13385df04fe24341b245df87da16ac133891704fe177c0f185cf03be0d6c1b283c1078e1b8c49a832d03624a423fec1c30ff9357e2d5826703c6077c2eb81e11ce60c94b2d81a50f2a0e2c4b98355120525860ee81e11e3d2416192965b034a1e541c545db8b5607740ef81e103fe0cdc76242378b5607740ef81e112c224140ff833d1d89008600a801d046e022c8f880210bb6111c226959708c6225a65fcbd306c5243611b8015003a3afa484c1a91cfd08de486894523e2242411b49a98de2481a4d1c483202526461d48e80931f0e346c647a38f4a1e8a28bc7b30a2d1b962cd86e4930b14c4a7a46db8a221b6a14ec14f053925fe1ac8dd692fb1ef4b55441b818a106a06ac03501a925de2f98d7c8517165c145420982460822425c52f109525d63de8cbe88bb19a422e459581d61652044c0891b6d25c60448e6e92df02246af496d81123a9a4b4c0891bc1255e0448d8692ab0224755494f81123a4a4a5c0891d39250e0448eb09283022475140c387da099c2d580c2927f17b4a49493b87ea5c3a498ccf92481247e1a995dc9237109ca5e4139868a04e2489c6592749242e1a695849213173c2eb862b03be078c48487231ce607740f0955322f63c4c8218913096601d448549138b5607740ef8b4f254e258a484c5cf0bae18ac00e81dd03c2554cb5a842101024e5c8bd843b121214544c2490d8c4608dc8f88945122e0e3448d891f27f62144417859f0b56078c0ee81df03c2554c9cb890d1322244c4d18e4717a607fc4b4490d8b3e16ac2ef81e30b9e176c0ef85d70a4224344858bd31c8e07fc480491f8c4607740f0897f120a14849cb491b8886565c48d850f122e0e34991844903ba078423e8200846f0fb42ef85cf0bb6175c11b93eb285a15f445a8831a8d63ec23bad42d0313007400a8188846f25140e68237122e16ac0f181df135225f43ba885510a2207c4178831131e4edc723823103fe25c44b3893f07721e544ad832d0686079cb5a8069045920c600e80152b2e42fc223808a8eeb245c1c687b12495153e88282231e4d08de48b838d0b5608dc93c96690fce1dd411889411296250c0e593fb0f7a197c05a8859130622840ff893b0a9e12b42d4454f87da078c0ef8bd30bbe173c2ed85d70a9d1dd693c87e72cd2078c7e28917071a16ac0ef896b12e225b40e5865f016a260c0ff895f17a625bc3ba92a50a2a240a3bac1e31f8a1f9cb348974846f16ac133827d03c63f1448b83bf071a16acb3487e712621dd44188941046e250a418c91703c63f14b3487e7077e24c43ba85ab03ba077c0f081e7211207fc48f4775922e0e342d5897112fa263c1a193b7106220bc424885124960f6c3ba938c923f1f9c2ef81e3004a00740ee80210bb6077c2eb81e1129e25844bb8bd3084a428c48e8493214a247c233494f922e0e341304931922e0e342d5895b12aa08dc4ab4917922e4a7a48fd311249d246e2568976922f253c2d58917123e246c109927903c6078499c92570fce25d4118893092eb25c4256896c929f245c48f891b0426252c93c84c5095a253c3f389429237246c4a24951918e3f5a498c1dd03c23e5c4a8491b83ba07848fa93d71f9502f605e881c9233078c0ef811d023e249c5e98930922f25d448d891912ea494c48b491983c6078448f9339123125d64a2891f03c6078499c81dd1f2e25d42d581e104620e6c8a94c7b8f864ec24c1d3fb257e09aa4bac96b1232494a4a8c1dd03c231ec856491fa53e247c4a281e303c20ea41d989511cd2246a48fc94503c607844c1929f07220e9c4ba8e69123d4a7e92989449caf022472b528bad9625f40e28904a4f316ac133827ca497492c9fd9610a4af16ac133827e9f3b088c7ce525383ba07844a35227844a425290dcbd30a7124462ef81e30b9e176c0ef85d717a648141ac8910a40b078c0ef8bd30bbe173c2ed85d71ce624428fac1dd03c2094c12c90a6a3e307840ee891d1289404e23b848f2025464ea238fb092f725f4482851512f53f3e3298fcea31f02bc069518b897243428c4d6c326ca533a49fc1e303c2564a48cc919122e0e4c49f491987220e9c48c517b83ba078475c516997a614ea4a8c94113060e744b545ab8b5625428a5c5cf0bae18aa870cfb31f36088c76b50bb8f8e16d26e1c1ad04f116ae2d58dc2a17308848804dc38bb6173c0108463002a370a2d5c0c70ce216aa842c4c50aea4dc2834c66b04f121de1f688e525e512662038877110e12643c195b6853b0a741c550598bde10dcb72505589e64e0a002c68b000a1ac2829c1cb0972414632c8fcea0835524a9f92f0a067148cb1d4e998a2a3a62805c26d04fd1c4e538864b14e51c1e38387130f4d3d46b4a8f51201610d42158f60a05b15dc476501987da1cec39f96bea02b0af4a214f51a016) (q (ReplayFast.packedGroup 6 0x398c23584db217305ec2cb85990b0937ae8fa92071c650ac674a846b09b60cbc15581b10f3e42e4194869b056203ec161876928e50ac6158846b09b653242cd929f1bce37946cf94fd29d613b46ea8deb1ae2097c596529f8b361674197879f036242e4195930f06521a6c15582c128e611ac26d94c90b361da472e8e531cb613b45c350b9856253242cd859d055a369c98792f7217236fc6dd8db11a8613b409b8a3aa1730ac41568da725ee0cbca64859b058e379c6f294fd1e9613b451d4da79b460b1c6e442b1865e0aac23584db21720b0c929876905620b1c157929f1b4d0ac619790b9058611ac26d92530ed20aac6cf82b11b9a4a7e34d9472a4a7494c6f682cb1b3d494e16382c91b8942e6197879f036207f4195846b09b6165c2cc82ad24a637bc85c82c90582398c945c17b0b09494e197879f036207f419582ad0f22494c39292578b2e166c4a442ad865e11ac26d924729d654646e682ad1ba9494e76182c91bcd49465618e44a4970afc9a149ab819626aa161c2c3249636a41608daaa4970b1c1668e34858737446cf82c31ba949061858692800b17ac1858004a3e3166c2ce91f0a40f0b246e651f585660abc6f651f18c121092633c4ed217e319ca1c4b5d96ba0d241a18a8496bb28d41a28b5ca02b06d40d881a3035640528b1d1631ace10b473e517b9bce0b1c6df516d9ac2359c2188ea4821f00fc08750b3a166398c15a8e32a2c710cc2158d58a2a7182c3144d61886610bc6b051078b36167468d4cb5807632d2882c7192a75440e6fd82231aa9435e6d182231a85352e6b38d4b1ac642fe2769296a17337ac6ec848d1ae142ce15e82cf1c35426e227909aa14b16642cd8d83259a39dc6dd4cd989da336284dc5970b361c8c29e50978b3616742218d1aa11317b415e9706a09f1a243458de529be3732821c2bf29a940be4a48de6a02b39146b381311b7d404e8878dd09f5f165c2cd89490e323d2c6d481371a853d2e09981351aa13c862cb859b2a8e2e3a712c6850d121a2c98c8e249e3f1c944a44f178022007c08a4ec781b60a12762c7230a7139a60e18e68930702d432f89829d7f1c8c1b24e958b2e166c38b85389cef3aec1698de49b07360c6e28d9f057a369a6c1cec71c660aec6f6446b9d7e360c23c846b1b11360e74a84851b05387e344868b1cee537c70f4ebfa9ce3afc742848f1afd3afe244848b1b313ac61fe83fb001e171c21040cd83820332755c57311d93a9e2b484189a7f15ec9b1466d8f3a1e3c336866919f71b043924cf5a05e093c8b143ef85ee0fba679c57326dd1b0636086b90bb5331e69f8aab9fce211254acaab152a188c6638aaf0a262a9a663c51519e92a56661851515292aae6798cc71556188c67d4ea38d1617943a786350d662314411883519ad3a761658131133133de2f7803d19ed3a4e15482a505aa52ea363c5f10e321b1a743c80b2dad3a06169904e9cff1b843924e6f84ae43fa734c11f2a29384e38c93ca924308c44904de1835206840bf4dd780c655e26dbc6210c36176a6c6c1570e82508c27283869b0f15cc20c4d7d814603426b7c14702fd357e32c864d2e552296452885b1add348686b82bf216515260628026837f3f9c3b996608287050c0df8548820b12f4afa40018002001c0824c5d9eee485c21b922e964708c449447ad8e6a1db2395c7ad0c921caa44ec1bf11390336057811f00e21264066498dab8a083a4bdc60b03be17c438892752bda18f42ed460d8c1a4fe21f6c3ed1a4125ce1f68b22916b0fb445a48d787da235a4b5c3ed294505561f6815484070fb4101414787da051a4b3c3ed1c2523961f688e48dbf0fb436f410b87da042a4b2c3ed2739258e1f696e092c30fb4972495f87da5afa4a9c3ed2ac124d61f6916c92230fb4a0f490d87da5052482c3ed260505261f6814892070fb49f0490187da3d2a41ec3ed25b1061e1f681868bc30fb495d45df87da4942013c3ed004d176e1f685e08baf15140f38c5d18b113a6350854d09d1173e01c82378d16405200ac025002a0452118c945004349e4010850f0462177c2d5826703c6175c11b80d90b9e596c74392048b9f16ac0ef81e1126a25840f3910303fe254a11bc2310bbe07740ef8f1312f607848bd8961044a06267ca82572111008611885ab04ce245c0f181dd03c209fc01083c1078e4e5caef8189143508c648b85ab04ce0aac4b2827f04fa008411b82ed0bb607fc41e89170b56078c0ee85cf0bae0784481939706ce08c439183c5215a426c857862b0e8a17943458427089257e4100483d8a1e20f4a1683631202259c311851f12c5240e48b838d03c607740ef81e1272e062439196b514360d8c19686d10f2a0e2c481483d8a1e50b4488477581c21a2c41e45db92ca07740ef81e12112425c12b8f94846f25942d581dd03be07843ba908d211208c46af82370bb60d3c48047758b5625940ff8775120a08dc480834f12c124162d5826703c6077c2eb81e112091dd62d581ff04ce09f44b281e303be257c5e983250eea5ad2481c90312d6247c4b947758b56099c13e827f03121dd4486495f8b5607740f0823712be2404118834f213925962d5826712ca09f24bdc1dd03be0784789825112f6088c113910292f7077c0f08f2104423c5a4b2c5ab04ce35f44c6897b22f625943ba827e92f7) (ReplayFast.packedGroup 6 0x6d40d5817d1b1e036c752815f135508ce23584db0b2e166c0d181ab0b3225241198137221e0ab417b86bf2a610ab60068a6a8467443c2cd8597129200343cc81ab1f5e29ac5448ab3156e0fbc17b86bf258e2a0c1ca8d5483f74cd4196414382260ba417881f308d6136c3cc87910b2e068c0d5859902fa54ba029c427220e014a080c5d30d95014e8b184ff1d1d003615682b12c1235e402982cd001a36ec0808ddb1a8e367c09985970b36441c6f18da729c904066dd800d059a014c2cb859b0b3a04040a1930f220e07ec4a4862329ca551409990d682870b0c6d882d31d21003616182b1055611ac26d800d26b24292006c2cd00a635840064101858635ac1698d42801b0ac4155846b09b64d6400682cd217e0ad40298ce509da0b0c1568d8303f60404249840b009a01440a14101855a16642ce810105a6368c6d98233292d040616185990b3a040474d8233803211820fdc8611b71050ea4b8d4a82030b0c15681fb1c66525c706400d85620aac23584db26b221b4448888110e21f8c3fb82cd09da33940ea83e700a60b0c23585970b3616746c182331b8a35ac0718133005a04040288433001a136426b8abf154e01e498084570d1e12ec3da814284670ac415682ab05a617b43448d43046653346d1423380a200bc43888150fb221bc0ea83e70c06088c403820d03da18c413382332c5a3692672c2cd056a0b0c15882ab08d6136c6f6904f1bca13b4672886d1102136407193591b3d339616680531a8e10cc15a8de503f6373415682ab217e53346e444ff884e441c6ae84391ccd0b36158846b09b6165c2cc8d75251636fa087c02f059a505a029c2b103f60aac23584db19ca014c7148dbf01d605ec08740539b56339416182ad0b3a36ec6c18d9f17c213fc6d88da300a6180ca238daf1b3a00f4ade94169b7736ec1584dab85620aac23584db26b233946df82c30b3a42942768be11b61339615a82c30b3a39dc6ba8be119ca13b474882d31bb533962cb859b0b3a33946808d9d1996218425c8d031b4f188c4a44d9d8b36165c680851f1565218616188609aeb0b0c76182d31bcd218675982d31bc50b3643089ba85870ac423584db25de0ab2158c2c30be20ab4158909b0e3207ec2cb859b2b0e252471442b185860ab40fd82ab0562353434d8e1285630b0c15882ad03f61c642f882cd2b0e3732166c2c31b3a0b34111850f0be20ab438c81fb0556166c2ce9587279637cc7189243261e1144a738e2108f635d2166c2cd1b3b0b0c2f882ad0e3207ecac3951b1c510b3616182ad0e323c82161c2b103f60aac1618ded1c66398c1668dc501d635e47618d9d27b235ac6d38d0d0b663a22686c4391a19367612c8d9c9b4f0b0c1588ded1cc60b346e281fb1c660ab415587990356088c6d38e0c9af30ab4397c72326390b0e15685970b361cbc1618ec51cb90b0e39781fb1c360ac46ea82d31b5603ac15593d9058513fe02c949685870b0c39781b50b36068c6aa8deb1ca213fc7298d791cb2036c27680cb140d37ae39782b11baa355421c912510be205c2f681fb1c360ab46f58309062637ec881804f041653bc6ff4deb855a0aac1ad49bb805e013c111807c8e5f0ac4167872f1bb207ec6e682ad1bd6396c42f87cf1bee3724a4b800f1375396e2f5859d224a351c5f08ddb085635c401b83f89bef0ac416782d11bd60b0c3978d9f1376143c007803f23e2376cadf90be9bd70ab42cb859b1d8a379a4ddc2b11375369e189930b2a6a4fd24ddc2cf05a2367c0fd8dcd01d6541a397c2cf05a2367c0fd8dcd01d60aac39742c385620ad46f28ebb059e396a15ac4d32992532c85242ad855a0aac15a8e4d058638d416782d11ba24adc6d442c3855a0ad472682b11ba20b4c6dd8da8856f007c12442b5855a166c0fd8e15056a36a40d581b50362068c74a8e450be21a6c155846b09b6165c36687691c6a0b0c9478f4b15120e8435342b58be20ab40fd8e15036a06c42cb859b034606ac8878e4b1ba218bc6bb825d0e2e1a9c72241fb855a0aac0fd82b9056e0ad46d389bb202636a26d3cdeb1b8926ee38c931d02261c642cb859b205d07ee14382ab1b4e07ec089953883f7369c15d82bf050e0ab415581b50362068c0d5879f13760ca47268dd10bf23a5472290b31bee07ec93e50b3855a0aac9478d512992390c8598c671c7542ce15585f923e207ee00781fa98cf10cc63349bb9b4e582407d828708d642cc26d49b9937626e428989bc9b4f0a1c156846b09b6369c6dd8da92c1242ce9778d829bd739340f98dec9b7711ac26d817b2a11369e1568e351b56369c85981f31ba9369e1568e352a3639742cb859b0e322522156c2ad05630aac08942ad9bd60ab474a8da722f50ab66f585f11b4e0ac41a18349065e11ac26d81b10f3e0ab4a7583290c5e1c5c6c78e5d1d82097c5264da788d6136c6f594c905620cbc0d8859b0f3e167485c920723ea369c16082ad29d6396c19584ed261e394a6d3cdeb299242e4158920723ea0b1c2cd859d1b4e4c3c6dd84ed1b61481e2ce8225044237946a384ed17c2376a85cc2b106860d242cd8a8a9bd70aac9298deb01d64f6485c51f59bca13b4a7e50b9a4a60ac423584db23ea37b416290b91ba947d616482271ad50ac6155846b09b60ac492991f51bda0b149ac8dd4a3eb0ac492982c90582)))) (q (q (ReplayFast.packedGroup 6 0x140c9ed4d21824603e24bec4cb12f934261c896b69733244406d48a5914a573a5c0c1cd0b3510f60e280750879288e5118d21206d2dd621b909096db08ac7cc92a2896b2dd425a89cb16e614d45b644b5899612d44e9853516fd2dd65ba8b9913aa12cc29a8b80933b25ac7c744a988b21cf44ce84a899ef030c13c4ce585664902671c06100ba06da64ac1a7258247cc33484a696b341bc2724b0f8bd64d3255fc2bf2a992a9e1e892ed1da50b3601f82cc93d7031c95649bb85a64dda4d5c64d0c9e338a19fc5ed057600e4a22833f11962054a59497b92f626964d28137026640d24d2cf01026a3bb24bdd6dd1e1d00360068dd6920700344bd460d801a183243bc00d10ed1c1e006870691cf0034b0e48e1801a3422440c00d1af521c60068b0e8f0f00343c3486f801a4f8a421c00d24dd20f60068842900f00344d2410d801a04323ecc00d2ad51f5e006961a8f4f0034af6479f801a48fa3ccc00d2da91e4600695708e5f0034ac4469f801a4bca347c00d25211676006869e8b3700349ff40f1801a03c22ccc00d1205165e0068fc089ff00349dc44db801a4aba235c00d11c11086006931687df003496b43df801a20f21e4c00d24e90b9e00692a0859b003493542b1801a4992156c00d0f4d06de00681b6836b06f41c983df267506c60068dd7084106ae36593130d89050e30483c8801b00340a1848108fe36620d1c3532765050e0068ead091a3622006c00d1ce235fc2438e8480a7174c2e58628801b511c0d1800d036a3562006c1a30362359c029832f0f22165c2cd879f1e3e050c01e81a300a60ab411095210362359c0d5800d2992358ca0b885f10d221fc3fb954b1c1635346a182e70fb10ab60d181ab028600340da8cd31ab106d623584db298e068c0d8868f1acd06c6166931c8357109c3eb81a3100e359a0d1c1a3084e1f5c0d841a3836251ac0d881a300a6050c11381b50356165c2cd859d263a14dc31195431d6506ae00680530286089c73c8811115a17bc2cc859708d6136c2c187450362166c2ce81ab263a14dc37886230d5a550c34293191d3d06d62cc859708d6136c2c187450362068c0298143044e00bc006859b1d12387c2f681ef102222b4a6186ac83631e7c029832f0f22068c3928143044e003423584db0b2e166c2cc89490b06161476183ef02b617b40d882b11b7e509c003924883631d14006846b09b6532ca698eb71cfa06ae3448cf6834713fc0d181ab1d2a39f4760848d1b1d06ae02394e711ce3b0474b846d1d49068e23584db0b2e068c0d585990b0616143b4817c8287014c197814308d6136c3cc85970b3606ac3cf8d47036a379c09b81b11b3e1cbca758949055a375470782e7070e21b65448abd072a2a0a397c143036a379c347c053065e1e442cb859b0f3e3c7a0d8c1431a8e00b40da8de70362014c09b832f001a166c3478de51c161fc43ee863323ea2aca0dac1431a8e014c0da81a30b3a4c74397813110da54b4a738ddb1ae2036c6ee94e91bc521b6378800d1bb2425c38b8ddb1bda10b482796da8e5f4c7437881431a8e00346cf90970e2e37bc6ed8ded1bb2413c2169708856b2ee4ada8bc480a7014c39782b490c3071436b94f2856b0ad47528d8f090e3b021f7c427220e45b474742b589fe165c2cd8949100e0ad41f74807884e441c6b08d5c8fe71144304862689ff13fc15a92568fb300342cb859b18aa314c28a82ac89ff06c41f744d7992a145454243ef8b2e166c161cccf1996145454b41b1884e10cc21d91071d15014e0da81b1034606ac6a88053084e1f5c7228433220e38ea029c1a30362014c0da859b03560b0c3eb8e4507de3d2ca648a991c86441ca8242c3834606c40298d510286374400681b50b3606ac2cc84d71e9639142248e391d2a393498e86f10585135e017800d036a06c40d181ab09ae38e427f87df0fe61124722868f1c0e390a347c7910b2e166c3cf94c91e3d13fe01789bb2a3e014403c8e41019635da26bc00d0bde5c5472194c929be393422b8e1480a7050c6e88d51036a06c42cb859b034606ac6d480531c8a135c29c44d9805e088ca1244d79b52532c721802f001a1bc438b90971bde393471d8e390d1210b4954405388d6136c0a18dd10f22165c2cd879f0a1e252439294eb1c6a135c71c8053001a3a0c6bb44d7a9ce38f4725846d1c81115e2f5924a87df06d40d887910b2e166c0d181ab0f3e1c9492842fb8bd62d62158c137202908ce16e811282870ac495b82b1001a11ac0da85970b36068c2ce8143263a14dc31180db18aa313c4f592e118ad050e0a182b1046600343c885970b361e7c3928949202a29aa158c1430b2e166c15882fb28ba14e44a4901515122aec1a88a3885f7050c119879f0f221c94166c5970b3614dc15ac623036a068c76342b18466050c00685970b3616646a88e4d056214dc29c84270de2112471c8031056a36a4161d6db0d0a1a242708e42856b00341718e2525510ac61198143036a06c43c885970b36068c0d5879f0e4a2524722423382861e640da81b10b2e166c0d181ab04660ac417d83ef05ee3a546d48e351c8a3d2c4a48a8915662adc54186bf072a4b1a158c233028606d40d881a303563a5472282ad221e3eba119ce95056208cc0a182ad221e4052158c23302860bec74a90151b7e359c17b8e5d0346) (ReplayFast.packedGroup 6 0x3eac82c8fbe9d2f09ec237942d272e36d419d894883132f6475c8227044a06247894de7a72e2b0c74b8de70dda0d947f38ded065a39c6149894705b239c26e5cd851b96563c6f44dcb84ae09746e5406381b211bc48e86830d0236d41ea8eed089e58f4ae8944704023ec43c084632ab22df4acb806305593bb62378db5285a4e5c77684471f4721144a44f8b87aa176c375859d2cb53bb666e93969b6b234c1b18bd888df09ec2378b1d1b374bac7d8446f9dda3e2c13d8b1d198a36d42378d2988923ec22ebc68b21ed11be13d8b1d198a3e2c7768db5285a175c7d1866f105234a495a8d9b1f5e088c7d5846f21dd3ebe7df846f225d3e8e30f861903c21a0c340949f0636006471882429a5334a423684871f723e8c1118ede9a5334a412e8ee11f33088c7dd45d7a85a09ec58e8cc51f163bb46da861f0c32109c50d85d69a9b3ddc11390fa996747bc6a690fa959343cc917825d2039175e19d8b1d0cde2c744148a951e962c740f086830d023e64a4f80190486091c718863d06420e1c1c68cb30776175c7468d29095a29bc1a58ac89a5343d47d2847b21d532ce65984ad1a52193c6cd81371ed352445464d9b9dd211bc7b44d299b3634a2659ccb31f433dbc11390f49967268c3278cb31b360d3c9b88ac89f334444789846d090e3ee41108fa29b6b2c74b1e8245048e21e400c80db293e52bc0e88de70cde36d4742853c9f1709ec58e88d306c63d2e44a8ec09e3f3c7c789822304ba3eca44ac89523853b0e7618f9b1e43097c85e4f1f9dae3c0412e8f3e9ddb09ec766cb1d23253b1612c8fee9d87096c12e8fe29d8343147f4825d23913aeeb1e95d29d673acc7fa4b718136009a41ec243025a20f251acb73146a14545b84eb787a60dd41e483ef060536d61b28db49d6711ec8eb4eaf9d5e097c12991489d5f46ac12b91409d5b07d492a85c90022118a752c45f28be118274fd1ab1d373f8c246919e9d2f4e5c19d8ac2868f28bc519834714813a567878e9184ba3b925ecd1011d22095c5ec4e919f3609447e14e8fa39e3a2e94190c886530b7417483289d13003c9c54e8582561bb4149832c9d07181c3774e7d864a234a57ec39107522bf273bc3a707660e6c6404e71ab522bda733c24504861744b334e638f821db272ec7a70b3a0c1272dc3a1075a0ebc5834d8f8d460bfa6b5cd8f1ad60b2483f4ddb8b3a257a6eacddb1ba939666aa83c296ff28f45bf8a3a9ca7148462a4e518dd60cb2726c6410bb5392e71883c49c370f1c70d83c49c8b026c1244b63946614545b1473f8e7e1cec6db4d9d8c16338c6ce4e438c2e35541ef83c49c831ecc3804e3d9e66461c21691829c7717ac2f795ef21fd38e614983c49c6b1e743c787249a6334c49424e338c12593a718c3d3055a352e1738d4a9c5319044b54e2588623dda62ecc5d1c4a3d7421a8f6e9c4b10e421d92109c4704cc79e4e158f2a3852710d1b91e7e10b48df4e1fa1be10a4873437b86f620f270dc2d5071511e67f491c108f2471a70ac6410dd5384e3a095e0938f271c19a89ac825b00640964e0d8fae4c42031c063093a06da705c64b19a1381e00684229bff1d8439a932d11d137ee3ca83790659375e3b08dd69bef1bac1564df3a19e42c415f90349bdb0cac19682d506c937ae3df87989bcf143cb484de5884208726f1c31b055932ce6598cba9a971cec2ed4c698ad631a269ccd391a9642dc87e4cb3952614546594ddd9512329c28a8caa9b4b369477d81351eed376e97d8ecd026a3b926ecc0f12621375e3b382ac9bab4bec76b447588ea41da6e8cf891f2211cc7c54dcd82f22b362d681d2942f193c56646eb8dd61b9c2ed49b9942e26e26e2c4c51b89372631d82ac9b8b131c501416d8c7e4c1c360816c8e2b1c2438a82ac825b007c0964dbf857a3f6a367c59d0d9d0dee1bd81b689af135c64b4dbb8e1e1c841564d7f9afe36ec7a284291e8536ee218843723a936e648b85e11b3d140e8d28f35086e467a031c0630a0536d6837853c9b67535c0834db1a4d23ec2048c091297136be7c38ff31ffe3f54aa693291da536ae48b87c11b5325843b64da7829659421f8c61307e1369609b81312105368e79a96c12351157e2af85849b3f1afc3df876c9b3b08740a385df036d36666cc83a9074e2c6a6ccccb107662c026c7cd6b207525e64bc83649b13567c1d383a915ad360e09681b69ac7358c8f54d7fa3be3d1c21691d89af71b7c1ef4547828e06da0c8c1910a8d34ee2fb8d3a8c4b53b415181230c4935e62f0876a9ae3235c233491b923635c23e5c3d307760df43e5872e9ae735cc62c456182aa15826bbc2c7059643f26bac0ef025935ae16382cb21ed189675a832b0c0e189248dc91b1ad62fca48dc91b096e30126b8d63713cd0e2638c862b06ca0d8c30383889ad712ec5fd47a18bda00e4a6047938f421e4c3924d678dc25902203c40716e22e4c28f8a3a880f101c5bfc5110a2a28d2203cb73080e2dfa6b1c2d320c535862ce82a48b9f3abc7118ddf0b9e36d26a1cd431ac24044127915a9ac3094412e8fc89abb1a04b2f44678c76119a2acc559121135660ff87b1066e5b441344b6d866e07fc5b64d5587a640641564c7989da038c3448c79217d354612d8d4d84b240a26a5cd3905a60aec8cc4d479f7608847f44d439f4243a412b90a28a07)) (q (ReplayFast.packedGroup 6 0x3ea27a2c25304b242aa679cccf19aa33cc6494f079e0e108a5aaca3d16ca0ce45aa4b6396c62d925cacb95148614545ce4d8389b6360a796c1ff1c8d3c8e2ba8ad29e3f1edcb4c4f079436003214fc6ed02564a14afe85db24560a7c1e14efd8436286c6714eed80321092766c7a70d893a761e2929d0b112a467468e9d06860d2c5484e9d98b20d541a88a64931326248e384811fd9260e0ff89829d2f199cb264e959e9e3d0c77995a51e5939de48b83ed0ed939c69cc83629ccf450485e8251235517e60ee85f90d8207d2712c32b065a0b5c1b24e1f878a0f1c149838a9adb0cac6b6832c9c2b385477e82551e053856128825b1e45251e02896de8f0b251c3c2825304b242b26e5d02121ea09648f44b83946e2e0c1a98b5e9aa33ea46a88ff89b5f3e9412d8ff699373f0c12a8fe29933171c2e986c4960b00b474e4afd9b5e439487984331e152bd61648cd295333d142178f48952b0d8c70a8dec924f055c2c2477b86aa0d3c58244ed8bbe0d8a249c355069e326a1b8c3c7078a0b54709424584aa42f2031d149049a46aa010c371048a4bac92d8011001e09ec9c580630c46249c010877b257a5ad430e86170d022bf475a8b4f19210dc66cd824580c6188c4938021048a187430b86830d0209ec1b88c9906e2399c0318623124e00843bd92bd048a187430b86811b950dc60318623124e00843bd8a1b257a5ad4122827b06e21c2c3918af517b21e445a7938b1d690dc603186230c3a399c7128e1f07fe09146a1877b1d722474493802114364af4b5a86170d061a0413d80c9285a4e5c04084ed0e1a0fbc718887715ea235c3c895a927160f0c54a84d70556124cb6683710266411483b8a81207113b67338e2500c61decb5a8081048a4e5ca168d431d72247431189270042187430b86830d0209ec5ec8137169e2a5451a8a990dc61e64b2d8493044e13b446b92cd21d9399e0318623124e00843bd92bd048a554c57a86e30e1a2d3c5ec4e2580c6188c49380210ef6286c95e96b5048a185ca57841d0f221b8457a4e1f8ef60914acb80630c46249c01092bd0c3a185c341868104f63ec464c8dcb8e1a0fbc57a8d71039a026406d4c9999322f62493c77b257a5ad4031861d0c2e1a0c340827b124e0774975811324b6003c0088013008a4e2c59187170e161c8c4218e310656201c1808e432aa62372591c61d0c2e188c34186811ea252bc2118cc50dc233c41568e3110ee1a842aa863b0e85249e3bd92bd2d6a0914031861d0c4609ec48e8eb9086210dc21d8d4304024e5c7f3870b0e463ad45ec8189093e554c57a8b2311ea0ce44934af58c3a185c34186811c6221dc721892d95ea251a3bdd44700c624b470f8be1198a1dec122861d2a56188c01086170d0257446e58afd95fa0fba70fc0630c461dec010861d2a56091430b86830d02565ca23892d0e1a3ec4ae88d711b960ab2496d44700c6188c3bd82450c3a54ac13d86170d061a045ec8e1f1f610086010892c9c3f5ba464ccb4f0f3218ec7c5477b848a018c30e952b0d061a043bd8be1198a188c30b8d650c3a5ba4ae894471b960ab457ec8d70c7611923bdc24500c61874a95891d1a86511c203c4290401091613d8b1d1b3609ec340868300c62c740f0861d0c2e101c3868e31048a18f415691932579101e13d86810d06018c58e8cc50ef6187430b86231d9a5ad495e8afd285a02042038c9926162d3c7478a35152a3c7c7cf4c9983c21e6431e8f8a880f32642038de79bce488421d8f649bcf10bc7124407a39243d490f8f6f245e089c2034c99993236bc12e8de7201e10ec76e4de7885e10c474a4dafad4610ec2178f0699332b2464c843319cf3c2c12e8ee09933439412e900c95fb078430e86170e16210c718863d04891dee0f086170c46399c20e86e11aa911be70f842f086a4362031c68304f611bc03192eb022656642fa925b05565ad450d800f005201149c5877b0612339cb0482d705e20e0cad4832d283a1e54315876d084e2bd46d78c9915fa5b4a64cc7db04ae3262673d25b008a566450d96b502264bac19583250f2a0b9416e82930eda56a467396d315ea36d67fe8afd8902477257ace7715fa2bd41ce8b0699cf1f6c673847f1fe6347e12a8fc699cf095c12f8c99890245323edc7db04be09547e547db9fee095c8a7477b80c64bac3bd407ba3723f9412b914280c736d46f38063257a1a0c340827b1932186430f84430892565c03d87db03be4e2c18d8019055a237646b84671f611f6e03d8365055611bc0318eb91bce32642248201123a0324776407b88de018c75c8de71932110c6a180510892080430f8619084e36d418492bd123a1a0c340827b01922f6403d81df1f163ec4240847f0c763eac15682270bde237419082af1fbd01ee75c803100a2062403d847f0fb6205c10784811f7d32666da8de708de018c75c8a1b2d6a247413d8ce7040e18247f38201086e3264376906f17a637b47388364993314f464c841c99cf452cb1e8db51bce11bc0318eb914365ad448e8d430862339c2f98def0c564cdc375941d065637b41b289472b52347a673d63d0a7e074467380da9b6b11bc6da4cc78dda331c17392b89bcf11bc0318db5123a3ae49cb843b285a286cb5a827b0192379c74b8faf040e3e8a7d7c36505563ae448e820108a23f9c776c48108fe) (q (ReplayFast.packedGroup 6 0x173c3ea83f70d6a232c40a948f1b2e37a2286c6bf004224844728e11077e0eec3a286170c46187434087c50556383c3c989730dc22ea4318942d04f64c2c3408021106614345cb4ba9a5d649841ff8013100e5a5a5cbc0210cea3d4462e8423001e496caf195ef291a1906a3181f08a1b036406b95d1129a20f46c18b970c8111a630b86230d021f14010892108d250b40e8852f0e1635541e2937d28d6143406d9553016e16ea286d42d28d60a34ae88477ab2e16ea234c7c50d02008449084690e1635541e287170a1e09ec98586170c4618740338ba928d211dc5f28c952b2e1e2488881f72d6a4af47d880131102143264ac1cd0042554c3c496810fd244425f2c681004256644a68c9117ca05ecac588eb17d3565c3c44be58606201c0fc8d8503d608842d84ba988d2188c29b4aa1964a28b419c8b2090672c9c5d58bfb179e2fdc5278b4f03fe1454889471b886a10bc8d745cf97c62c9c5d58bfb16da2f3a2b6c22704423c72234c6170c461a043e280670042248423486e10e4a1b04676856d10f628322b6c2ad0c763ec2234c27b2616185c31186810f8a019c01089210ada1c14aa086c119da1a9c8da8477141a428415684690c76178c896456d84f6185c311861d0d021f14033802112421e4c3928e1d0ada25ca2c9c45919890dee13d80d901ae3594ae8894d2b2e59946c1837b02ae1184320456da61651a45fa86a7236a11dc2b6858b0b261d5c62e4593aa561d5c2c990a08adb07341dc883d0c8215b47838f508adb073406b8d65129a32546c1453d9066391a23bcb2f164a356c991442183f21082033c5cf0042248403383c10f220d92033c067002e0084490853d06c60f5416a82e905d611dc38d85cf0ada1bb434f8dd712c250bc29f456d8a761f041b183d50a1e0cbc0108921089e11244b082ad0dce15b40e88d3f09c22c0a2b6c1bb0e5914f63918476856b2f145e18ad90ada0ad223bc5cf285a06ec03387c1065e0084490827b0a7a0d941b1953b002e0b541ea8aab152a1cb43ca89610e661d8439a88612b2e1e2422f922f245a11dc91148619fce1824b1c84228e5b1dac15685670da22184aed94fb183914f63e08021124214f41ad80170c4618743868e4300422834a16887a8b9f019c1df836500ce0efc010892106b614f61ea86e310ed11c65f194fb17f5019e29e85cf06c60f541b2847100ce09ec3968aa1285e07443e4853b0dda5bc477e86631d392c0e50d80db009634844884aa180ce11c42e7853f0e5b0d8c184836505aa0ba417582ab2a7609ec010942d15562b0c396827b198a565c58e8fe71f7114f62e7836505aa0ba417582ab2a760d8c2388067154214f437696f104f607341ea860b1df92a8613d942d15562b0ca1683090042554c396c78921e648c47b69079231a17b4aa6802f2909173e2e78aa08db7293403a8b248b9f07342e7847100ce0cbc010892104f61874391870d0c2e1e441ff942d0786286cb5a92bd2aa605fc3c483590362142c2b386db0e5a3ca49b7851117d1173e01089211606173a36dc32f06b20ee439695b317d22f345f18ba90db62f92581c471257a554c340861d0c2e0fbc1f18fb08b9f1e441e2447188e2019c9ef447180ce09ec23883c705aa2c0c1b185cf0a764e4c5e945cf96060d8c23883c705aa019cae8832f04f650b45558ac30b9e3aecacb8e4906e21182581c47115430f1401089210f231f14340870d1aa911c606b80d900ce09ec238879106ca0d8c16a83d50a7a04ac5e981b71fce32547d8453dad4214f2381c1b702fe046c2b387028f231c8c238c067065e09ec010942d08e20d941b182d515562b0c2e795970eae1e2491745cfa85a2b0c010806919be09ec7f38d691bda046c5508be688e350b4033894d01ae0364af3832f0042248437887c50d02187438c870d1aaa185c1e182eb05aa0d643c8959708e2590404081af11023ec2238c789129a173c3c482ad1b060f8c0b98471160633ca3c8c7c5285a2f8441f8cc50f2233c4440947b1bc11e460d7957f055a15442c1472d9762301432f872c80cf019c224862306ca0b541b1827b0f222aae5558bd28f2350b4311836505aa1e44010892104f62a5434086830c3e186472583c51c621e5450d866f163a0e2a725c623152a1e440108a1b06ca0734175832f02fe159cb908860952b0084287942d0a891e46a2380668e5b307c5f58bb1165e304c5ea8bdf0f6207fc39647039f562a845f587af17e1019e033862306c9019e17582e905aa3ecc311861f0c321c0c221836307aa1a0c34080211242012c50d96b5152a019c3c8831b1c952a563408021124209ec9c58a95163a3ec254ad6b506c637b43ca85a717a6286c54a8e1b039a35bc06d89111be23482381c27b1f6611447f3942d05d20bb416a862305d6109c010836317a61c0a7dcc36314365ad4aa98ded0f2a386a7d9c2ed05d20bac21380210c460d8c2278447285a2114381c5450e0521862a28beb17d22fbc4308a4c9f5f02740134fab95422fac5f28a4d095a4d52550d4fb15411c0e3ea87570e06485c4dd90fa95431ff452c449389262a141a88aa098fb31f41cd8b009f4735b41b14f9f843600646b84af383a2036a577ce5b15de0ea45794f65813a360a576c391074e2bb222ac74108a93d261ea85df004e06dc079832c9e8b5c747a28fcd049a) (ReplayFast.packedGroup 6 0x2c8c38b870b0602355440341eb8a065a2c88641599d3e02dc6bf8fe722222dd4093cf0304423c62045d4470c462534ae8959904f64e4c30b86810f8a01dc03380211242049c0ac842901161b8c4b2906f1ce6355401f828d0fb207ac38b83068117019cacc80770c46049c0ac84292ba209ec9c986170c3a1a0401089210116565c0f588dd108510a60fc82211ba50f768f48ff7091a47620f5c59308de088488f911b08564462045c06700ee188cacc894d00d21a043e28021124209ec5f0883f1aca016c6628cbd1aaa022c01f81eb0e2e0c1c1509165178a2ee45d18b6d176907ae3e287250dca257c31d83c91cbe10fc72a4159a34a42f48cf8fe3235610d421491a923421c5cac58143235a416c49f91a6824f188c03b802117c6293c1a78c90816f2f8c1a78a4e80ef02dc0ac8077065e019c13d8021024e07f47f393372b2e17cc6bf83dc824f01dc05b80b92c7a05640338127213e58f4093836306ca0084490853f0a7607445e9829505b2036c48894690095049e1b28363004224842fa96b50dd639c205cc0210a1e50b423440b782b201dc05b8021124209ec30f81fd03f24c2c18d869f12c2019c1b2827b2716003c92d80b9003600640fe81f926161a0c340802112423b34b888111039a286c6ce40b788e2056403b80b725d61144b5a81131ce21b4428780210ab102de033815903d611c430c861f00ee00844908363016e1bb45e9940d0d3e235cb5440b780ee056430f847100ce07ac284844906c6049c34186812d6a0d941b1850f00ce00844908539016e0b6419686d10ab3294c607891f17cd02de0e880db016e012c0138295060a2c0c7668c7b18711426033815908e201dc84f8021285a127a267c7951c51127e1b188450a8911c603b80670886081c238942d004223ea0acc07704f6036406b86810d064e4c24f8159099e4d7c1b1853b0dda2f4c095940d036e1564b54415980ee127cb1e924304f64e4c06b80d917c2182441f8cc50a124d7caeb84f9036e0d8cae8894d0d3e35b42ad87430fce0562284c077099f127ca238067004250b42348470893f511c033844f088e0d8c4228a9508e347947fc848123b50f765ff8be317562fcc3db8e47257e0f7221fc47f090e3fca0f5c1f91aa6088c6e940778f8a0cbc0338021124209ec340861d0c461c8c3868617285a133c03b835b198e0f543cc887711ae07ac20e843f0b9e2a6421d843123c110fe5fd8c0117f21cb42b5847083d71f14340879907aa188c010892104f63314acb863b1bb6218203bc4cf0e4650b4311806704f600841ac85090f0e01dc975925b087e35fa03bc02104f6188c391942d06b214243c386172ade133c30e8067019207ac24f8afd0b9e379c54c85e9087601d403b911e8b9f3d1c8f2843323bd07ae15584cf0e461a0403380c903d635fc2e783ee8f0f2f8c5d58bcf17f6260c5f945cf8042248430e861711ae188c34087c5295e107400d88711acd142630b84cf0e1a1c8c31186810f8a3314acb85cf24b64af4b5a800f0026108c44085088b9f00844908cc50c3a019c26787190c461a042e792bd07de18ec4af86a307fe0c122e7c0211242565c66286170c3a019c15584cf0e46188c34080c903d6173c1f7472d949e2fec28a8bf683d707e46e98d531caa41640f545cf91ae18ec45a84650d420064b5a8cf10845133e39180211242185c311861d0d021f1413d95d1099e0d6c6638799107e235cacb84672325133e13d802112421e44311959900d21c8ca16870d0e321a043e2806706b2173c2679597288e1e242c9d1e523be10ac8ec44cf929a20fc02d808b007e0c144039465099d0dee5dc8bc92c422b620d0c1a51aea1e1c18240678fd200841bd850d00ce0684089859311961a0c340827b106220cc3058efd143606e40e881cd078e0f0434787370dce1bb41908a950e5a17c40d5483380423c4c888850d090e4382418c02106f614342c981a10226019c13d930b106251a4224942d1751164e1bd944710650dee0d0806702260dec2c988cb83f22e5c11282211a89164e34087c50342008449085930dc621dc72c459386f60684089806704f64c2c88886170c46187434080211242232c4728d7b07be0f244219327285a1e242c987e70b09232e30b86230d021f140108921078e0f0c0e6814b2032355442186e1285a381c5f4437b8342019c30b86230c3a1a043e28021124209ec4a6837b0dc63e2c6aa892286f7044c311802106f60f4c0fc83c3078259a43f387891c7e08846ef437b8c46253406b80d90c2e187434080211242232c4728d7b07be1b846c1837b07820f240b9932691971f141e383c3029635543708d8283431fa40d09469119506864658449285a0684033802104f61434603833b152a32568e291cf090e3faa603c50d0892511c975930b17512f968888f1308fe26a25d4c8fb2dfd2e5e0fc8d4f0446373a4d4d0911e6d232e0d0883380ce0084418c50d19211fa60108b2a8a1b14345f7834f14b914361a88355149911de5d98e47180d11a64d496bb280906860338021124209ec3e286810c3a185c0d087990dc63e2cb2d863b05c220c470e43f7ad6a3ad20d9c03f2e19068623486bf0042248447286170c461a0415580670a1a210ca3581a103661fa495e87450f8a1bc413d802100d257441fb8d3f0a5e0a3423b43f783d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12147f247e79af60fb43c9479181e606da3c4c51f00ea3cea3c3cb5314711df630b87c512e633ea3b7c34f066e29e238dc71b236610ac8dd472d931246da37fc5791a251b964808e4c8bc7239473145cf8ae615d4583459bac622974b2e8bee8b2711ac1f6458192020ab22b5d39320de20fa2acc3a306f514f647283ee88e30e6464743b18f820eec39b8e630ede0b6c493931287470e8c1d88bf08117293452c8471011514262568ea0816f293452c8787016d0dee1bd8bc48a07447486882231e8d011602294da88ef0de4151446f813a118221ac61f0bb510a6b2a8bc4874b0de416a87d884f70444b88426b88e229320ffc3c717020f0a0c8c50f108a06420f5c3c70786565418a859a8353362c5e241918e5a07ac2f18a5881730d3c19b8a48816f14f4419936e8117293c29e84bf26dd008601087e880ef1e9c9e540678726515a010c02117ce01dca16850f285e1a04033838d0042248405b85810352022c05c81c3181e5acc3548e630e6e5c7a05cc38d0ab20e9450f8c1514b902de03b942d0a1e019c1c68021016e14342b580b9032210a42388075038604ec13480fb10aa1fec40f88d1027a08b4115811b03ca07f460796252e3e1bfc38086a90da23e8c1834191816e01dc010850d017215aca16850f285e159c0e8868300ce056c9be8a53038609a442a88590ff6207c468884f03fe30046118c1900ea1bfc380813b027a08b43be925d032107fe1c6839517ea01d409d80fb17ba052c0be40b9804250b4296856b14a6070c134885511a2303caa48c08816f008403386830d02248403b942d0e1635543c3834f0e46445c05ad4691921022e4728e630e2e28341e4407783fe1a0c3408067071a00844908077016a06a405b81bb04d602e413d856729f6022c57d83a58d520b9e39b8e6284f70e343b787710e6e1aa4b598c8884d70e3430b88e51cc639dc38b870507920b9c5068afb15ee147c2ac41a98a1a0d3c1a1861d0c2e36e452340b7816a1f9c3418067071a4ac403b86810042248413d80b7017210d40e181a917622fec60e846f00ea1edc49b96b317aa1aa47318ff1265a25dc3c48be11ecd06a63c48ea0816f2394731871907921e2471f40b580ee019c01080b508521b94238851f069e53ec23b8ea0816b019c1c68021124202d4286834f06860cdc3c38a47149240646d340b5839a01dc0338021016a02e413580b717f601d41d240b7804202d42b5806700ee02e40d440b580ee1a0c34080670042248413d80b5038602dc5d88bfb183e01d41ca8d5917be2f5480c8798816f02d4341868100ce008449087bd016e06a223bc4bf0ae6300205bc1eb0a3e1b846008d550a0502d6341868100ce00844908a590f0e09ac6aa86e103d501de3418067071a008449086230a1a01dc4b0876f1cc6159c35488fb011753ec52c8e37183901de01086230a1a186430f86830d02019c490856b016a06ec372826910aa1fec46880b700ee022ca7d836307aa1bb4718869f11ae2b942848c8c80ef188c010850d016a019c372856b037609a442a87fb11a202dc238882f04f611dc03b85cf06c902de010806708e22a542c980b729f502d601086230a1a019c1c68921106202d447d8790816b186430f86230d061a040338021124202d460f8363072a1bb47188bde90630084311850d00ce0e34490846f152a1e42417c0210c4614343408067175e11bc54a92a329f621543fd88d1106211c405b85928cbf0d3c75045e383d61464609443594b2293c52884b31d4106a61c694fb0ace10d4a1492450352178a135c38d14b21e1ca7d814b0ace50a20ffc02117cd022e010850d2546214441794fb00ce022c57840b78f7a3a640b18ae915d61d44a05408b80ce09ec01080b727ce022cb15971e816b0084286827b183a2ec452c846f0f6e070c9f38269180a214432f80b5105e09ac0fe81ff20de2f52419c4ad14a120c6033838d004224843c8453d8ae6297a23bc0210a1a09ec287854506764f9c03b8c1d176229645ea8c0503fe14f497e4077a546214441784770a4201dc522447797662f5c0ff84768f2353ec2b389348f0f297c1ca8a4a8dcb58bc60f45e3839a0e3403480d7036e05341d294fb0ace295c0c280fb02750e9652c83a5183d173e2878aab05262bec2908c888a8f073406b8083010a151a2c9cae30756305a2b5c7b70f62308a237ca9504f6008460e8bb114b2304c23787b703861b5c134885510a2222c468882f25e226542028e472b2e30122acd5bb143d11be60e8a5918261edc0e1811f273d0e961d283ab0f620e545e28ae7027611bc5ef450987262baa281c39517b511c652f83ab143d11be07d9400886b286ca14442998020eac56f43a3874a0e8c57541eb8e5a144428f8a54816f159c1c6940f1b1a5c7a045cbad1806178c723407794a23cb4524406780422cac0f5808b00ee019c13d80210a1a3cd48d58e9b25d617cc10390bd044644349859337089202da0f5c08b00ee00842868159a88e324205bc845152a46a2045c08b0c461874033827b016e4bac0ac81271a924e2a093c127044e089484741598116185c30e86810f8a01dc0338021124209ec8d290bd1e6a46ac111910d26163f9c3cc95971f3e11b48d140b78116188c34087c500ee019c010892104f60564089925b257a5ad40078013008a4e2c75a81eb016e) (ReplayFast.packedGroup 6 0x151e05082eb04f6021404180d901ae0084223835904fe099c9fe85ab0a8e14c4370816901023e3c0d2809f173e168c2c68d6f0a96117a2d1c6e1002e1efc4b382ac8b1b0f1439f8e1a8a8f008413f93fd06b2021404180d901ae099c2d5926902aa2e7c0db812d08c5127e00b8dd688974bdc13c437bac8a2c52166c4af19d105560aa846e856b14c4422427b889a3ec2101c06903be078c118892911ea2f4c48c89330ff906866538caf0a362a2205bc231125d0286042808301b2035c48b80a1016e0d941ad86e316ae06840db85df013e464a0d0c1a5065a09b42ea938e816f028448b80850106036406b8a23004e026c04f81b7016e06841b1812b104a080a11ec25f1cf5080e29c89490cdd0686042808301b2028448b80d71446009c04d81b7088e0d640d0853102d22db413882410e3e1f5c6db41539b9636bc12e825f21a1051e5f388ed181504ee2eb90b4816f036406b80a1010a020c223802116ee245c5118027013606dc1ac81a10a6205a413f823d28ca5c02050c0850106036406b80a104060ac408a814f01ae245c04180850142051c06c82030a8e046c010827f088e0b641c1815306c604ac18c8279002e113c49a8567010a020c06c820301f6008413f93fd065e01a42c6849f016e04ec91785a325a1054e0a78447004209fc9fe832f222e048a0a7cf970f09048e6068c0317ce414c60540a1922e054c1b280a10f7e259c3b640a182a60d941ad86e3222e035c06c82cd088e008413f93fd122e0214041832f0142143c22585310e42048c0138fb111c22bec18a94bb131e24b41bd40a182a60d9488b80d701b20b341ad802104fe245c0428083088e0cbc4228123004e053c5d480a0829f0cbc04e88e1062a263c1c1827a8247445c16680ef01e2048c4c78d2127e630fc0a789f3125a291415a427b925a29143ab4153804209fc04280d901ae288c352836302a6005c13d827882a71a9406b80d91446111c2278363010a020c48b8027004209fc06c80d702a649c43c782792a1a5c420a9c363108a09fc9fe832f00d2054c04e88e1062a0c141c180fb125a04ec24f922f23ca4574879901d136a46320a9c0a102a624b424f866e8d4b035c06c8a23010a0d6435285cd2e011a9606b80d9010a020c352844b172e3ec2352c359222e035c06c8a23088e02140418111060a2dd437086a51d26587a5bac359122e288c0138d8316ea2ea60a9892d0d4e19ba5cfc5d1263641a21bec37d07852e6e90982bd22fd2e5e2988b7497031e5c18c827896ef245c1b1836516ae288cb80413b8276328c91c87bb19f91a960b48845289a1a94182835a96eb245c1ac8a231eca009a5b8c62305092db6010827e94470ac40778304931f263c51143ab9b3230445f383ab15c12da66ee83a91583344c9638d068b6357a42d8413b9582328c09d94e296bb328c3fe94e296af0c540778b71036d2d564a4872c82f305e40b981b696a712fcb3d4b51894614d43349558969b506c4a44b3d8dc63d2219ccb5516ae12e419c479180764d2a077c0ef0f21111693d844528192c8e518833114652c1e1a48b4c88eb374423a847b091a41aa581cc6314e2145462f4afb95d2117a57bd58d0bb22ac2578cbb9148e0d3c58f4aed95d21192526c34906862932575c34906860ccc53a46378c6e18ec1f785fa8b6343742d88fa495d318dc6e44aad89be33c2233c4672afa1e62259d7272cc62ab42598ac695cf152c2714a91ab9628b2418cb47167e12e45a4482f905e2d744188c3c868f2a441a38ae706a65972573cd4116d12b966f5835a95c71e646f24adf8f320d6a54aca9516392b6e36f8e0e95b30f546fb4ad7a3ce407c0af907a959f4ff46d84aabac3e2522550d02702be420252dd68516fa0ab2486c6e3121902e605c8aa08ea72fb452d834f16611bf65cf87530df92a9e2e885c90c512a66a718ca3069e550a54ad3fd24d102e605c8bcd067a293252ec3071c720c0a2e6c5cd1b3d092ea508e6b0495295e2858505024a2b4219cca3716a20ce45af47878f0e1dbc635833d15110e5657c8b1b072a2c0226ecb15162214545124105abee34ccafb810509b929564a984a68927124c5bb438785260e1c3ca8d6c94a351bc93d4a4b9a163082522cbc5178214545234a2b8f8a355250fc3a71af9286e2578d5e85730ae475140cd896e03321f9c24f07e5080e48b82028ad7111c2b549f393e62b6a1d1ce5b074527ce1d08aec887b147c21e472b80762a9a2b7c56f0e5526263dd92e688ef1a8c23b44a98cd212a24c1c7c31a7d1b1e16d86c692ef00f4a0b483f888e20fa4b2c54b0b92119400f85cb09cd10860fe84208fff0d3c3ff41038752040a49fc7b3268d24de3dd90328347146c0d14935922e24d2486d5fd1219249eb248e1e8dff500c37f8b148b9f28ac2e785750ae60d3c56b492386aa27ca483d285042a583a3abcd3906f51cb63ab921720521204917450d8a1a241a242c4850e591b9601092790dc9120e90b920d0906485248fcd6b286524461a48c4291bb0d0c1a48a9290a321441a2834314792146537834f168d20c61a78a668fd3214441844858fd211f424248b586a62b3a10dc0190435218e5c78b6106a628e2430c351069e2aba428cf6910670d3c1aa8cb890632d945cd8353147920be5ae8b3c8ca3218c32847e9a39246cc24491c6890b)) (q (ReplayFast.packedGroup 6 0x1ff2094c33b042e3f9c10c81292c9d1ff694381f5266e5bfa3d1d0c50b422a7403789fa87ef0fdc7804785ab86473cae18f3b0f024a1c0fa8e8a8f0305cc61d45cd9362595c2e64731938a2d1c51784cd00e23db22e6c4cd1ed90e8e045834683533de416482cb1e1e4adc77b408b8746022c8e88f3b239a044c8648e1d1c22473c3a681a900424a0c61d41a9a50e18a430596ff17422de45ce8ec916d5022e1d181131c3a384404587810352173439889e914ce313403787848e63595c7a08f3d1e7e1d343988a728f0330ec7a08f3d1e7e1d346008b350f46297a2e6ce1d1c2206a40f390cf1e02432c866874d13fa0fde21d90c4835306a41fb8a348353387470881a9147a144451d83f78dc20fdc39241a98a3e274c5ce80710f09022e70e8e110746022c3c08c4903522d0401087931c3a1ff438985cc8ffb147c03a8c63269e31923c0c78110f51e8e28f8075183e1e167a08f3d0e9a3cfa3c0c3a30eae3874708811303ce433c86590cd0e9a55d23abcb6f093f28e428f8b8a8747127c1d147318a3e3192390c349066629dc53d851114f90cd619a83490666292219aca2d066a2c8236dc02102260e3436d882f0e423534389834f188e192c6224721968e2d2475e8b3a8db7044c36d96788e07489c78746db80420f1c1e186db06920d0c46e864b151d1b6e010838d2aa64e5c2dd8375201639cc58346a58a3e0d3c62145cd87860f1c0a581cd0042044c789860b19c608749c580bb03fe0c7c8059594893f3874708849f011516ee5218a3f147a28dc51985598c96151e0e586592d71127e0d980bb08cf5ad40ff443d867a2ed21d1c3a307ef1f1414243a39c6a38743cc8786872b34dc86982c521f909fe870825f1e2509ae86491a9059e4742077c0ef054d06465788a4d1521022e089827f0ee20fdc0c8826b0be60ffc0c2808b1b4615641d181a884d721ec8da4191804220bc05c858d0be60ffc31481850c1206441ca86db10a2173c9919081026209aa1fbc11304fe00843b8814f201610f41fb85f307fe06142258d8915de02a4870444b9fc642f412e91aa887b044c13f80210ee2053c805823d105e0fdc2f983ff030a10f422592d10a3e1c4a225cf131b4a28ba21ece5b024e364432695a687ef044c13f843d0042053c80583f711d252849839423253639aa21ec11302e609fa1cacee51eea123c7bb427f836609fc1a38395047a053cae18d7304da3c4c0f38f2121c109fe0d982850cce0f5c48b8e1d0f8a1a7c4b98799087a30ec05c827e887b053c0a9826f0c7e20744fa4395987609fe7808f351e763d0416781a880b7566402d427dad9209a491c8d2480b7016c0f5c3d703672db413e4083a60e1dca02dd44700b6020c0468173804218b202dc719010602341ca8083129a05cc1ad808d004209fc06b95d103d610f402d81b31bd61cc439987350e6e139c153824925d209e421183190e4633c221ed3fd087a3be46ff8dea887b1efc3d6841f88ce3ec20f5c083129a05cc9ec835b011a008413f80d901ae57440f581b3083e16ec2a3441f880a0d6c010827925920c640ff814f131e2eec5e38b1f148e10f45e241eba7b22b3c2a381ff170207aa0d9c13f2af505ce041808d01b2035c4a683590366107c6ab87c70a5e1c3c9b18d83093e05cc1e281570b11107e0d9841f0106023400b802104fe035cae885bb06b2112a2ddc75907dd107e0d9841f01060234010827f2ba217341b885870b19107e175835901060234010827f01b2035ca0086a5249a107cae895a1245216ea352c083011a008413f95d127fa16ec2e6c75904e20fba2ddc08d01ae57445cf859988c63ec20d9c1b301060e5404641b38106023406c894d2ba25ba42dd83050b3206cc0b8858c8b770d64041808d129a0b642e68547a51216321cac7231aad08562a38395286e32c20aac51f14d5020ea23844701060554010827d0e32085433393fd09f61a0c3d386a51d9650fc2bd85ba847b32cc11e8d508d4b0d8c10a884516a90856010927282ab111c0aa9447159e09fa0aac28501ae020c13f81550f4609e20aac08302aa0d8c13f82152565055638c8083810605541b245d7859e5ab22eacd6321a1163647580858f02080a041c08502aa0d8c041844724e62112264c4c92d61151e6458394810b020c042827c889b2a0c9ca8ab4853b281c4db851b141d021604286810d06187c30c844f089a05541b18083088e4ff42a392710b5e067c14e8db104f1151e227844d02aa2d52222c2931c621e54375823f2cda41a214ed279063609cc18c93332e2238c46eb8179078909ee13d84c7095a27b213dcca113e1080e46c9219090e401a061c0c320d105563118084814304746394085850a020e223832f0042035c06c8083010a02841c6827b088a0d941ad91170406151c13f93fd02aa06dc18c831504f241a414e879726ea0f0c1e0857f1c210a76709829d08be1e5c29a4547813e402c59e429d87160a747d7444584f602841c680850106036406b8447065e151c1b1858d108a14b40958445040606dc0788fae8b1b151c1b180a105d609ec1c680850106036406b8021088e0cbc034827f04ce4ff42d5858d24d205540db811b063209e43c78797002e4dd470d937d0e062d7448e458d804209fc13385ab06c6021404180d901ae143c9348155036e0c6413c878f1699) (q (ReplayFast.packedGroup 6 0x4860458623048a04845354103a546214c45783a9020616843ad412182aa04849e788cb048a022c28a830f0d6e1af44ac8c3f18ae314c370861b1b6e0f7c8298669189d0c3e0aa8515038a04849e788cb048a022c30d849f040a135c78981b318ae192c6e08c4720a63142102c621240a41bc19d92851a6249ec48394ed0cd61cfc1e4415582424f3c46582450116310c1028c651322214c45781550c46318a102c95b0d6e1af44b383c903d324140d941558f761aa4632864b07521d543bf9188824305540f481d50116186c31186211c6a387412286f108ce1d143df8deb0e4a1b443708b03061e29bc47f88fd14ca298c53687e725460484102430f8f7e1c9437095250f7e1c943688e1d1c6a37ac3a281d50de2256c4ae8c43186a1f9c0e196c9023a0816318885510820c441878223040a3d0435a868b0b89119e0458623048a14445378a7114ca29cc38981cb08ce4a8a1d1c3a310ad14460458623050a022c3118e35048a315428a8c5318ae30fc5d79053189d135e92695f10101127e5818c4118c24a8c32584678752215c89d83a3916e1dfc9e685a127550556122808b0c4638d40aa87250dc22c0c31082310dbe1b4470e8799050a06cc05d846714de29945318a6d20a6048453483a303fa1dcc31f827888cf022c12281550e4a1b84a9341558226188c3df81550e2643320aac11302aa0a12122c08b0c46079c23393cf0462232c045861b0c424f3c0d984690f2e09c43358905213a0fb434d90cd2b2a0912234c7110e0a24ca233c28503ce044c11890cf0116186c31087931c6a38740d481b3017611a49a890cb08ce0f7c6f586e11bba0e8442e90bd10aa4d644209035057e29e443e8ab288cf119c81a9359217a0e841d78a9288cf0b4423390bc88d3079c71a8a8d158e0e84a67885510a6207c415822903fa09e4117864d04c506a60d48284874708a441083108353079c0d44395a0a233a20d4c11302ab06cc05d81551349063e05d81b282ab5444047408b811611a40458155165e06445938a2d0a3e3cec61d80211662132c8e24155811605545238bc5177606443c44155811605540c7802118763cec48c81a8831f05540458191250e07d48a996fe82ab21ec045c08b068e022c3c2808b068e1ff4045c155168205543d184d70116159c0c78395147a1a5c51943958f46127c26b8155031e06a4038834502260e5471a8e1d160e27246f586da831f0e8c51c415582261e8c26b818f02aa164c537851100421732288ca710a22132c11390f28b2701d4288cf0f1d2235320aac6a502a9063e24f81130f2638d470e87a309ae022c2b381e7031e0e546bb93592079063e1a483430b261f1454685110f7e23741d7834906862a3c0c787791365164e15687990e41063e1a481e706660d0c0898a8f14ea2a2c6f5906f108a04ac46e818f075e192c0ff90d4893f18945a086250f46135c24f88250b251a5e1d093228c4b1e8c26b89190eae189493c93cf119617c438287310c2e24a434c83df0d2e51ca3d1c82f09af135c366d28703ea3a3a26bc6cd093e135a366c4d70116159c3668e1d1c6a1e4c08987a307ee079c537892d0dc20ab43e28a651362132c47647a38226147c03a8f0103ce3152366c93509ad18960f388d889af2dbc6248a970c4a044c0f38f010f26387404589a500de135c010869f13f61b8428a89f889af079c26b8113192e0e849ac90bc89af079c28a81130366135c37087250f7e4e24a7890bc89af336c26b83a120a642f4661817b27fa045ca254625a79e1b3401092790e0a1c442f888cb1aba21dc312446988d2166c3c08f3a8a8749ec92685050a0e184caf8408b8a86022c92193ca8a871e8c2a189f1011617c49e789c50f462c9c2a186290c1627b24e3cf3d044644523d1c9c50a86022c9e78e8f0d9a2dbc01087a303ce299c62589e900de3cf42d08f388f47008478087a321951b369e78e8f0be2597c02986290c162dbc46588eb138e2a5c30490c1134a1b349df89f319b2431a366c6090e0a1c442f88e3302d20494a2086cd110234f24f9c5151995271e12e90e0938b27142a189c713e3008461d887b1e75271e04585f1138a150c9e786290c16271c4f6c87b2dfd271e5978a2d1662132c28f91c4938b022c2a1893482ab055453749b198c61e24538494d8dc250c249ad3cf1d1e127c9e788d903ce0fda499c3df0c4b1e9ca394543811618942a18919a79e1d5c48c92791265150e417854310f51c8637087208a87150c46c493392521a5c4729472925b144428f8a6c92531c14465869e8a87022c38287110be218943ab9279279e232c1a481e70e62185c34c83c90f4e0f7c46b895f15d2578c4968d3b222210ec4948f111e123c342a18ac4925b06fc57e492988765a0a34cc5f11202233434c96cf15f91d5e9e7802112321d5c4174919925224642b649299e1e089484a89198be2454a3abc1910eae2362475c5f10c52182c78948d982aa31523abd3cf03ce0084398c5f10c52182457e4625905e23643ab8731011623643ab859394721c1493c8a0d279e189430b85930be2283436688e18d2e1a7a312c5f1141a597c029862907921b34305875f0e6e18947988e7300e2271a46cc757011620960c88a0d0e0a1c4401085f12cbe0ab402993cf0d9a1d7c11e43a3868a147c5b2408b81160e8c3c287fd99ba) (ReplayFast.packedGroup 6 0x5a603f8169069e32aa1a5c34b197632dc636864b250a0a4c6d282df18fe0e747a6434b869e37720b4c1b502d2349ca094169811605a430d81b500fe07ac88782f9122e1b04968833ba19a3c4c8d5824d229218e44814169884e06d4378816928260d2c275843d0676343a21ed2eb084b25ec12e8dd486972bfc3258d1282d3109c0da808b02d20d2c2758d0f084e1bc419dcd130a4a192c448886506750d2e3788aff05562b045b4864b23563cfc8e991b905be5c24345916a82d338d40da807f0882011c1a5808102d206b4a26951105090d2e57f8ac10c963cfc0378a0b0a6a0d2a0dac1b5156d0e8e14281b3017a02ec228827900ca10921abd6b505090d2e6748cab0cb25b1a0dac07f0116383c37181b5067a31d20dac08b1c1e1b8457f87950d7e01fc7088d9f0ace0efc1dd81bb1bba1eecb648855103e06d407d8133282608b412e84dd2d32321a0dac4dd036a321a1a2c6b50b7a1aba19dcf3f23a644948dc407f905228e45c58b8d0696022c03f894d1c1d01fe326842717160cec378808b05560d1406483a3148613149e68f6f118601fc42d87df07c2211c1ab43a3826e13147b743458c9a13147b78345026e261c2b98a428697147c5b74155875205521a4c857116e4f321a2c9d5135a19340e285150cf2274446086e11142383c6c389d886772e2c5c6864d098a472209fc66d0a69048613381b281170484045813f0b360cec79d91c5068a00844f2434581963faa19dc12111f604fe09f8121068e1b320d7c4bb155d04fe0908347027e022c090811310520cec1a28a6b03ce06bc7804345a18a079c535433b804226da0d7c0cb1f3506a616791a4827f04841a386cd02420d1c0458113027e06a42908c550a4200840f38f0100de282a0d4c13f0116044c090802118b2079c4c08f00811704840d4859b0116079447d833a811704840d4859b01160d14516408b824206a42cd808b14960d24598408b824206a42cd808b084e06bc1a2c349024206a447d41af96662c7c59781c50a424a1c439964b266a182488991bd035e242c495898c835f2cbcb0084d10a6a270a0d4c1a914d6044c0d781211d1a0d141a4d287266a5bfa1a2c1210352394c62c41a9835e04840d483451d1a0d2c5654345835206bc0f381212bb20cea0d4c1a902420d1a0d4c113035e079c19d81a90242022c1a281b3156e4314b3b8dc12dcd0d160d781e7067606a40908aba86774a1c0fa90c8835306a40d74331850a0c460d980bb2a2106be09083470d9a04fe09088288247192c5c841218242022c31086230c36048c0d78a0d06220cc45a38925145e2d240e2833b0e0a04fc1ef865312c620c45e8413f8c42188c19d8b49145e2494506861b1696192c4898b3f167604fc63483c911ae2d1219dcb491c3a38d459c8b3b1bd62d2c1d484c52d6d0cc6090833106210cde5838b22866328e41a28b60862306bc3668122840b09c4b3f41af8246022c31181130242109c0d78205168e28bc59c8515026e2d0cb4482b5106211047858cd31ea9081619b820514660cc451883d506210816583834507aa08145b143378c46387471a833714660cc41d08a311bd616ecb449430866f188c2138b07026e0d145b18b6716ca5a2415a8b5f088212e47aa8f7115ea3c2a188c205286106be188808b0c46048419b833b28622e345b0892f20a6259c5bd89631cca06bc1e4433b8116188c0908b8d066e0c44091812117221aa40818b60866f04845c54335a3960af486243118f2638d4091808b0c36188c3108121062223d45178a3d147e28cc3de83a103960554521894d07bd0c4671a808b0c4604841888b4716922cec28a90531686261459f431182420c443df894d0e490c46091808b0c4604845c581c5171a38d45b0862312ea0e848298155172a2e145d7828482ab4a8c42b88b710a622bc32593cd227616849f441239656048609081230d9a0554135430fa1e6089c7b6426b95d609ac532833714c509ae1a7833d1865055637181210226048c04586cd0666077c30d86230c422834142900b265605541ef83c90e7e35341e18e15044e42ac12a90d282ab38d470e8deb066606cc805827302aa3d120ffc85112222a32091c26b024609ac045861b0c4618840898121141a5bfc0ef81fd24fa4c2caf884d704ea09cc00d846923a243245068285061e07fc3df8d611cc2291c5e38bb9176a2f040e295c12d9107fe0ff8310861f2fac60d87bb061d09ae0458121032209aa199c56d0e0509ae31181132dfe09ac37195fd0c361884506932b07920f7c39f83c308e246a2135ce1d1c6a37ac0d98285201609cc0aa826b178a0c468e8826b23522ee45e4875129f50c3e5e28a5917d6304c16782d31cd1048e19a843d148d048618781210322044c465808b0c36188c310894508d204fc091430f9c6a04840c8808b0c461a9c1428baf024502f64a980bc848b088477741218116188c0904155ab2a0c7c0ff41218242022c08988cb02aa0914535834f067a310c6198515040a3102122c1550226232c045812106860ccc1a48a75040a37720aac1211c3a38d40aa824514de29c453283370396298c6f58a730e260ea41f083a32d7109161a78c3e82ab38d470e81130242022c0f3834306660d245468a75151e37ac46e83af050a055419d812b2d1202ec54381ff2315055609083431bb9)))) (q (q (ReplayFast.packedGroup 6 0xa4059815524b6003c2fa92eb0116245c0f5860b267a527c9c5862904ea02f435c85f9174a0f2431d83a2817b01fc01480b302aa496c007945d293e02f499e86e3011603940b48e1d2ce60a149759289030a21b45448ffb0b9e080c9b84155829e402c093cf13024e055412f8ecf044a3e520dace730f0d050638886b902820f2439786390d8105062f981e10c7a1d646db80228167022c059814124b600442fa92eb03ba06d41248adb077206ee2c5858c836b022c0598141045e0bd497581e5071a00a40b4863f036a09843268475026a2a3a0dac08b0166050411782f503ca0e340b4833d04c620b442b93fb151105060a0808b01660bdc71a816d83660a1405d82788283022c059933d0dc60d5c19440b380fe022c0598e350c0a17c417086b90282078431c85da828318143ce818904ea596c98540b3805205a403f81eb011602cc0b68aa7028207840da86bf11d61b0448189ab02aa1824adf41b5811601fc0148169016605048058f1302aa06d41ba930721b506d603f80291e260554378808b2bca06d20b6c08b00fe05a401480b303d6109c30d814103c205b41e4863d0d8105b60f086f1036a0b7c0b6900b1e26055486d41b58556402c7898155036a3b3c7828f151dfe00dcad141b5844a4244845971321310556110822704ba3b420a0ceb9021b089c2d841039f5a39bc85740b38be602cc553862907fe33b4930860b06060044a538188816711040818a950942402cb7780b30b6604dc09a82451349040e75c891d026e02cc29a93fd050102f609b81350696375203dc03100f100ae12a825b213900a6014814102d207ac045802b0be206d492d82e50022093403d85fb11e6189c12486070c1239ac555407b87ee1ae435f87050d52245c6db86c1049255cc3048e6b2c3e2bfc0818a88805700a4015808b060e4bac05e824d24b600442fa81e50602245c0a0816900fe01ec3168aa70c52387407286df0492091c304810d06fe1ea414295a9037608c49518855103e08b421c8a9f02aa2a8a118ca85193a2a3c3258e2080f700a4015808b060e17d4975807b0fe502f67f2919f04be46e203dc08b005203940a0823102d100a6015814102d2022c15581b525d6496c2fa82f705ba0044014807b017a17ec24f8626817b05a40da81dd25d6022c155814100560bdc16e925b005201ec00785f5017a08c203dc07b127a0be4198851d08ae418482482571f090cc634592a908723cfc2468ed685f345ac89e82571fa509fe2f8862684630cc413f41b580fe2f648058f1321c206d424689a8836b01fc870825d046200ac91e814102d207ac04585f3036a17ec47982072682444452a80b2836b0be435f86b9036a36dc1fbc6390c7a0f2217cc6f1206a0aac1818dbd219e17944cc90c716b2519215ac2b509ad09fe55e8a89157225d40dd8154849b3abc64d8fee80575174074945d005605a403f8bd92016438412689a909024442126c5b90bf617cc1038047129209fc4ce817b2a1900aea2e802b01d1018e03190cc81d33b0c2258ec5219903966cf87951c1d00aea2e80e501160be470e82df0de2050403f82ab17b2402c78990e11ce6097478090cf216200ac34581b5084e03a495489a8836b0fdc54f864b1545039604582f905be1bc403f87450776383c36e86e1262a0aac5ec900b260e3c4c870825d1e02433c85890c3218e4234015834503b60fa404a80e5009e4b720a0c1b50282022c92d85f5002209342fd84bb0c4d09360b4814103ba4bac0da85f524b6003c6ea833d04be368c12b91470116004405e824d04920ee42c594031c46417a126c14103ba4bac0da85f524b6003c6ea833d04be368c12b9147017a06cc142826f047e54441e240bd81160eec7078adb050a4c1c36e8aa7017a341422841b5a8ba050621281690a4201fc04581410bf62524aec824d036a3462126c7b9038a14840aa8cae836b09341df83bb17b25434124414182d2147c03f81410a2206d44758e0b2ae506d6045851105f2245c35c807f03d636dc76181b48a2305040b481c50a3e1444ab98cd10f5e055464945118a4a05040b4807f12ea1444126cec30499149603f808b02d205042928bd90c3615b42c3800f293e2f922b6c17b0ad9161ea268111067634ac7898ac10c962bfa2b6d00b04fd149670e808b008e149419896c48a4b022c16f814102d203a494289750a2103a602385f302d201fc5ec851504fe0cc42c38403289a044407485648a2b09b4985414181f605a428a81c500fe022c70787bf0d7e1e5437093270eda159c0bd838d077613746538c8502821ffa288c515038a2b0457f8155194d09fe88885a1138e432a0b4c1690c5a09fc268d2eb0bea1fca25dcdd5067a097c12b8da3228e127e3e5824884ff09fc55b446784da04a213fc16900fe09fc4a495d91a26192c4198f13025209b45ec424d9e2646ac866812904da09348a4427f82d21fa413f443d8492053a13fc169087a119c316845100fe053c225974304fd119e0b489490bf618b403f808b077e0eec212846708a11096212833c88cf0b7ca869285049249340c4443d8c5a17cc313894906ae4c921a5cef104a63bca19ecda528250ceea8681110036243410e416982d22ada0dad10f05f20cea0b4c1b500fe022c0b4834f026e0cf41a54169836a05a4aba807f1a1e192c79f8075199d) (ReplayFast.packedGroup 6 0x1d7434f832b11a61bb409392eb0e5a055455d833383420d444314127824e218a195c24501d10906014824128ba0a140d983310f9249c40cd819d011e053c074826d11a60e1c837832b0b4e4c1c98a87952d0d0cc6765828484830904089834701d109060f58241060e4bac18787d50e5a1bdc0aa8aba861f0c1c122d2eb192109062f886c511e61a544704127824e06bc0a741e1866a459a0a0c7690b1504fe3be87c50c3a185c4b984690e49049e09380e8820b182470340c585be5372045d0a91f4e095c87c4081848209e2035c2ad0e5e19ca014c0c500522484040808b02820784316810525d617cc314860b0c120ccc09f806b145907860408029124203140a08a0d01160084341868118763cec7bb8f6d03c2091497585f3061e1df42ec833906660cc452a93fd00ba4e2a19ccb27097e2cba198c06515c618ec0df430f8be64bac92182070c564cdc52a8607066606b4599832b068109160108c3b1eda11fc7ac41e194b2293c26689ae828300a412280c900420c3c0a092eb0be623e4314860b0c120ccc25a8b2f166207845944141861e00a41228021066247147b6969328ba43cc1138b271ea259840a08d1a866300a45fe96011ec601d4b308d1b02823cea187c029048a00845168a4f096647147b68227044a43cc89992eb2cc23d42122cc3b12363db20f0c1c526d9031606292eb020b020439640c5818a188c21380291242020404582ab020a11040f080c9027e09145978a2d16622ca4b0089131eda43cc4a3921c848b0204122830f2389091604580c503c204142208029124204fc3119719005230320f0cb71018904160f080c50c4600a4040808b08a246d492686e31c1e1d4c5958d4d0c92297c1a78bf080d70a044e1810504ce3db4879922f243a44cc80b806b0bd2393a0f0c02901020ccc59780c50c462cc4213808b05560a1406484c51eda43cc9178a81226504a69fe81b2818b0204014850d1929030e25380c527150206014887b018600a409486a70c4611041ab808083771b041fb9068818704a404580290d4e1b8470780c3050a06cc05d80db039a06ea0a0d06f017104a601488fa818700a447d862310f500a606192eb0052091406185f325d60cc40948029141a022c1999397047a050471a81e10c52182414280c9096a2b220f0c331011600a406192eb272e078474783330252110456481052d6a04fc75a8338820b0a049fe8104828307840a0434b8e5e176a199c3332dfd0cf6837841d23fa1844195433b8152029c4df4331825218b42688129066217cc3138607266a081c2dc88f30bf600a49cb8ac92682295474783332dc60412198c1290c5a109c014808b05564e5c0d7828501920cc419d8f772272485c2f796e4867709742f48ee52dca3ef2198d0df21f612347d442318ce208c217cc9cb098e2dca094c1290f8a008493c8029141a022c311861d0efa1a0406192eb272e08f41fb863d07fe1e6475b83032a6e201a131c1af272e098c99e82f71c3a1e62094c12925d6030a131c26305f2458412991ee85f3097c12b915084c73f3481482551ff104a60148129048b06bc9cb4231818e09e2117c9ad13ae0d4c4e4412980523a3c19980210186081c56481b30fd227ac4e640c38e5a00a6094925b001e4bac061802903d608c499e938b129217d434185430dda08bc48342318186252409492eb018641bc2ee4129818604a44a441af84da06ca094c0290d0604a40f586810f4e17c4061802124f206bc30c85db1d9a091417c846a835f04a42f880c32b86098c99b8202825300a411880c304c620a44a4833100423ae448e8189026e089c09481031b821bdc93381af0fd1098e0618ac304c60cc6233906f11a50be637688d284c73ae448e82618876124a126c61f004249e430c85db049a258439d83c4849b1a04341802124f22b64469423180521a0434180c3004249e45ec8ec119ba187c30c8245046238c49838894848b3b045ec863f112908c65ec927912d61bac41489b90a2a438478980cb04ba3c02101d0e12222121c78940c38052022c01092790efa080c38280c325d61f140f5822f95d23ec2061c029004249e4045820301861df431181eb07ee3ae448e813708762a5a101c0290f8a38d470e87990f0e030a0b6d24d0a2a350c48e842f169d030e014808b03d6030c0b682f7036b008493c877d07ee09320b6d2eb0f8a1c94311861724b61b8400784230e360b0a061c029004249e404580c303d61df41fb8bd8818703a401486230f8a1c94370816d0dba38d470e87990116008493c877d0c3a185c3c981b52aea080c18180c3011600a40b681b5045e55d2061c7c50f32185c0618de48407188c0b686170f8a080c117c64f1e25080e6f2800f067605bc0ba8ce2836b00841df83bb03a600845ec9321107a1454888877313e905b651a8b7f0a3e14645c940c3801e006c06183b90551030e1e28169036608fc0614169843208fc5ec4155826e04d419e8dd504be3bca059c00f2e6901fe3758326805301fc01480b311be59aa072c34f157502f6a4f826d2b3902ce03f80290166055404580bd01ca0b940da40e5817a38d40b6828500fe00a4059815528ba022c180925b00220394553824905261e1a072c07f005202cc0aa945d01160c0492d801125d6039448b928902d236dc14d824882d318fc47440bd80fe)) (q (ReplayFast.packedGroup 6 0xe5e1cb8398882f1ba420b40bf8f624be2040c0bf010104960928aac84ef18e413b456d8ace16321c4c5f10711159615f8774874b1e5c1d2455d8f7e39da2a4c6550cae229a288c205056d105620a85108a6b15dc605452587222be21d7c20505590e5e1d08397075e32020b2c16515ad147605289e4856f0adc15640f3854a0a8c079930884ef09dc43c41a98352364c16282c921a106a66c981a92189105e20b85048a374b2c987827886ef0ddc0bf416582ca316a0b7c17502de136a28ac31706f20ab2288c0c1094d14265cd90dc87a70f4c15045078f56463a280c19f24e10cc61988a2482cb058c0b28f8c86bb0b64735429985320d72059c171016513fe49884c51991135e7288362899313cc272432d9b8a13220bec1a7033e05f208acf17022a177c075832c8993132450084af14050306060854882ef50ec844417182ee05c40db44cfa1ba448c1118f54899b22b484444bb8bda51dc0f844b5a2d20d8a259c3e507d6482a24fc67d1d51120e3eb931483f71bac0fd437b96260dea23eca9716de01bc4fb4475898219e2233c36324f625221c1d4bb2d520e141c186a12c15117690d836288ab2e2c7508b6081eb03d4b21433186622c6201bc0371f49112e9fe924d04610b462ea85d721ee0b4481d443d86a228a2101c861194a0d5410142b78c7a0e0415b8806884b235c2b243ff8d0228aa0d8c1571cd60a6422a400d801a06dc0d880c1004d0fde25f84c313cd0e8e07587d8870f004c706435788ba3bb211fc34100521c2c01092790d0228ac0f581b30d3e3ec4983863b246508be11f822e8683098c64840e9870203a219ecb2f1d422c92199c333123907266c781c88673004492d43378132119219ac4c3097e274a199c201086e3ae2195c48308fa11fc91b430f9cc61eb499642f795ba02944ef4063964a2cbc2848b288057018c0158e66853739cc09f426b970e28e428d8b8e84c7218c46f8a8906aa32ba130c7a7287d09067a3847f1e8508fe11f834f124508fe4d983511379080e4308a8683930bfc6fa830683771ed437c81c8836b179c32883f8827f09ac19b8b38824f273467789d2816b518c0f64029824e51a401481b50f8e04fc01481b50f8e02d449081eb192202e40c886e31f622ba43be41b5824e02d4316802118761434b238f3a824f00a40dd80290366049c01481b5016a2484286844103664ff42f992eb0f921a0430c85b71d964b4c0ce85b30482080c11f855d10d600442308a531baa19bc44a9413049b11ec8e0423f8be60f1c1e28a5d060638c414d8299047e1bbc55885068407090401487c9016a24846d481b525d600a476585b304820c1c3e492d30b6e06740cd86190d0202d4490850d088206cc9fe81eb0be621ac2c4800f0022004c46b82031c1a159454a8463297617645df82a7131d080e0da92eb060e110405a8507108a4a6c93e898f04062c7a120c029036a1f242d986190d0202d4490850d088206cc9fe81eb0be64bac92f8ecd0f4e00442ae896108c21b94136866f040622545168f3902664172093c127050908fe52e83031b7a0a6c2678e82836b00a40da81bba22e2dc20dac0b502db14346484169a64213fc983413fa8360a1205ac0b50be609041fd40b5827e06cc0f58241005202d43e38d5702120a140cf86810c2e05a4aa0925b2842387400786e115c6108c567827882d302d40148d57050a1a04084819f033a34b409f81b304ce16ac12087c702d223946f58787192105a614286170d0206cc13385ab078e0f143be897f047e41a4131816d02d104fe09f8113036607ac05a80291aae0424142819d033e185c0da81bb28421b8c3c341bb84ce16ac0dd82e505124cf20dac0b5027e044c0148d57050a51740f581b5061d04fe01480b50366099c2d581eb1aae0a14340814f027e18fc7d84241816a188c01491170509043605480a7138103a631e874281cb14046ec40b5805206cc05a828503a202ec12040b5805206cc0f580e90f921a04938819f01ca02d492d85f500224cdc31582790eb21cba05ac0e5016a247475c8bd904c24e5a05ac0e52c7a00a43e49271033a06cc13385ab01d209b405a88d31bda0c9437583750be64c1c7d840b5816a039601487c924e2067c0ce8681036603a408692eb02260bdc1268279267a0ca43768c910e5a1f5443181a10dee0392126c10d25d6044c07482dd00521f24938819d036609b419285dc821b00a43e49271033e3b2c34081b303d603a41268dd706563ae45ec8279272e04dc1a388d306421bb4b4b83330b660434520432b83d61a0407480291d9609346eb855d0f9249c40ce92d3004206cc13694a10ee60cac46983250dda19bc0628425066629044de8aaf09625bba195c029049a1574a508f4a849b186430f80290f9249c40cd92d30d0206cc13385ab01d20f1471887950656187c01487c90d0206cc13385ab0c324b4c07483c51c620f1c11f824d0bb61a546de85b319210cc628d8b108657387c4698bd8848316dc7634155acc20cf2074c0e9005206cc093c0bb15e503a601480e903260a12074c241050a03a473187330e6e049ca2e950d0879049e48b8e6312c251a43ca80290f8649c40ce832b068e234c24983071c4a3d442fa890e81d300a412087c324e206740d985f1024e5174317814f01d209b473e412780520904198828503d6) (q (ReplayFast.packedGroup 6 0x4400f95d117311df625c95ce8eab1df481d802d1e1503c60e280f087ab0f54376846a8d9f22b447b44a392ca21ac008801315ed00e6b8d80210945001e01c87a128a2001c409421f8612087a346c0e10d165362000c001101918ce40888ad102600e416986891106542a2cac5950d9d186e1f58754882b00c4319435383860d4a00ec01d082903960ce80e48bcf1f0c30d45e38f3a178a0c6c05d03191606012951087331e6c1cc4469888e1a320fcc02124f207f40fc87c10b011116333844484fb4a8c13e41158be211a200ac015022914c638b8260861f1f041874415801e10520d8d15f036103960d680e4856b14c415a42fb85960bea03dc5e7153601ea30dc7352d4d0cee19d8ae1014a270a03ec46500fa117a166c61b098a0b3239dc1cd01761cea37ec6fd005114d6570853518211df601780391de91de622480288eeb41fc84384871f2518de34293108baf175c31b475785560d92312c84307de00a21c9c2af0b310bde17b80a5072627720b2c16515c1017e9c1823100be18923aac1db1bf91d4ea95823e8e8722d456a473f850a06cc33382788e77009406d44ad83a211c6012818e872f0e5c504874508e20e741d48c368947128c4f384ad13c5128e25884c718091286505937113dd09de250827709450ffe38583fe8e6317ac359470f8266266234cc69920e1093644a91c9049a3fa221fcdc128610f7621f83dc8dbb17d48a944218f2a1e3421086dc8a771c3c29d45e38f1a0c5c1e94387922e1afc2f1435180ea070c3dd96d106a509ee1c3886a824f281413d8351024d1c960af8ae08e4310e4669471b8c5a4cdc11f47138bda00bc164822703dd1c46012844726f51c1e012844701191c0e39194808dfb00941424633887218ca360c359051119a601292728c0b4bac11f45b9889201222cccfe1118e46722cbc133087232d22b5c5f50c12110ca5a4557804a02322a1caed003e21c20c3c2ad0e0e4f440c3449b8a1e126c4a442c1858236b2282c78d1c0914063b1875d0d7e1cbc313434b8ec61d743d3834a857f013c11182be89fb023411f44db9d62598411f40b58bd202d21ebc7372c090dde1bb81848507241414141838492090c2e8863907ae0f7a0bfc17f05d6060a0b0c18502c22b82211c02124f21a0c2f984410c121f5c2ed8ae909fa35242114159804249e4386853d14560f0a06cc0d902b1127e28f897c8933008404644178d1603846d94353869e09a2123c7170dc9065608f85192e51056629684111b021404253412d86a6127a069c1c100e2148c3db8353032a034a084c0af253212643f540f18f7212e49b0893e81b310443c7879d0a5a580a06bc2470559009602d80250f0e0562012c025088e2f8441f80210c5a2a9cae880d907aa15ac09586710ee655a437084650ab6155c38e8cf080ff09748624025804a511c02d8c9080d7448c67f9126804b0cbc2a1944701b2035c2c68fb1021217c4282939300fe1c1452b806b094e2d443028669004a57f4193869b0bb5009606c80d70f4a06dc26d86690c0a0cbc6c18d75004a1b0414d406b8e221c140108b0903d62ba4035407f8be20cbc010862d11e617ec2dc8d2f0c4e592c52a955908c603c43038417161206dc09682ad00fe1d8caad45058be23ec42c6832f0042099c1eb93fd159e16ac07885530a0a06dc2cc85fb11a6592c99a859700fd166658482670b560f5c2f887050e220f2452d8275120a04b434d83268213511c7d8858d065e150c06c80d703660f5c9fe8acf2b322c242a981b70dfa042471a859904f2247497b831f032237ac17f830302f6387a37ec7d50b620b2439686f71f621634010862d0bf61bf4286842708be080448e864d0a9600f424092a90d1240922ccc02115310ebe3ac83ae8a8700842278aa72ba2511c0d993fd0b3108ee31a823a85370a6c1a345058a864ebc28246f99f063e441288f80880f24742038d428dd7205c74346e9a58a48ba372c08d005103c60788ad08dbf0ab418b88e6857f00bc6124291857e0a421aec2eb06b903e60d380f88dbb0c6c10c46db8d1612ea123c63d048d05860b09411154105868328ff902c247b2366c1cd1f6d1ae687b923504ba408a04dc315013606da35ac021142d1abe27b8dd881d3167407482ac8d4b51e45f8469982be402234bced5118e3cca34ac7170ce723cc9e5466d8f1e1e5c3b645458a8a5c8a30dcceb095a343a160c61b058246c2335c7c30ed9195ea39875d0791168649d85a08ab702742ad89088107020c2254655922a4a12328ce3b21c5156e2ad846486ff2fd43268cd08203171c08040ef84ea378a04dc09b06fe52b4077407b80f618be0188e028aa7154c2374625a70609e41188ce08c373acc8f146118bd61f4a289cb532e05063e0c780da80c72ccc59680630a262cba07cc1ad01f203022fcce31074510a61288fd0828b10a40a245dfa53a0c5c73545d78d062ba22eac69d0d3d02061ea8afb08c2117c18d80808b9f1f6cb69443f887e36d22e6c47f1dd1171668f90088b7b456404990088b773dfc2448f7c8b433d747a9847b1db5166e7d2902305a63e321e9c3d31ac105165de8ba3178605145db45938b26282c2588ce88b2712b426389fe8b0f14cca1044ff8826295203ec09914a9001e3f0800700f90e9667c84fe87331e2c1d242b984aa0ae2066c5190199) (ReplayFast.packedGroup 6 0x10b421b84270bd60384148839f020e1fd446494450de218ac304921e816317aca444033884e18a431686090e4657fa005c5f500f60dcc345824103b6134415585e50e9e092c33a8255118a4bac00583e5076a109c3218784801701ec12084d106e60954462883505220dac55f83cf11921fd43e782ab0bea092c33a800b01be00b407081db05d20b5c0b180330ad61c8c3168627266a109c2fe823b0736400c3d2901723f2448c23d80ff081a0f9c186812f0162125a1cdc46d090e1e2c800423b9f8e121c8ab40338556134403d824106e6037c2f2874f0f9600ca0b1c255118a0aac268807b04820dcc2fa824b0cea002c06f85e50e9e1f2c01681630d16076c2a483eb047615ac0194255855601ec12083730bca1d3cb83423b87ce0fa4239915480171d3c2f2868b04aa0da431a82910f1220dc46288270d5a08ec378800b0c4e17f42b2424b86e6090403d82ab0496095431a87890811092e15584d100f6037c1b985e504821d3c3e5868b25d6092c1da87312086109c462883505220e6c39687230f01092e125841688e747fc8fb81b523f5092e15584d100f609041b980df0bca1d3c3e5824b00671794019900484970ba416b856b1f622b3c12544178556134403d824106e617940198fc682c71d3c2f28163082d00ce3a78032881713cc3e9440991625baa1b9d2eb05e21f5215cc5fb266a135a120d2eb05d20f7206fc48b05d20ae4acc80df0092090215cc48b01be012403d959905e210241b9804908160ae423f8f2688170ae479244098916037c02484d100f6566417482d705e20bbc204840b0bca1d3c77390430f623d6a205c5bb1ebd102624580df00925664178840906e70dcc7af4409891601ec155868b0bca1d3c20488c50d65102624580df00925664268887f08123b6c11a840b1ead102624684731dbe52840da854108123b8a245c0df009201ecacc84d105d20bc47bf8f4d1eba138c795848b20860f443a887ef1ef621fc2d094a1036a15042048f7289c70bc4acc8f7f09a201ec1748f4d05561e6c77440df85d2566406f8f4d084e134416b82f105de122c975872a8917057c77440dfa5d60bc4acc82e901be3d3c03d842709a20b5c17782ab1e863a5458786f110be20d455f840f86120d8a06fc42700f6566426882ab01be1a2c2f2874f076a4bac0198eda881706d42d043b58076184206fd59905e2037a1b9c47f1ee1037e77592eb091a3d7a019c03302be105a03dd59905ae1a5c16b807b084e012406f8437087610c48c0856b22f9037e16b807b084e012406f917f231a10b42b5918481bf10e48bf407ba5d601ec20782d712a101ee268802d05ae0bc42cc840f0bca17d4acc82e905560cbc1fc8865112201ec06f83730ad618248ba81330b2e14ac293815b0de2167c313862b1b561bfc2c5917686e7385c70c802d0bca0fe442f87cf07ea45bc02892970816514c884865d0b821804b6d86110de21d2c3a393371156143c22840df89a20b5c1788599005a103c2f283f910be01ec3e782ab0e9e18442e080df28a612347ec40df8556134416b82f10b32103c01685e50ad611fc8c6859705ae0bc42cc84d1081e17941fc82ab0f2501ee16b82f10b321344016840f0bca0fe443487f705d20aac06f81330b2e29fcb8a80dd06e63f5416b82e909a200b406f82ab05e2166420785e50b2e04cc03d971507f221a43fb8a7f01ba0dcc065917086e713ac16b82f10b32134420782ab0e9e057c27440df89a2103c06f837302be11fc16b8fda86e70b5c20782e91faa121c8b841b58a96528206fc4eb09a200b420782d705e2166417482ab065e037c8ba82d705e21664268840f0bca0aac3c880dd005a0fe443487f724fe0ba439191730b32122c98884e30a72560c47940df8bca1e4406f8cb507f221a43fb927f109a1d3cb0a86110dae13bc2e186871112221c42488cf1c821c040da87b704aa0dcc1da448b95c2122c3a7825f09d3184431b8fdc891712347ea440f85ae0bc42cc959909a20ba4155832f22f23ccc7158e2f005a1ed48cb85b90ad61c8c8c18e3d230e17ac1fc805110be21a43e787f70bfe103c275925b00263f7ca2a919509d2122c8cd44e99c5a13a498885d511e517fe2e086010bfe5b6c30887ab0e9222aa3dac2d70f6a4bac8c147b585ae0bc42cc85eb09a2566416b8f3305d20aac3da85968fa72b9c00f97448f9704cc016868c876f0edc148479390ca22b443487f710be20d40af90230f263f6a3dad17902be3f7a3d8c7b105561d3420b848f1fad1ec601987b08a17142c4a447af8f5e3fe226bd6b509ad1ec6016803b1db5028608f80a08f5f40ac3a79028872b23b41ca47a995722a945449053156d1e96801815f23b11e8e0de8ba68f37057c01980e10d160da49ad47938bd6038434594868f1f009404346118c223b4a268c2ef0f1e1e4c02482ef0f1e1344311879b20ea081c3c9479d8c460d8a3cdc40525d6016c3cd845089a3109c17882ef0eea1e3c16b90570d160aac26886f100b63becb8492eb20e11346177878f09a23beca23879289a31e6c03484d08f371e3c17785b90f2741c483e84811f211e3e3c7848d0f1e0bbc23f8f8c8f1f0bbc3c792eb1f111e3e17792eb090e41b23c5d4a11cd64c1a3c4c823106a1a2c66b47879f0e121c8314785ae16229a395cefb1e663dfc3958f5c8eff))))) (q (q (q (ReplayFast.packedGroup 6 0x4e6660865906fe12bc33d410580422ae466881c3020a21543fd81a3032a340a082c3db017e0e9c68b8213162d02860108671094a4ff420280a1157233440e18075020a340c65e8d152c461edcb06826918ee2154376812b103e08ac0fe82311ada4c1a082c1c3023e065428c87f90ff6221c42a877709e102869fe840503a219c425284530f76068c02f877f260e18fc08281c31d5221543fd888b02e61f1c050813926fa119209ccb0b032a2c42050c1c303a21f1c6ab85b50a1e159c09c80a1199631249cd938718e201a4b5a897e814301d40ca813d18a6046c4bf80a0820b10140e88a971566041451283a72702215442c888b11a2213c28b8abb0f8e355c2da850f0ace4e6c53c86e30f324a7439388bd156904160a581048347008465e862c825b008407885ab175a30345958a530f760d4c1a781c310aa21643fd88a103462fd40ca849f1812302c65e9647181e130409641a3965602ec0128af3004230343dd8a5306a62154445834f0176302c0d18581075614d4a7d936f0d4e3704b8d41a39816294c01085251b82302423a81a3181d14966058c0d20a6300a23ac7bf14a619c46e093fd0d4e3024202811f09e21b444b382ac88131c6401443dfae3e0e9c29243b5956e333c49b8c74875b0ab439a840884cb193423a41c5876a0f7a078c0f1184e07145f3873b068e00846568c3f15122c040479565075a03fc1e385270c9a02a44c18ca90ae205ac400882d04ca2d82293ca89160200846568caf0f6659ac6558575113507160108cad187e2f9c39d8b01011e55941d680ff078e0f042568cab098a00846568cab0f721cdc3df8a89038a0ab46f586e118d63774adc41c5804232b4329889c81e312b42d580f1195e309c5f38a89195607142938021195a1314326889f2c31149e05d8021195a2a242938cab1bba071428f8c931b82105c64f8ca3196219642c08b010aee2f9c325899e8a4f143c6ab40f18de2309c0b98021195a1ecc3788a8901e2329c13195492082235420288b727fa327c257893e81e302ec6e0802515e600846568c9f0de22a24b3580f1195503665c380d916f5148e296941a8a3b1edc37d87a28a2b19cc3e0807689af0dd426b45118df2095c12e9030857737cc288877505761662288c2bd1d0114062808481091a44d2280cfbf08fe3eea0f5c1eb0bad05be0f5816e884707ac211427b83d609ea0c3c1eb030d0d2e0f5834a89d307ac280415983d60562271c1eb0a85135e0f586de813707ac04d44d183d61aba074c1eb01d1125e0f5865681df07ac077448b83d61452241c1eb0bf111ce0f58510856f07ac15b446d83d6120a059c1eb016505c60f5817084c307ac130446b83d614c2006c1eb001903960f580e4822b07ac08a410583d6041221bc1eb15d905e60f58178882f07ac2d1440d83d62ba2204c1eb15f50fbe0f5853c87d307ac72e43e583d6375a1efc1eb1bc90f3e0f58714879307ac6dd43b783d635ea1dac1eb19c50ece0f5860c875f07ac43b43a583d622021d1c1eb10dd0e7e0f58842873b07ac403439b83d61f621b9c1eb0fad0dae0f587a686d307ac3cf431583d61cba186c1eb0d3d0c160f5859c85f707ac23542f183d60fba177c1eb07bd0ba60f583c8856307ac15842ad83d60ab20dbc1eb036d0b5e0f587c10e6a1cba159c635292909de0e18a1280cf52ec63d93d515c2019c352425583d61892129c7951a95092e1d2802113e90056175836503d60bac0d7870d0e3e0ebc008801506b509060f580eb05b2178c478871f0496035c15b83ef0746090418a8dfa849709c40d9424183d61c7c16c83ef07461cdc0f582d901d6178c2ca83a30bbe03a211dc6bb0d86176a0b1c30500160c020afc00b26e504be9fe8b1d04ed030e33293fd01850436213855681af07aca4f826d0032108406b407783d601da083c5f30c12110431440ff8f0e419a06fc021162e2c645698a2506aa1ecc58081c306a6215446895491622037c58a81070e021e0c89d893900422c5cb9e80ff1635041e5128ad306aa008458b87b306a6215446895491622070c287852328365cf45858d8116362c3432c913b01ff192c57040df8042131458b40cb821a147457040b191c6559a003c5ed05a6001a055c021047e188c04640958566511202cc05900f70094998407982620bea024c00b251d00ce089800b85560bc417484d100f6038406f824106e602c4024815f073e0a4441d87f514fe002c2dc87ae80170904024803300160bbc34c40498066002c1b984d101be00b403d80e10556025497592010ad6485c0998a7f24761fc418487dd249a4024893804f009248440658078812b4bac06f805107ce02c4019800b06e60904268802d00f603840ed82e905ae402404a87cd0fa21f9441c8291073a484406580aa812b40242de80950f164822058d2eb0066002c1b9824109a2037c016807b01c2076c17482d705de0aac34c900901621e2c0d79209224e0fa404a804f1b29012621380490066002c06f959924223174218856b240102c68ac8369076e094c2e24033801617d41b9824109a2037c016807b2b320aac1fa85eb016200cc01080ff0d1a01c403a89ce81ff56642fa800b07ea0aac268807b01be00b41208373016200cc010842701fe20ec3fa83d1076630ea07fc24106e617d400582ab09a201ec06f802d0162) (ReplayFast.packedGroup 6 0x1de1748076831f084c29f416b81de0d8a0aec5ad0b1504e62f8836b0bb50356017822303d9010e4ab8043091a2552021c0d512e217dc508804281130c5431540438272255c4b8816b01aa022492f946b008605744a0416b92ae25b4247895482bb25bc447894b0946253c23d8954827325c49ae80d592ae255406a848f12d903564a1895501aa12344b840d581aa252c251847b129d03562468971091e25b426a8885102a4bac4b494a5251a035404482ab26b2395a096c37308da4c7c27a854d055904962f68632824714bc3e38e7e823b58f49218917287e17c49e58a61069503fe191831d047d03f609f8289068d01ae280806a81e317c438b862681bf0d7c13a82f081b33cfc79c84871dad02fe28a86c881631e5c5be881c81530bc4b1e40a184ce005a036c4430892030c227823e802f03c4010812d002e2cdc5c68a3900da2e2c0508b9101520e341d0839116822d6c39b84c51b3e22945c740a9971628e40e18021171a1eec9bf88591142127c5b784c5143616a421f8b7a81432e2c51c81c300422e3405f88591142361a036c0f1002e28e40e18021171a04b40368b6f0142215c45b80a9172213049e640a980422e343dd821315a626844c18b88814302fcacd8b9104262b4a036c0f1002e28e40e18021171a1eec0969117171e098cb64885510ae234445b9549170e036429186590f86048cb614017825a03c405080b1095a005c06f8c2d156e344c1a78ea90c96215c45b806d19d21964b61406d956e0d3c7548855111600942138dc127fa1dcc680840508a64bc40369553162901b655b834f1d52214c457885910ea200c689864b075204940ad86ff0b163dec9d5875b02d602a403687292552124206fc0f1025a02c408e801701e204b405080b1095a03fc09c80bb01be03f209ccc3118560ea42ac40ff802e02c4050812d01e206cc0ae84ad024a1eec6e080ff027105763dd835307c22af209cc02510b222842d295530dfd03fe08284dc81fb02ec07f80fd1b8204e41d4857326e104e655e8ac10cbd03f607e8547020a2c3207fc64b0b022c6a07ec1050755037e25c85811619005e0588139098a037c05080250b56259c12a801702260414047862101e204b42568c2d156e2c540ff8c55120a0e9c0f380fd01fe40d41e0835b04e209d4b2c413981be028401285ab0272259c12a4139825a02c407884ad01be04e40928fce82730cbc1a1876f069e2adc09c8a6a820b073423840df804a0c440788263004204b405080b1095a049413e8857116e21544688745004a05740c780df0a1e00a41b196890f52148458a8ce9074e286a06fc0f1004204b40508025016212b43a28263024a09f442a88d110ae22dc0ae818f020a2164450881f0f764cbc33e8e412b621aa406f87830da61b5433b86470c8a555c5d787a9032a266c3be898a832b065445488a71032231435981e729364c14114419583aa075c114418f84c604943dd96770a724cbc72080290f061b5c36986d506ca19dc4c989970556191c322961682bb03c409680b1095a344458c811d874e4212082c0f104c6028405884ad004a159c0c796b50366067c0828d1129f623b428789490cfe5b9a082c56704c60084092827d10aa23440828dc1059a0e52082d67729f6390436b8d00816300940108c2f01762bcc0108c2f017603c455c834f014200942d58d0f01623a84476850f2bb2159c0828d170812259c7084105804240b42c08b168163008461780bb01e22ae41a780a10b5602c40828aff0b0234d2082c021014230bc6e082cc8163008468780bb15720d3c012810518ee05742c080b10a1e5764014841706b502c60108ab9023a0d3c951885511a221043fd87bd04ee02c4b1384171a2a4bf436c899482bb008455c811d1a1e4a8c42a888b10b21ef42c780bb03860f2c57f8d0329f602c49cd840527fa33ac24a81990b02057458b410580422ae41a78d0f2546215446887bd020a1b4437186ed12921c0468a410580422ae41a78d0f254621544458105059904f601384df0ac104160108ab90ce237049fe8d03080a104c9788d150c420bba050c02101e202840828ab91a1e33441a7851f097e3a82082c0f1014204940968105065e0d0c3b788df069e29ac55b8a97099604e455e8349017d04e63718e0f2cea143c6848a82824b072c0e18ab6820b028409680f12d92215c45b8105156e2a5c265864d0cf1041607880a1020a30a4667812520a63302092cccf2d92216445086711b0e335426284191d4e3a842b38575199a143c9d082c316160534092936702321b843df83a4820b008407896c910ae22dc42c88a110aa234440f87fb014204b403a8351093e26240ca822d03fa30b46748d0103ca079c05d8c550272344c0128104827308c44778773260e18fc742873707760ed42ae8d10820b192c789862d0e464ff40838c5c814304b407885ab0366074401080a1065e0d0c3b788df069e29ac37187c715722a5c082813910b2215c42788b7027a19c42528cbd0f32114c9fe85b50aa24e0c02f8567089a55540748326827302fcacd8abd04262892082c021069e2ae446f87c707b206f45128213157a1ad42608679117622bc2b7937d1569028605081050272070c0de813d144a230c109885b13222af209cc7bb00425b2442b88b702725b2442b88b704c904f654b89891549)) (q (ReplayFast.packedGroup 6 0x171c1524013877a004a020c00b0081025e3118556810f025c04340b3806602ca151c5f5266900760d682a28037006c00e40e58d3a0392160c15b05ed078e0f184828577143c23342a9805a1c3a040d37501010a962e984fe85470674268429f87a60c84114405580aa4c3214dc7c10ed50a361469383047d092613882490e660ab2009cfc50042004c173428980420ec417380131f890a0e028942684fb02fca3442799d722f6409882428047008c3ac42778bda17a491a4041808200a2134d123041e47e2132c6390c7a0bc20f4c619086903063408138807b07a40f04037806e00f401a9002806f00dc86e409d8182009c04e881c8437199c331866504365a12122c6d10a3907fe19586e882970aac0a59498813b02740db41df9fce183c25341c1952a053a0d8c0550f1d045608a9124830718242798443289e107400d93110b961a8492188cd073d01863918060825707fcb8f411b89e64a6c966960f28ca107416e84590361045643487e308290426304811481b717d4971408f804a31ba037c01b24f901862f9845a805749b4122860b01b60454287806100de087418f812b24da0084132808f0236527c061802b0b220c0c5ec8c3b148e276c5e08bbb177a0704084402b8c160184037821d06460c34341949f01b60c7c936938b0cce099404781df0c3e25842358303030600ac5df40db80de008493686e5017e3242037d26d0dfa19a4305811500c249b40d6819d00de17d493e925b266a1b74191938b0022036c38b858727fa09d4936860b03be0e7c17788d71ae2160c196847880df0184a4f860b022a0994047806124da09a438b827727fa087418f830317b2291c5e38b1f177a01bcb5a89da80df01bc25e8f3884ef01849c542698c160994047806124da087413f831f06062f645df426580b249b40148def1921045622195d6817f511c3bc408f8c16018410e831f27160aac9368275017e023c08982ba811f0aac030938b04ea02fc305821d063e49b40d6819d256e0e8c0479165008e05ec24240bf8c16077c08a80be84a7005c142424f87c611bc23093751a4606da126c39f0111091e38e870b0345090e28886f9207e093c826422d8d221e82115d40d2a5108a61568379073508466ad8b8a840b0cd417c41ff87be31f20fecae506c907a61648392814302840d941bf9f1a41b4246907c82ab41747c2848720c10416345803d1c4d02e605c826281d300a4224823e81731a0c3408617027e008493c8a2b0c3a02e4089802124f20ab446b80e9020a0f0c0a7819081d30ab4082832f01d218f446d829a81730cbc08280210d061a0430e813f24f2185c15688d7017205540f486230dca1c5c0df831f0602517417f41bf8c460cbc01086e50e2e185c08286830d02187409f9279055a235c05c815503d20634915895f0c7606fc32a8d9b060e14dc0b8935283d339cc75a80e9039306b439f41558172008493c86170c3a1a04341813f055a235c082832f036605547398eb501d2370a0aac623065e008405c92790c2e18743408683027e0ab446b8105039205540fb92eb0022107a0e4c1af031a06cc3418d1d0186103414f805e82ab188c01086e50e2e49e430b861d11ae1a0c0aa865503920a24181819d02f616d429b41c9835e185c0c681b304ce0aac0108623011a0c7c0bc93eb13ea065648e8c3b2ad902e630e8623169e02e40ca81af24fa4cf4926800f24c2101a0cac681004204fc19781c90c461b9438b861d0d06023411f86051bde54dc0ca41c98042188c1238681004249e45158683055a18740e492eb267a1d4a09fc0210c460234340879504a904161318105004249e40f483af0dc604fa0f4c3bf070d0416082828483cf1f0495841d18aaa138a0e5c8e5073d042625b81088167566401440578c06084202ac05500ae02ca0e1c1c31dc210bc76e41c3887610cc80641bd85aa32fa0d1c2ad11ae10da0cac30307720e720c1c02124f20f0c129959482970f4c245839a81e70b6c1b282db032a1a6c35e87090f7e078c07983130366052c05d879904f21cdcb46818281e70a94079801f08e5058611e816083331c641b241958d360b849e586bd032a1d7c34d81e305d21c141868719120a00a40128280832b1a6c1708e0080ef1a6c17086ca802701dc1de94f90d360efc3b48377033e371c153801f002654f498382a3032a0c8439f408784de090a009c077077a0efc3b4869b054e004c92f88e880ef17c403b869b050a1f040cc95870d96021c9dd82932ac6234c126408780ee1a6c14287c103321b2c17281e312021d7415695870346021c15487c10eba0ab43768567256201dc109849b0a7208f42868544810f004c00d925f010e08fa0d1c3210c26087400d839c83330f5ca7c8184830f05ac0d940778d6e1af40c38076828b497c0098e0880ef05143df875f0d7e01da0c3c1b30297099c2d58904828b05147e286bf27761cdc0a592471e2e08146f5414b828a052cad487bf0d7e1adc1eb8737122e1af4382830d0506125a0a2c187028a1c645b886e4830f051438c8025005105163df86bf0d7a1adc0a281850eba245c0f48186828b443c38287bf2562051435f8f170f7e4d7421b88e8828b1af448b87050d7e3c5c0c1814f0e321efc95886b70426159c3ae83cd086e0ab44b1890505820512021c043117106563b2875f0559) (q (ReplayFast.packedGroup 6 0xcbc1b18845028a12a418d80630256427a046c08d0e3217c4ac39105003206641b186bb01de03fc4228bd30dda243c0e640ff929231ec27040ef811a066435d871906c617c4ac380f300b64414044832f00321aa415d927b0f8609ac2d7927101de1d740cd830d03560c6c07f85032242121c7da8f9d1db104062f4864081ff068464482450661023688289170e320232079c00b06c902c6a3480b10e3217c431586070c5a0c347d88b090b1902c638c85f10c561824094408983321c641768089023a022438c85f1266e0bcc17681810711022617682f302fa061438c80190be203bc30c80890bb219840c983630d0603cc058844104f6497c95686c5057600440f384610cdd02c60d9805b0cc217642288301016236c428d40b180423474058932101a103ce1ea8a5081df17c447984e90d8903460c3873e811b17c464c94490182189a044c2ed122e030203ec20f2a3a3682037c0f30d8d006600c87170c5a00642c887170202182c03782db096901be00c85910c16022200cc443025234a403e808d08860064068806f0b061da475281c10071034600c807d0142023422184490e2e050401c81c129ee049c648401980fa2c24934801900de01f4046858b0ec60504068844f08921c5c95585cf0d022cac07785b1044e088c648821700d503bea7b816c80df01f40688619014249e438b857f00dd006603e80d124d20284046844f08921c5c28786a90b06117c230876905f64aac2e780191d4a1b442d880ef044e088c64883f100d503be5c78b2f0376270a046cd290a5a028493c844f0886112438b85f103664ff4142807d0c321f2433380c10b5a2c2413082ad05f215ec07f824e80fb11242c6406fa8920302009d2112dde3d5486e912322fe00bc18582af0dd609a2006c427001a182c009802124f20c449b5866100f9004e006860b0042109c037818d002649b4af8969f0dc901be010813e802702340db80ef0ee21f04282876d001a109c99b85f30d02004c046806f0232030c1d68fb08233109cb1e93370be6236c2fa814f15c20084b3080b125020f741608c3b019903be0068427266e17cc34080ef07ca1632077c00d0026109c34087c1011a01bc01081b30f2a4c9c08c80ef03a616b43724119884e4cdc2f992432c7a182c97b927d249a020c3778f51003213d42d684630abd01be3e087370d1e0bfc17381af07160c84037829e811b003421393370be61a04b1e808d05ee55647d8408d8f82003421393370be61a04b1e8e45023e0464061877308964e0c37682c2802700340108427027e084cb1e93370026236c2f985f50042109c046833318760fdc955402b817200aa044c66919da08fa03ec02124f22394174400d884e003400ec02128d213f2006c42728d2109c01092790d020fbc03e87c1001a1eb4b1e8fb129420cdc39f400d8d02008493c83ef0f82109c006801d0ec202242f983e502721bb41b14139884e04b6513872c803b51a42c6400da8d604e42138021001a01f428287c10f5a1634340927907de0a9400e96af035a129c1878fb0803b04b400e96a902c60d82006c58d0d02008493c83ef084e063c56684270d02008493c83ef00fa04e43e087ad031e15ac0848609011a58f4006950d08ca3ec2006c021084e012c93c836506c6058c14a800d034e5bd439f41398b1a109c010868124f20fbc1f28365037a14ea03ec4270d02008493c83ef2c7a0a943e085f102720b5c304807d07f63ec2188c3ed26d50bfe1dd82e6854b174c2ec85cb076e490a14dd55114a5076e0ea81db216908ee8118dbf1f49085e15683c902d610820e8d27b063607440774165830a0592108c0a10509081610280210a25030634180c083f30e6ca8b801f0eb21cfa09fd279027e0eba0f0c0970051077e22c858880e711f40ef807500e626da0efc9cf00e228e202ec21700ba077a0e6c5f103f24cd20e3ca21087a28720b7cfdb118e46420a6c6812032095208fc58d0aa63ec2068c5f10d2a13a406841199fce030a08bc02124f21c3451540f1807e1e3c0b7811681cb00fca7f40d38206097421440d18e2e326407840cf8d061c7499a40cd9db6173495540af862611dc06f403d83c200f4ae640adab324bac11f80a59d12496a00bc0a5002e084c5c585691712084c5c580a1139e131c927814d0e6a2d843de828503662cac3e08667014e079c156838d077e0394b5b93fb01a2143c42c80ad0fda06dc0678175147207f497d4017814a084400b856705fd005e1088567014a073400b90bb171d005e01086f11722005c5c68a3916c2098c32d86492d8d02960528ad30af22e42052cf231716159c3e193630ace2b4c2b880af014a273c5b784c316c22e343dd8b6f147201c40e38b2a814b2d845c489cf16de02942619737062228e45b787350f86034c5c7852f170e03345bd969b0cca0ecc1e4828c815f15c42b38b89130628e493c87350f865cdc287852d0a662e1c5c7811f015e2dec2b185b516c211640cd819f0f6e544c08c82a51682134c272823b09de4c4c14d888d16b62e3442d8a14815f5cdc29989cf096202bc5c78b610f6e287c595431199da179a183c3bf1b550c062e8835683f717ec0fd41e385b203ac2f181e285ff4fac14242f98bb23a0c20642f7a64e1a3a177c66719ed0b9612f872485c317d401992eb0e350b0e206855a854b) (ReplayFast.packedGroup 6 0x18405a82231ee2228c09282371ed6024c79740b58de209dc78d913705a60aa489882372216024e15b80f707020d641cd4091a56a099c2a7809304460242049c2670125022600981b300024ad4027806f04ce02242a780910446024a048d13705a622fc7dd408984ce01bc000804d00421a0c0308667040e013c13b85f303aa1d5413780911e3644a489b901707ce0b4c451880b10261fd404480b12216038403b8a7f0bfa51b4b7b40b1860a0b541ba81f909ad02267dd92b502ca022423d84a32255024610382231ee23d84451880b102e103c02b407781c21a2c04887cc80c34ad412e8f9900ed013610385f30e06189c14296f70c0e02ec026400180c2182c13685f304ce02c499a9153020e0ad448e85f322a6109c99a806f050a355c05a80010d4e41e2000c0c900021a9c918400184ee0b4c000922f22ba22fc80e40019146204c3fa82d30266000205ac6a71ed902c6136806f04ce008448e80b10c4630ec77a809381263dc2058c06f12f2081c1368275123a1a0c030806f03aa1d5413380b11dea412c839907d1f1a0f9c02888bf01a203740a540b186ca09dc3aa82ab05aa07c4ab6880b1026208c3fa816f01c229fc917901d2b224572049c2d32ad901a634086830451014e16a94cc809f3bd481d8223208d0136b5a8af30a15010e7d091c8806b40ec87882351f4900be81d87cb2169004e03490dd2422010c908806f242601a486e802f23660b2401a86f1200600dc026874f23b2510c03792130026455c345917f06ea4c1c23d9202809b4844037921300d2437401791b30592400c9468811115a00dc01a86f10bda12ecb6c86850d16482c8bf80f700a6139a017c0352422004c8ab8265009a1bc403490dd00de484c2f680bd2246016c7aa84cf005e013cb6b880b1022205c45681b304ce02c4106404d80de484c009915700d243741698509048241b201ac035009a024c02d91b28127004c8ab806921ba08840d79122809b00d45c7806f242601348d986f70cd24832026c05b006b0134304803480a73ec42a5858c809b01a486e8f55005e484403792130026455c02686750d021a0c0298093224608fc02781b304ce02d48ec801520da1e844058817081e082a05ac5ed04b61d3c0cb85bf0169024e00981af22ad014e7aa801322ae01a486e8227099e035c8d9404d8026455c03486270b9202f42679211165601a486e804384ba400a01ac01322ae04bc6d84013a422010c8ec801300d24374801803725fe208c40592930069010e0268f550086004c03490dd20064bfc411880b251a0aac078404da00601a486e802f0086004c12885e925fe208c40580d503da4a348918227055601bc30591b32426142444c80eb062647641cc80df0431010e83680130c6a01a486e825100de484c451880b104604840ec4013a006004c01ac06f2425004e1b3806921ba09442f480ef20da004c8bf80eb006a0b642f182a727ea1a8c189912300b63d54267804f07e6099c186828100a603242139294806b004c8bf80ef20da01a486e80350c6a09442f48e6d23660b240f888bf1022203c45688b3091e483cb9791d906da1d3cb75865b00865b6407c920a80871bcc37a8042802703bc836809300d2437401a863504a217a40ea82bd136a1a2c0f888bf23b2202c40a8267106a123c90795032366004c259920b1012186c67286930bfa013410f9122802701a486e82bd136a4764077906d091e483c0bd80fb01da22fc133836f050e0d9c8d980fd02ce06e47d8854b01ea2ac457385890b0a174c942876724e20da4b92840b002503f601a8251057a22fc3458635100222dc07e874528c23ec207ec5e903e22044456810124ee1ab207dc06921ba094457040f997963ec2077c06921ba0b4c09088be80d301a407d80fd22fe03e40648069006646ccaa0921301de448c1858abf10761f8492c95991ea903be07e80f901de023cb5a811305461b0499e40fd846601a207dd50120d903e6077828481a3024c9f6959080d3400c90880d123b2097c08980fb05ca05940348f552a66484c0b1847b046a480c5e5920a80d303ec07780690d9a0a12077c03300de484480181b301de095c8ab81af2b321812077d1b3242603bc8ec950120da0b2c908819105ba45fc34580e104ce400c92d9599001e18140d7860b043a455c184828f2b2103be90891b32006517483680b905c90346a2e906c8093034402492eb1eaa12347b740d180b60306785825d1edd02c62e086b0811b18fc8344089a23a3eec89a9047226208d489b407799ce3dba037c08900de3ec40588019004a01bc0148447004213ec93c86830d020dac0f4840d0c7e02cc03b92f701860c84191805908c2384c64880b901fa0bf4a3e858c80ef0064059802124f21a0c340836b016207a431f802500de02342f885dd03920c9403b814f02d901be03780b18042009400c86e4811b009400c81e10113006401286fc80df009405f406381f24ab2012c0630e32006401280b10b6e067c3e48619004202342f8806f08824ab4337926907c60342037c019011a1cb2031c019004a441448b87190be223cc1b2836305b607ec0ce92710f861b12012c03300c61c642f8802100de009488289170571018e00c808d0e5a00640449105011a066417982850162186448b80c102c21c6422094470b16161414482fb047a)))) (q (q (ReplayFast.packedGroup 6 0x16c770402d80061bc40038fa5000a10e408781051f764b247ed400980121c8c00486f1005a00bc7708003000e3e942f78fe90032408c1648713102222b40c1808e805f562c7c6805b1fd200640038fa5058e000c2f783f5006e001481189990286406a016d00d0012001c7d280050006006439190231fd200b43348ee0805b10b414140098012110c3164009800e3e94002900d0c5a109c00c844f20463b8402894271fd202449318044800f00ccacc8ee1000e029400381af1f9601bc811802d2036000ca2e8f8d0c1600ec7f485f503ba0014133827503ee02cc0fa800f019e513c1b9900d0bb610b43188ed300f2115c42f80091fb6208c16e85cf0471001e02b8fbb28ba3e347f485f5000600c4184802f0cd23b84003900d0c1204242218eb50c5500be018906f000600147f4945d1f1a3eec0178fdb059617ac01d901d022a1bdc7708999251e406c1048297262100c600180051fd251747c68fbb005e3f6c16580311dc24a3c23482dd201a3fdc334901d0dee10acb0a874f204100c600180051fd251747c6802f1fb617d41128115005a407480d8031201a1824221811a806317ac216862f1b4100be16592da805b3fa4a2e8f8d0596000c2f58005160a5c5437884270061001e112842d00f900160028007005e407402a8fe90dee04d4016902280ab001c2fa802f203a07cc0af8f8d02663b82017c02f28ba001a018c0db155100be7c680070cd23b8409880331fd1005e01f81b0800f000c0028fa50bde0fd401b802f1fd20d541a681ef1026219c4bb8427002e407c018800700aa3e32018c003000a3e942f783f5006e00bc7f48355069a07bc409886712ee109c3788ee100c218b2017c02500b63b84810832f000a1bc400190230062109c03a843900e240740c58173001a00bc4e14031a046016c7708fa5000a1bc4001809124c600c2048d0231f4a000c7c6859b1376334c044c91d044606bc7dd4045a0463e9400180319fee054c1679376800f0b1c003400580620014334901c80630014770804500623e947f48227000617bc80e801920460b243898811115a02247ed808f099240342168af4811f408ca85901a811300648118713102222b400185ef012900c60228fa500063b840188005203a006439190230112023c155823b171e088c1af8fba811f40847d28c5905d60b647fb81531fb61d3c36d4089800a4074022801920461c8c810832f1f4a3b840018f8d0b362e3c03a89bb2c2a1d14017404580663b847f4813128ba3e32016d10f1f19001602b8003005a3fa409a81371f1a3b840028fa5059201646a38006800b00b47f481371dc204d47c6808f1f763fa4001846901ca40347fb842b058a00140228fda805b000c016805b1dc201d409991251f1a21a440a807703e63e9203bc00300624084949810504463fdc7ed80531f7500b60168fa5001601dc9478ee080ef00b47d2813303e63e32016c0030d52079402d8ee10e423434155859b047624740168152800f04346694003a00601dc80e80891f1a000c09994471dc1000e0488fa500ee40740448f8d00de408c000900300061bc4a2382071dc2070c0034003a04202247c6806f204600040488fa50f42204c3fa859b00ee4074a9180e11fb6000c0ad8811115a224c092901b068a1d143a6901f09ca13ac294859f0b1502469759002811316cc8014077a8d6400a017c0771f4a4cfc0a98fe9035e3eec04482eb05aa3e347ed80910446016c01740918f42204432784cc81130f0c1e394e106ce056c0bd8fdb1f1a0a4441d88390fea20441e880010f4101de99f81b304e2054c7f4901f0112408c3a680770122538411d858d16960fd40004077a0463e9415582eb05aa3e347ed80770d1600041164091a03e07f439b9307134502260d9827105da02243af81fc81130bb40d9827106fa0f3ca3f4087a03e01de2449020807b0aac48f803d035203ac14f405da7fa0172039c25b0e9e0402030c02100e5015e0379022809b00c41fc4049821205c201ac5f30c5500be0248ee0805b03ac062837502ea021c04d82a0800300042d980128003004c9758000804744fc0aa8f39239246ec8a28fe922ce00b41f3805101c20342000c013288e004c000946b005100060d980130002008c017826704a6199c0ac8364805f00d4878802321a20e3c1c18f0b006a43c401190f500de43dc868874f05a21794026802f06ca1c8c879404d84e209b407b83810bc60c34178804c804700d487890f520761d547d2802302a611ec87584a302c9008e15590f500de43dc2f28f0b05aa42d409d80e100461bc439190f328b229fa011c2d5216a03840ed806f1f4a0aac87a90f70bca17cc7858267040e43941f3805101a2429c0d78271009a424c341860300ee1fbc53f8022806b01bc87b85f31e1643d481d875504ce134c1f580e300ae018410390e500a200d404482d503b642d47d280d1214e06bc138804d21261a0c6338023a1e61124011824c806b43dc01a90d081133c2c03790f706ca018687a85e50de21c8c15490f280af01bc87b868920760fac87a85e504ce0aaca4c82d1015e424c0eb835b06120c5c03086670d0601a40ac848b003e081c1e1824921ca429c30182b300ad01868498703020e5bdc8728afd18f1000600981b30002013c037875501121bc4391871f0e1a5bdc048827105e2) (ReplayFast.packedGroup 6 0x5c44a481fe80930ac403f403da4c601ec01440178032187c30c87230026005c75f80630a72012427a81632d5200f41864063802e112429687c90d020dcc7d88df10b19012675f82d508861c8c000845d0186018200bc72306ca11243348001002e00ee04480cd090e3d7200bc6810e460d8c00586690026112402580190ca20aac221861f0c32109c000822b0f92005c16a80631f6216c41f1821700d65b9411184b116f5005e005800102c60fa418b808303d6225a009cdef1f62004c39186170c3a324405580b90436543403e40139f621a0c3408013294249a4983812f00924a72009c6810d0600640d983411f621634a81836507ba004c16c8017070a05ac10a9233007641a2024c4f91ce9005e2c68fb10f2e2df458480992a1a012425340138b1a3ec404880130f2a1e5c39a8b7d265a543410984008027004c00582f505c632443358539250a234a009c7d5055616347d880910b62005c3358e630a0a19b429f8401084e36c4166814f26ee004a00bc5b10e8a0aac2c68fb12a060b7c1dd8c91260e005c100850c802f005c73c8177011d02462a5948b298a176427b958d066e05c4a8640178b1a089c00b8088811f05bc240847f1fbd022606684812555018e05b8062810f02dc0a64083816e07a203fc0b7013901f605b824680f302dc0e54077816e068a03ac0b7027901ce05080ca80e30284093406981421cfa030c0a10b25016605083f680af02dc212405581420a72029c0a1045d014605b8ad8809f02dc6b8404d81423732022c0b71c61010e05089a6807f028461d403d816e235a01dc0b7021500de05b895e806302dc2f0402f8142074a013c0b7004d00b605089e2805702844f04023816e13b2010c2031705005608180d319e900363a09652801300e4000400784960002002d44709323244001c62304c500060d98007000a00241fa8001089200840018683001a4b4c19d400d800a002405f832f0c460fd40008449000620a491790f304ba0cf2004c005001a110c227806f001236ac3e08619004249e430f8d790026109c00185b1091a2b3c3ea891d137606fca81817b00860cea006c0090f82001430c802124f201bc30f8d791b56003448e84270026008400185b10faa26ec0df817b01950036004800500de36c413786230cce4ff440e8447260e00a417f836480130014311802100060024006844327fa2b3c48e8c0f13ca30445f3829b0a0e300a006c00d0d064b4c00a8003000a188c00486830c3e18640109279123a054c011826d078e0f142228362802b0014009806f0c46109c016400d801a00540158029065e302c6088eab17cd00b600188050d560aac246937721e900ae00a800d0d0601bc967803700260014213866700560fe443488150b6207c41558ebf007900ae074832f0b1a159c0a34015801a1a0c01b806f000a188c3338021000624740a980c10d7209b413780e9065e0054058845d259e004c21383f910d22054015882908a900ae02796f7256a04cc22b94a521690036002842700de111c00980030b62123456787d5123a4ddc164800c804701fc8e4400d80b64722002d469001a15b400280230a1a051a011c0030b6215b40028021014e09642504005800651a47d8858d000a247401194a0800b0084001800d1f621634b1e802308ca4a040024023804215f4065400d80de008493c80970f8a06cc1338667029a0954472800d047e09b401e8194801b00840068359072e0f0c0a98c3b1e8d0036041800d1b622472006c0210009001e01980ad0bea099c97580330ea606bc0038623001a173c0b6400d816600cc00384430c4617d49758753035e543cacc80030466008c004c0210a1a02e411780a3038e1dec3a14007806617d497587530c164cf40d781130166566401092790c560ffc38583af000e0ca401583c4800f00842e7800598764aaa001c057000a001c7d286a900060aac16482cf0b3608ec7f48ff701d6178c0344003805a3b8435480050006001c7d285ef07ea002401788131022219c4569125009a4074213842d001a48942c6900d08160424304808f2e661bc40bc963d2ab205740db402f8006001c7d285ef07ea00dc0f7808903e1002600290210cea000c1fa8007006e3e940048ff6805b0014810867500060fd400380371f4a00b47fb82cf001100b6016805b1fd100b60168f8d007e19a480e86f7000e3e941648003000a025c3888c59201a0b7c21581051fb500b6334901d0dee001c7d282c9065e000c0028087067e3f6c04b8b8f18b2351c9c992f71d2e0c84139831f05260f940bc83c480134a4c03988110b861b3a002c1b300de000c0038fa500124074002900d085600b47c6897710d2205481189bb0f4200bc02d8d4704da2472017c00701223b82016c009203a000c002900d0856099c0038fa5005a00bc037902315ea334c7f482cf0476014c7fb402f80de002480e8003000a403421580071f4a0fd4811897710d220540178ee100521144afd8076805f0024002900d04ce0164016d01d000e3e947dd802d044600bc6a3402d800610ac0038fa5296e206c4338976800b002400287070051001602d802d0012407400180071f4a17bc0028ee1087200c448e97431f761d5c26c403180063b8421c80071f4a17bc00282bf1f761854964827f04764dda016c009004a4074811802d005f)) (q (ReplayFast.packedGroup 5 0xfc06c4009a4d2000c00681b30cce48cc31d80090f1a2b7c1b2400d843606cc1b2835b0f8a1b8c0408799081a1ce401b400985160022005c00d00163ab2006d26900064bac752959924b617d40598019047e004410d933d0c16017402780010072560c2f38045124e143474f400380060ce400180151d5a002c752800d25d65a1423185d10b921cf40fb950f0ea6003c020821d0032017400f816306420c3200fc00b25d6007cac185e7124d007e00080711921005600180330036155c332800325d600a411f805d008d003600192eb24d24c1c58e801b0aae0034136823e801b002c02483648007000c012800d029e1a0400a8023000e007c22f932d0151008e011879d0005008e00a800d0006053c0d98683004a020400f80610001007eac185e706e100560068003029e06cc34086830002006c9fe844b018e08c402f83190dda0b0c0db801528d601340424015801a000c34081b30462112c341801b27fa074402f400d8006016c9348a95260e528400d849d0c12012401a800d002a0d741b24015a9421d0493480490036027c0258023025a106c03a8027036a49ec14c8150801b182401a8157000204241b28363036e003401785ad0109000e02d80290026000c04f9269152a4c1c58e801b28d6182411f804b051a007c0a49284800700a4009801900023ae45ec8015048609e41658003003600f41028189044e030ca359055066608043289715011500f6001801b17b200a400c81b327fa08c4032944b0246098a001c68100522f6475c814f000202e4001803d1a8610c42498079010e0f12001c00317b1016e02d800480bb182c92d85f5002201f2016c4c3095600b2028cae100e62f9c6078f1f17b901263328116808f155c1704045871a019a01ec00509b500c63408422803f493402e401b808e188c1b28363003603cc30f8619007a007c33280311d96064c3e485b7033e347402486e707d201141e2404983be020a018c0470c460d8c01e80492d122d5200dc61f0c32199400d87c10062014415681b307e21dcc063808c809300f4311804706c65a241b280250002081c95680c31bf2069c0cf81ad0b4e16dc0418459129201242c183070b0901260bf837b246e121c8134047807a0014014403d802e01b200fc6830cca004c311801b007a187c311801f040e011c2018df8803f199430f86190026006c03d802903c6007c00881b30ee61e2c03b83f10461007e3328013003601ec014861f0c3206cc3b9801f034a039c50c816905dd007e3328013003601ec014862306c606cc063877308a2104430f86190092066c0b482310636018c00f807680c7006c0248111039e) (q (ReplayFast.packedGroup 3 0x188c002400780a612c401040058002000ca3488968007001400380010036155c001803f03664ff401d800500360ff41038031001e212ca2540078002001400d800300b200ac2638bfa800b000c000802d000a00ac2588bf2800b000c00080390f920014934861f0c46186400b83e30b6e067c1b18681055a0c6c0344005800e007400280e8800f0014305821b0012002c0018001000e187c31183e30052004c00c830300721f2429682ad060a0c8437740078052001c03794690012002c0098303001a16b42c6400d8f924eb45848553061a0c840e24009801200442ab8003001900460048623068e09f4648400d8322) (ReplayFast.packedGroup 2 0x422001430f8009000e005c2db819b000618640058ecb0d021a0c3118363040e211413d80570ace06e41b2819300360004012832f0b1236ac17f838d00a219bc02a81a10962029c0218b0d10b2200c9b48c8280130024002400b80063ec2004c00100360182003c005003600040018895000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33866 : (runProg 6 (evenMask 217) (s33866,get4 s33866 0) p33866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h38 h42 h70 h76 h84 h86 h88 h96 h104 h106 h116 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,(R Z6993 u70 70),(R u1 Z3 1)⟩,⟨Z923,Z4879,(R Z7739 u118 118),Z923⟩,⟨(R Z1762 u106 106),(R Z5381 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2608 49),(R Z6266 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z167,Z3703,Z7163,Z167⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4992 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u38 Z1937 38),(R Z5662 u96 96),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6562 u118 118),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4070 u76 76),Z7294,(R Z481 u42 42)⟩,⟨Z1337,(R (R (R Z5141 u42 42) u96 96) u106 106),Z1337,Z1337⟩,⟨Z2231,(R (R Z5839 u42 42) u106 106),Z2231,Z2231⟩,⟨(R Z3096 u52 52),Z6752,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z720,(R Z4548 u96 96),Z7592,Z720⟩,⟨Z1491,(R Z5289 u84 84),Z1491,Z1491⟩,⟨Z2390,(R Z6067 u70 70),Z2390,Z2390⟩,⟨(R u63 Z3239 63),(R Z6884 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3512,(R (R (R Z7020 u70 70) u104 104) u118 118),(R u65 Z29 65)⟩,⟨Z972,(R (R Z4910 u76 76) u96 96),(R Z7789 u118 118),Z972⟩,⟨Z1814,(R Z5415 u86 86),Z1814,Z1814⟩,⟨(R u116 Z2687 116),Z6420,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R Z244 u70 70),Z3762,Z7192,(R Z244 u70 70)⟩,⟨Z1282,(R Z5019 u76 76),Z1282,Z1282⟩,⟨(R Z2024 u104 104),(R Z5728 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6634 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4190 u84 84) u86 86),(R Z7351 u118 118),(R u15 Z531 15)⟩,⟨Z1382,(R (R Z5195 u84 84) u86 86),Z1382,Z1382⟩,⟨Z2261,Z5860,Z2261,Z2261⟩,⟨Z3116,Z6781,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z745 79),Z4678,Z7634,(R u79 Z745 79)⟩,⟨Z1511,(R Z5311 u84 84),Z1511,Z1511⟩,⟨Z2465,Z6106,Z2465,Z2465⟩,⟨(R u127 Z3259 127),(R Z6908 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,Z7052,(R u65 Z64 65)⟩,⟨Z1065,(R (R Z4935 u76 76) u84 84),Z1065,Z1065⟩,⟨(R u116 Z1847 116),(R Z5536 u96 96),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2750 u118 118),(R Z6468 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3831,Z7229,(R u79 Z341 79)⟩,⟨Z1299,(R Z5044 u76 76),Z1299,Z1299⟩,⟨(R u38 Z2042 38),(R (R Z5761 u42 42) u106 106),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z3006,(R Z6684 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4270 u86 86) u96 96),Z7423,(R u15 Z621 15)⟩,⟨Z1404,(R (R (R Z5228 u42 42) u84 84) u106 106),Z1404,Z1404⟩,⟨Z2295,(R Z5955 u70 70),Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z6828,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4761 u42 42) u106 106),(R Z7660 u104 104),(R u15 Z763 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5334 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2515 49),(R Z6162 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R Z6931 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,(R Z7116 u118 118),(R u65 Z128 65)⟩,⟨(R Z1097 u24 24),(R Z4956 u76 76),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R Z1919 u102 102),Z5576,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6527 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R Z7255 u118 118),(R u1 Z414 1)⟩,⟨Z1321,(R (R (R Z5081 u42 42) u86 86) u106 106),Z1321,Z1321⟩,⟨(R Z2130 u106 106),Z5784,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),(R (R Z6724 u70 70) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z689,(R Z4426 u96 96),(R Z7481 u118 118),Z689⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R (R Z5261 u42 42) u84 84) u96 96) u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2344,(R Z6004 u104 104),Z2344,Z2344⟩,⟨Z3213,(R Z6849 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4789 u86 86),Z7700,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1630 u24 24),(R Z5362 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2540 113),(R Z6207 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R Z6970 u70 70),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,(R (R Z6999 u70 70) u118 118),(R u1 Z12 1)⟩,⟨Z935,(R (R Z4884 u42 42) u106 106),(R Z7746 u118 118),Z935⟩,⟨Z1786,(R (R (R Z5397 u42 42) u86 86) u106 106),Z1786,Z1786⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6286 u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3718,Z7173,(R Z190 u84 84)⟩,⟨Z1236,(R (R (R (R Z5005 u42 42) u76 76) u96 96) u106 106),Z1236,Z1236⟩,⟨(R u38 Z1941 38),(R (R Z5691 u42 42) u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2920 49),Z6568,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4082 u76 76),Z7321,(R Z485 u42 42)⟩,⟨Z1341,Z5149,Z1341,Z1341⟩,⟨Z2238,(R (R Z5843 u42 42) u106 106),Z2238,Z2238⟩,⟨Z3101,Z6756,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4622 u42 42) u106 106),(R Z7605 u104 104),(R u15 Z726 15)⟩,⟨Z1497,(R (R (R Z5293 u42 42) u84 84) u106 106),Z1497,Z1497⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6076 u70 70) u104 104),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3247 63),(R Z6891 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z35,Z3524,(R (R Z7029 u70 70) u118 118),Z35⟩,⟨(R (R Z992 u24 24) u52 52),(R Z4919 u76 76),(R Z7813 u118 118),(R (R Z992 u24 24) u52 52)⟩,⟨Z1819,(R (R Z5466 u42 42) u106 106),Z1819,Z1819⟩,⟨(R u116 (R Z2696 u84 84) 116),Z6432,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩⟩,⟨⟨(R u38 Z267 38),Z3767,Z7196,(R u38 Z267 38)⟩,⟨Z1287,(R Z5031 u76 76),Z1287,Z1287⟩,⟨Z2029,(R (R (R Z5733 u42 42) u96 96) u106 106),Z2029,Z2029⟩,⟨Z2965,(R Z6640 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4210 u84 84) u96 96),(R Z7363 u104 104),(R u79 Z556 79)⟩,⟨Z1390,(R (R Z5200 u84 84) u86 86),Z1390,Z1390⟩,⟨(R Z2265 u42 42),Z5871,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u63 Z3125 63),Z6788,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4718,Z7638,(R u79 Z749 79)⟩,⟨Z1515,(R (R Z5316 u86 86) u96 96),Z1515,Z1515⟩,⟨Z2479,Z6124,Z2479,Z2479⟩,⟨Z3264,(R Z6912 u70 70),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,Z7070,(R u65 Z71 65)⟩,⟨(R Z1074 u86 86),(R (R Z4939 u76 76) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u116 Z1858 116),(R (R Z5544 u42 42) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u38 Z2767 38),(R Z6487 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z353,Z3848,Z7233,Z353⟩,⟨Z1303,(R Z5052 u76 76),Z1303,Z1303⟩,⟨(R u38 Z2046 38),Z5765,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z3014 u106 106),(R Z6710 u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4290 u86 86),(R Z7432 u118 118),(R u79 Z646 79)⟩,⟨Z1408,(R Z5232 u84 84),Z1408,Z1408⟩,⟨Z2319,Z5966,Z2319,Z2319⟩,⟨Z3184,Z6834,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4773 u84 84) u96 96),(R (R Z7671 u104 104) u118 118),(R u15 Z767 15)⟩,⟨Z1553,(R Z5339 u86 86),Z1553,Z1553⟩,⟨(R u113 Z2526 113),Z6172,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),(R Z6937 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z141,Z3641,Z7127,Z141⟩,⟨(R Z1153 u24 24),(R Z4971 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u38 Z1925 38),(R Z5598 u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2846 127),Z6538,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R Z7263 u118 118),(R u65 Z437 65)⟩,⟨Z1325,(R Z5086 u86 86),Z1325,Z1325⟩,⟨Z2135,(R (R Z5819 u42 42) u106 106),Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R (R Z6729 u70 70) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z695,Z4462,Z7573,Z695⟩,⟨Z1452,(R (R Z5266 u84 84) u96 96),Z1452,Z1452⟩,⟨(R u38 Z2350 38),(R Z6023 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3222,(R Z6861 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z877,Z4816,(R (R Z7716 u104 104) u118 118),Z877⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5367 u86 86) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6226 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,(R (R Z6975 u70 70) u104 104),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R (R Z7007 u70 70) u118 118),(R u65 Z20 65)⟩,⟨Z943,(R (R Z4888 u42 42) u106 106),(R (R Z7752 u104 104) u118 118),Z943⟩,⟨Z1796,(R (R (R Z5402 u42 42) u86 86) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2634 113),(R Z6322 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3729,Z7178,Z194⟩,⟨Z1260,(R (R Z5010 u76 76) u96 96),Z1260,Z1260⟩,⟨(R u38 Z1949 38),(R Z5709 u96 96),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u49 Z2930 49),Z6600,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4106 u76 76),(R Z7336 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1366,(R (R Z5172 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2247,(R (R Z5848 u42 42) u106 106),Z2247,Z2247⟩,⟨(R u116 Z3108 116),Z6760,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z731 15),Z4642,(R (R Z7616 u104 104) u118 118),(R u15 Z731 15)⟩,⟨Z1502,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6087 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3538,Z7038,(R u1 Z39 1)⟩,⟨Z1025,(R (R Z4924 u76 76) u84 84),(R Z7826 u104 104),Z1025⟩,⟨Z1825,(R (R Z5493 u42 42) u106 106),Z1825,Z1825⟩,⟨Z2700,(R Z6444 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z315 15),Z3810,Z7215,(R u15 Z315 15)⟩,⟨Z1291,(R Z5035 u76 76),Z1291,Z1291⟩,⟨(R u38 Z2034 38),(R (R (R Z5737 u42 42) u96 96) u106 106),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2989 u42 42),(R Z6651 u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z579,(R Z4230 u84 84),(R Z7377 u104 104),Z579⟩,⟨Z1395,(R (R Z5205 u84 84) u86 86),Z1395,Z1395⟩,⟨Z2276,Z5895,Z2276,Z2276⟩,⟨(R u127 Z3151 127),Z6813,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4737 u76 76),Z7644,(R u79 Z753 79)⟩,⟨Z1519,(R Z5323 u86 86),Z1519,Z1519⟩,⟨(R Z2502 u104 104),Z6136,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3268 63),(R Z6919 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,Z7096,(R u1 Z92 1)⟩,⟨Z1083,(R (R Z4944 u76 76) u86 86),Z1083,Z1083⟩,⟨(R Z1866 u104 104),Z5565,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2775,Z6496,Z2775,Z2775⟩⟩,⟨⟨(R Z377 u24 24),Z3860,(R Z7241 u104 104),(R Z377 u24 24)⟩,⟨Z1307,(R Z5065 u84 84),Z1307,Z1307⟩,⟨Z2050,(R (R Z5771 u42 42) u106 106),Z2050,Z2050⟩,⟨Z3018,(R Z6715 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4342 u42 42) u106 106),Z7439,(R u79 Z657 79)⟩,⟨Z1412,(R Z5239 u84 84),Z1412,Z1412⟩,⟨Z2329,Z5984,Z2329,Z2329⟩,⟨Z3196,Z6839,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z793 79),(R Z4778 u84 84),Z7681,(R u79 Z793 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5345 u42 42) u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z6188,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,(R Z6945 u70 70),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z159,Z3651,(R Z7135 u118 118),Z159⟩,⟨(R u88 Z1159 88),(R Z4976 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u38 Z1929 38),(R (R Z5610 u42 42) u106 106),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2852 127),(R Z6544 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4024 u42 42) u106 106),(R Z7272 u104 104),(R u65 Z447 65)⟩,⟨Z1329,(R (R Z5108 u42 42) u106 106),Z1329,Z1329⟩,⟨Z2214,Z5823,Z2214,Z2214⟩,⟨Z3071,Z6733,Z3071,Z3071⟩⟩,⟨⟨Z704,Z4498,(R Z7581 u104 104),Z704⟩,⟨Z1471,(R Z5271 u84 84),Z1471,Z1471⟩,⟨(R u38 Z2357 38),(R Z6036 u70 70),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3228 u118 118),(R Z6868 u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z889,(R Z4855 u96 96),Z7726,Z889⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5372 u86 86) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6242,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3413,(R Z6981 u70 70),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R (R Z7014 u70 70) u118 118),(R u65 Z24 65)⟩,⟨(R Z965 u84 84),Z4898,(R Z7764 u118 118),(R Z965 u84 84)⟩,⟨Z1808,(R Z5411 u86 86),Z1808,Z1808⟩,⟨(R u116 Z2679 116),Z6407,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,Z7187,(R u65 Z233 65)⟩,⟨Z1267,(R Z5015 u76 76),Z1267,Z1267⟩,⟨Z2002,(R Z5714 u96 96),Z2002,Z2002⟩,⟨(R u113 Z2946 113),(R Z6623 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4142,Z7343,(R (R Z511 u76 76) u106 106)⟩,⟨Z1375,(R (R Z5176 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2251,(R (R Z5852 u42 42) u106 106),Z2251,Z2251⟩,⟨(R u116 Z3112 116),Z6768,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4658 u42 42) u106 106),Z7626,(R u15 Z741 15)⟩,⟨Z1507,(R Z5307 u84 84),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6096 u70 70) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6904 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,Z7045,(R u1 Z43 1)⟩,⟨Z1046,(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106),(R Z7848 u118 118),Z1046⟩,⟨Z1833,(R (R Z5525 u42 42) u106 106),Z1833,Z1833⟩,⟨(R u113 Z2739 113),Z6456,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3826,(R Z7225 u118 118),(R u79 Z331 79)⟩,⟨Z1295,(R (R (R Z5039 u42 42) u76 76) u106 106),Z1295,Z1295⟩,⟨Z2038,(R Z5748 u96 96),Z2038,Z2038⟩,⟨Z2995,(R Z6667 u118 118),Z2995,Z2995⟩⟩,⟨⟨Z588,(R Z4259 u86 86),(R Z7390 u118 118),Z588⟩,⟨Z1400,(R Z5222 u84 84),Z1400,Z1400⟩,⟨(R (R Z2291 u76 76) u106 106),Z5915,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3162 127),(R Z6822 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z758,(R Z4745 u76 76),(R Z7650 u118 118),Z758⟩,⟨Z1532,(R (R Z5329 u86 86) u96 96),Z1532,Z1532⟩,⟨(R u49 Z2509 49),(R Z6144 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),(R Z6924 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,Z7106,(R u65 Z117 65)⟩,⟨Z1093,(R (R Z4948 u76 76) u86 86),Z1093,Z1093⟩,⟨Z1911,(R (R Z5570 u42 42) u106 106),Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R Z6508 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z396 88),Z3864,Z7248,(R u88 Z396 88)⟩,⟨Z1317,(R Z5074 u86 86),Z1317,Z1317⟩,⟨(R Z2107 u42 42),Z5775,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3025 63),(R Z6720 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z669,(R (R Z4394 u42 42) u106 106),(R Z7451 u118 118),Z669⟩,⟨Z1424,(R Z5245 u84 84),Z1424,Z1424⟩,⟨Z2340,Z5992,Z2340,Z2340⟩,⟨Z3201,Z6843,Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4783 u84 84),(R Z7690 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1618,(R (R Z5352 u86 86) u96 96),Z1618,Z1618⟩,⟨(R u113 Z2534 113),Z6196,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3328,(R Z6962 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z163,Z3682,(R Z7153 u104 104),Z163⟩,⟨Z1181,(R (R (R Z4984 u42 42) u76 76) u106 106),Z1181,Z1181⟩,⟨(R u38 Z1933 38),(R (R Z5636 u42 42) u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2882 u24 24) u52 52),Z6550,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨Z455,(R (R Z4058 u76 76) u86 86),(R Z7281 u118 118),Z455⟩,⟨Z1333,(R (R Z5131 u42 42) u106 106),Z1333,Z1333⟩,⟨Z2223,Z5832,Z2223,Z2223⟩,⟨(R Z3092 u52 52),Z6744,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z713,(R (R (R Z4526 u42 42) u96 96) u106 106),(R Z7586 u118 118),Z713⟩,⟨Z1480,(R Z5276 u84 84),Z1480,Z1480⟩,⟨(R u38 Z2368 38),(R Z6060 u70 70),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3234 63),Z6877,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z914 u84 84),Z4862,(R Z7734 u104 104),(R Z914 u84 84)⟩,⟨(R Z1736 u42 42),(R Z5377 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2576 113),Z6250,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3432,(R Z6987 u70 70),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R (R Z6994 u70 70) u104 104),(R u1 Z5 1)⟩,⟨Z925,Z4880,(R Z7741 u104 104),Z925⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5390 u42 42) u86 86) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2610 49),Z6270,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z174,Z3704,(R Z7165 u118 118),Z174⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R (R Z4995 u42 42) u76 76) u106 106),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u38 Z1938 38),(R (R Z5680 u42 42) u106 106),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6563 u118 118),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4074 u76 76),Z7295,(R Z482 u42 42)⟩,⟨Z1338,(R Z5144 u96 96),Z1338,Z1338⟩,⟨Z2235,(R (R Z5840 u42 42) u106 106),Z2235,Z2235⟩,⟨(R Z3097 u52 52),Z6753,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4550 u96 96),(R Z7595 u118 118),(R Z721 u70 70)⟩,⟨Z1494,(R Z5290 u84 84),Z1494,Z1494⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6072 u70 70),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3241 63),(R Z6886 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,(R (R Z7021 u70 70) u104 104),(R u65 Z30 65)⟩,⟨Z973,(R Z4913 u76 76),(R Z7798 u104 104),Z973⟩,⟨Z1815,(R Z5417 u86 86),Z1815,Z1815⟩,⟨(R u116 Z2690 116),(R Z6422 u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z261,Z3763,Z7193,Z261⟩,⟨Z1283,(R Z5020 u76 76),Z1283,Z1283⟩,⟨(R Z2025 u104 104),(R Z5729 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6635 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4191 u84 84) u86 86),(R Z7355 u104 104),(R u79 Z550 79)⟩,⟨Z1387,(R (R Z5196 u84 84) u86 86),Z1387,Z1387⟩,⟨Z2262,Z5864,Z2262,Z2262⟩,⟨(R u116 Z3117 116),Z6782,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u79 Z746 79),Z4686,Z7635,(R u79 Z746 79)⟩,⟨Z1512,(R Z5313 u86 86),Z1512,Z1512⟩,⟨Z2476,Z6108,Z2476,Z2476⟩,⟨(R u127 Z3260 127),(R Z6909 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3577,Z7053,(R u65 Z65 65)⟩,⟨(R Z1070 u86 86),(R (R Z4936 u76 76) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u116 Z1852 116),(R Z5538 u96 96),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u38 Z2756 38),Z6472,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3832,Z7230,(R u79 Z343 79)⟩,⟨Z1300,(R Z5045 u76 76),Z1300,Z1300⟩,⟨(R u38 Z2043 38),Z5762,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3009,Z6688,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z622 15),(R Z4282 u86 86),Z7424,(R u15 Z622 15)⟩,⟨Z1405,(R Z5229 u84 84),Z1405,Z1405⟩,⟨Z2300,Z5960,Z2300,Z2300⟩,⟨Z3175,Z6829,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4768 u84 84) u86 86),(R Z7665 u118 118),(R u15 Z764 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5335 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2518 49),(R Z6163 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),(R Z6934 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,(R Z7121 u104 104),(R u65 Z129 65)⟩,⟨(R Z1098 u24 24),(R Z4966 u76 76),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z1920 u102 102),Z5581,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2837 127),Z6532,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3876,Z7256,(R u1 Z415 1)⟩,⟨Z1322,(R Z5082 u86 86),Z1322,Z1322⟩,⟨(R Z2131 u106 106),Z5787,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6725 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z690,Z4430,(R Z7488 u118 118),Z690⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5262 u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2345,Z6008,Z2345,Z2345⟩,⟨Z3215,Z6851,Z3215,Z3215⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4791 u86 86),(R Z7710 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1631 u24 24),(R (R Z5363 u86 86) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2541,(R Z6208 u104 104),Z2541,Z2541⟩,⟨Z3359,(R Z6971 u70 70),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3488,(R Z7000 u70 70),(R u1 Z14 1)⟩,⟨Z938,(R (R Z4885 u42 42) u106 106),(R Z7748 u104 104),Z938⟩,⟨Z1787,(R (R (R Z5399 u42 42) u86 86) u106 106),Z1787,Z1787⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6290,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3719,Z7175,(R (R Z191 u76 76) u84 84)⟩,⟨Z1247,(R (R Z5006 u76 76) u96 96),Z1247,Z1247⟩,⟨(R u38 Z1942 38),(R (R Z5692 u42 42) u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2921 49),(R Z6576 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z491,(R Z4090 u76 76),(R Z7325 u104 104),Z491⟩,⟨Z1343,(R (R Z5150 u42 42) u106 106),Z1343,Z1343⟩,⟨Z2240,(R (R Z5844 u42 42) u106 106),Z2240,Z2240⟩,⟨(R u116 Z3105 116),(R Z6757 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4623 u42 42) u106 106),(R Z7612 u104 104),(R u15 Z727 15)⟩,⟨Z1499,(R (R (R Z5294 u42 42) u84 84) u106 106),Z1499,Z1499⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6082 u70 70),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),(R Z6893 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,(R Z7030 u70 70),(R u1 Z36 1)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4920 u76 76),(R Z7818 u104 104),(R (R Z995 u24 24) u52 52)⟩,⟨Z1820,(R (R Z5481 u42 42) u106 106),Z1820,Z1820⟩,⟨(R u116 (R Z2697 u84 84) 116),(R Z6441 u118 118),(R u116 (R Z2697 u84 84) 116),(R u116 (R Z2697 u84 84) 116)⟩⟩,⟨⟨Z268,Z3771,Z7197,Z268⟩,⟨Z1288,(R Z5032 u76 76),Z1288,Z1288⟩,⟨(R u38 Z2031 38),(R (R (R Z5734 u42 42) u96 96) u106 106),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2978,(R (R Z6647 u104 104) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4212 u84 84) u96 96),(R Z7370 u104 104),(R u79 Z557 79)⟩,⟨Z1392,(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106),Z1392,Z1392⟩,⟨(R Z2266 u42 42),Z5875,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3127 63),(R Z6791 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4733 u76 76),(R Z7641 u118 118),(R u79 Z750 79)⟩,⟨Z1516,(R Z5317 u86 86),Z1516,Z1516⟩,⟨Z2492,Z6128,Z2492,Z2492⟩,⟨(R u63 Z3265 63),(R (R Z6915 u70 70) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3598,(R Z7075 u104 104),(R Z87 u70 70)⟩,⟨Z1075,(R (R Z4940 u76 76) u86 86),Z1075,Z1075⟩,⟨Z1859,Z5547,Z1859,Z1859⟩,⟨Z2768,(R Z6488 u118 118),Z2768,Z2768⟩⟩,⟨⟨Z366,Z3849,Z7234,Z366⟩,⟨Z1304,(R Z5054 u76 76),Z1304,Z1304⟩,⟨Z2047,(R (R Z5768 u42 42) u106 106),Z2047,Z2047⟩,⟨(R Z3015 u106 106),(R Z6711 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4298 u86 86),Z7433,(R u79 Z647 79)⟩,⟨Z1409,(R Z5234 u84 84),Z1409,Z1409⟩,⟨Z2326,Z5968,Z2326,Z2326⟩,⟨Z3188,Z6835,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z768 15),(R Z4774 u84 84),(R Z7672 u104 104),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5340 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),Z6174,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u96 96),(R (R Z6939 u70 70) u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z152,Z3642,Z7129,Z152⟩,⟨(R Z1154 u24 24),(R (R (R Z4972 u42 42) u76 76) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u38 Z1926 38),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2847 127),Z6539,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R Z7265 u104 104),(R u65 Z440 65)⟩,⟨Z1326,(R Z5087 u86 86),Z1326,Z1326⟩,⟨Z2189,(R (R Z5820 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z6730 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z696,(R Z4470 u96 96),(R Z7576 u118 118),Z696⟩,⟨Z1453,(R (R Z5267 u84 84) u96 96),Z1453,Z1453⟩,⟨Z2351,Z6028,Z2351,Z2351⟩,⟨(R Z3224 u118 118),(R Z6863 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z885,(R (R Z4819 u42 42) u106 106),(R Z7717 u104 104),Z885⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5369 u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6228 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,(R Z6977 u70 70),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R (R Z7009 u70 70) u104 104),(R u65 Z21 65)⟩,⟨Z960,Z4889,(R Z7753 u104 104),Z960⟩,⟨Z1797,(R Z5404 u86 86),Z1797,Z1797⟩,⟨(R u113 Z2635 113),(R Z6342 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3730,(R Z7181 u104 104),(R u1 Z200 1)⟩,⟨Z1262,(R (R Z5011 u76 76) u96 96),Z1262,Z1262⟩,⟨Z1978,(R (R (R Z5710 u42 42) u96 96) u106 106),Z1978,Z1978⟩,⟨(R u49 Z2932 49),(R Z6603 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4114 u76 76),Z7338,(R (R Z508 u76 76) u106 106)⟩,⟨Z1369,(R (R Z5173 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2248,(R (R Z5849 u42 42) u106 106),Z2248,Z2248⟩,⟨Z3109,(R Z6762 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4649 u42 42) u106 106),(R Z7617 u104 104),(R u15 Z734 15)⟩,⟨Z1503,(R Z5299 u84 84),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6088 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6900 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,Z7040,(R u1 Z40 1)⟩,⟨Z1027,(R (R (R Z4926 u76 76) u84 84) u96 96),(R (R Z7828 u104 104) u118 118),Z1027⟩,⟨Z1827,(R Z5510 u96 96),Z1827,Z1827⟩,⟨(R u49 Z2706 49),Z6448,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3813,Z7216,(R u15 Z318 15)⟩,⟨Z1292,(R (R (R Z5036 u42 42) u76 76) u106 106),Z1292,Z1292⟩,⟨Z2035,(R Z5742 u96 96),Z2035,Z2035⟩,⟨(R Z2990 u42 42),(R Z6652 u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z580,(R Z4238 u84 84),(R Z7378 u104 104),Z580⟩,⟨Z1396,(R (R Z5206 u84 84) u86 86),Z1396,Z1396⟩,⟨Z2285,Z5903,Z2285,Z2285⟩,⟨(R u127 Z3152 127),(R Z6816 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4740 u76 76) u96 96),(R Z7645 u104 104),(R u79 Z754 79)⟩,⟨Z1520,(R Z5325 u86 86),Z1520,Z1520⟩,⟨Z2503,Z6140,Z2503,Z2503⟩,⟨(R u63 Z3269 63),(R Z6920 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R Z7100 u104 104),(R u1 Z104 1)⟩,⟨Z1084,(R (R (R (R Z4945 u42 42) u76 76) u86 86) u106 106),Z1084,Z1084⟩,⟨Z1871,(R (R Z5566 u42 42) u106 106),Z1871,Z1871⟩,⟨Z2806,Z6500,Z2806,Z2806⟩⟩,⟨⟨(R Z378 u24 24),Z3861,Z7243,(R Z378 u24 24)⟩,⟨Z1308,(R (R (R Z5066 u42 42) u84 84) u106 106),Z1308,Z1308⟩,⟨Z2083,(R (R Z5772 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u63 Z3019 63),(R Z6716 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4370,(R Z7442 u118 118),(R u79 Z658 79)⟩,⟨Z1413,(R (R (R Z5240 u42 42) u84 84) u106 106),Z1413,Z1413⟩,⟨Z2330,Z5986,Z2330,Z2330⟩,⟨Z3198,Z6840,Z3198,Z3198⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4780 u84 84),(R Z7687 u118 118),(R (R Z810 u76 76) u96 96)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5346 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),Z6190,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R Z6959 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z160,Z3654,(R Z7138 u104 104),Z160⟩,⟨(R u88 Z1161 88),(R Z4978 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u38 Z1930 38),(R (R Z5632 u42 42) u106 106),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2855,Z6546,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z449 65),Z4034,(R Z7273 u104 104),(R u65 Z449 65)⟩,⟨Z1330,Z5114,Z1330,Z1330⟩,⟨Z2217,Z5824,Z2217,Z2217⟩,⟨Z3075,Z6737,Z3075,Z3075⟩⟩,⟨⟨Z707,Z4506,Z7582,Z707⟩,⟨Z1473,(R Z5273 u84 84),Z1473,Z1473⟩,⟨(R u38 Z2362 38),(R Z6038 u70 70),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3229 u118 118),(R Z6872 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4857 u96 96),(R Z7728 u118 118),(R (R Z911 u84 84) u86 86)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5374 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6244,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3417,(R Z6982 u70 70),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R (R Z7016 u70 70) u104 104),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z4899,(R Z7768 u118 118),(R Z966 u84 84)⟩,⟨Z1809,(R Z5412 u86 86),Z1809,Z1809⟩,⟨(R u116 Z2681 116),Z6408,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,Z7189,(R u65 Z237 65)⟩,⟨Z1268,(R Z5016 u76 76),Z1268,Z1268⟩,⟨Z2015,(R Z5715 u96 96),Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z6628,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,(R Z4146 u96 96),Z7344,Z512⟩,⟨Z1376,(R (R Z5177 u42 42) u106 106),Z1376,Z1376⟩,⟨Z2252,Z5853,Z2252,Z2252⟩,⟨Z3113,(R Z6772 u104 104),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4659 u42 42) u106 106),(R Z7628 u118 118),(R u79 Z742 79)⟩,⟨Z1508,(R Z5308 u84 84),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6099 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6905 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3560,(R Z7046 u104 104),(R u1 Z44 1)⟩,⟨Z1048,(R (R Z4931 u76 76) u84 84),Z1048,Z1048⟩,⟨Z1836,Z5531,Z1836,Z1836⟩,⟨(R u113 Z2743 113),Z6460,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3827,Z7226,(R u79 Z334 79)⟩,⟨Z1296,(R (R (R Z5040 u42 42) u76 76) u106 106),Z1296,Z1296⟩,⟨Z2039,(R Z5749 u96 96),Z2039,Z2039⟩,⟨Z2998,Z6672,Z2998,Z2998⟩⟩,⟨⟨Z589,(R Z4262 u86 86),(R Z7397 u118 118),Z589⟩,⟨Z1401,(R (R Z5224 u84 84) u96 96),Z1401,Z1401⟩,⟨(R (R Z2292 u76 76) u106 106),Z5931,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3163 127),Z6824,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4747 u76 76),(R Z7653 u104 104),(R u15 Z759 15)⟩,⟨Z1533,(R Z5330 u86 86),Z1533,Z1533⟩,⟨(R u49 Z2510 49),Z6148,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),(R (R Z6925 u70 70) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,Z7107,(R u65 Z118 65)⟩,⟨Z1094,(R (R Z4949 u76 76) u86 86),Z1094,Z1094⟩,⟨Z1912,(R (R Z5571 u42 42) u106 106),Z1912,Z1912⟩,⟨(R u63 Z2815 63),Z6512,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3866,Z7249,(R (R Z401 u70 70) u104 104)⟩,⟨Z1318,(R Z5076 u86 86),Z1318,Z1318⟩,⟨(R Z2108 u42 42),Z5776,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3037 63),(R Z6721 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z671,Z4406,(R Z7459 u118 118),Z671⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z5251 u42 42) u84 84) u106 106),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2341,Z5995,Z2341,Z2341⟩,⟨Z3203,Z6844,Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4785 u86 86),Z7692,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1627 u24 24),(R Z5353 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2536 113),Z6200,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,(R (R Z6964 u70 70) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z164,Z3683,(R Z7154 u104 104),Z164⟩,⟨(R u88 Z1218 88),(R Z4985 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u38 Z1934 38),(R Z5653 u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2883 u24 24),Z6551,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z459,(R (R Z4060 u76 76) u86 86),(R Z7285 u118 118),Z459⟩,⟨Z1334,Z5134,Z1334,Z1334⟩,⟨Z2224,Z5833,Z2224,Z2224⟩,⟨(R Z3093 u52 52),(R Z6746 u118 118),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z716,(R Z4530 u96 96),Z7587,Z716⟩,⟨Z1481,(R (R (R Z5285 u42 42) u84 84) u106 106),Z1481,Z1481⟩,⟨Z2377,(R Z6062 u70 70),Z2377,Z2377⟩,⟨(R u63 Z3235 63),(R Z6879 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z915 u86 86),Z4864,Z7735,(R Z915 u86 86)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5378 u86 86),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2577 113),Z6252,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3434,(R Z6988 u70 70),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,(R Z6996 u70 70),(R u1 Z6 1)⟩,⟨Z926,Z4881,Z7743,Z926⟩,⟨Z1765,(R Z5393 u86 86),Z1765,Z1765⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6274,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z180,Z3706,Z7166,Z180⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5002 u76 76) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u38 Z1939 38),(R (R Z5687 u42 42) u106 106),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2912,(R Z6564 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4078 u76 76) u96 96),(R Z7300 u104 104),(R Z483 u42 42)⟩,⟨Z1339,(R Z5146 u96 96),Z1339,Z1339⟩,⟨Z2236,(R (R Z5841 u42 42) u106 106),Z2236,Z2236⟩,⟨(R u116 Z3099 116),Z6754,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R Z722 u70 70),Z4566,(R Z7598 u104 104),(R Z722 u70 70)⟩,⟨Z1495,(R Z5291 u84 84),Z1495,Z1495⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z6074 u70 70) u104 104),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3242 63),(R Z6889 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,(R (R Z7025 u70 70) u118 118),(R u65 Z31 65)⟩,⟨Z978,(R (R (R Z4914 u42 42) u76 76) u106 106),(R (R Z7801 u104 104) u118 118),Z978⟩,⟨Z1817,(R (R Z5447 u42 42) u106 106),Z1817,Z1817⟩,⟨(R u116 Z2694 116),Z6428,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u38 Z262 38),Z3764,Z7194,(R u38 Z262 38)⟩,⟨Z1285,(R (R (R Z5029 u42 42) u76 76) u106 106),Z1285,Z1285⟩,⟨(R Z2027 u104 104),(R Z5730 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6636 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4198 u84 84),Z7357,(R u79 Z551 79)⟩,⟨Z1388,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1388,Z1388⟩,⟨(R Z2263 u42 42),Z5869,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3120,Z6783,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z747 79),Z4710,(R Z7636 u104 104),(R u79 Z747 79)⟩,⟨Z1513,(R Z5314 u86 86),Z1513,Z1513⟩,⟨Z2477,Z6112,Z2477,Z2477⟩,⟨(R u127 Z3261 127),(R (R Z6910 u70 70) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,Z7060,(R u65 Z69 65)⟩,⟨(R Z1071 u86 86),(R (R Z4937 u76 76) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1853,(R Z5539 u96 96),Z1853,Z1853⟩,⟨Z2757,Z6474,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z344 79),Z3842,(R Z7231 u104 104),(R u79 Z344 79)⟩,⟨Z1301,(R Z5047 u76 76),Z1301,Z1301⟩,⟨(R u38 Z2044 38),Z5763,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z3012 u106 106),(R Z6695 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4286 u42 42) u86 86) u106 106),(R Z7427 u104 104),(R u15 Z634 15)⟩,⟨Z1406,(R Z5230 u84 84),Z1406,Z1406⟩,⟨Z2317,Z5962,Z2317,Z2317⟩,⟨Z3177,Z6830,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z765 15),(R Z4770 u84 84),(R Z7668 u104 104),(R u15 Z765 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5336 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2524 49),Z6168,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R Z6935 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,Z7123,(R u65 Z130 65)⟩,⟨(R Z1102 u24 24),(R (R Z4968 u76 76) u96 96),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z1922 u102 102),Z5583,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2840 127),Z6535,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3879,(R Z7258 u104 104),(R u1 Z426 1)⟩,⟨Z1323,(R Z5083 u86 86),Z1323,Z1323⟩,⟨(R Z2133 u106 106),(R (R Z5817 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),(R Z6726 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z691,Z4446,Z7567,Z691⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5264 u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2347,Z6011,Z2347,Z2347⟩,⟨Z3216,(R Z6854 u118 118),Z3216,Z3216⟩⟩,⟨⟨Z864,(R (R (R Z4792 u42 42) u86 86) u106 106),(R Z7713 u104 104),Z864⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5365 u86 86) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6212,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,(R Z6972 u70 70),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R (R Z7002 u70 70) u104 104),(R u1 Z18 1)⟩,⟨Z940,(R (R Z4886 u42 42) u106 106),(R Z7749 u104 104),Z940⟩,⟨Z1788,(R (R (R Z5400 u42 42) u86 86) u106 106),Z1788,Z1788⟩,⟨(R u113 Z2632 113),Z6292,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3724,Z7176,(R (R Z192 u76 76) u84 84)⟩,⟨Z1256,(R (R Z5008 u76 76) u96 96),Z1256,Z1256⟩,⟨(R u38 Z1943 38),Z5701,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2927 49),Z6583,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z502,(R Z4098 u76 76),Z7332,Z502⟩,⟨Z1355,(R (R Z5165 u42 42) u106 106),Z1355,Z1355⟩,⟨Z2241,(R (R Z5845 u42 42) u106 106),Z2241,Z2241⟩,⟨(R u116 Z3106 116),Z6758,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u15 Z728 15),Z4626,(R Z7613 u104 104),(R u15 Z728 15)⟩,⟨Z1500,(R (R (R Z5295 u42 42) u84 84) u106 106),Z1500,Z1500⟩,⟨Z2401,(R Z6083 u70 70),Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R (R Z6894 u70 70) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,(R (R Z7032 u70 70) u118 118),(R u1 Z37 1)⟩,⟨(R (R Z996 u24 24) u52 52),(R (R (R Z4921 u76 76) u84 84) u86 86),(R Z7823 u104 104),(R (R Z996 u24 24) u52 52)⟩,⟨Z1822,(R (R Z5490 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u116 (R Z2698 u84 84) 116),(R Z6442 u118 118),(R u116 (R Z2698 u84 84) 116),(R u116 (R Z2698 u84 84) 116)⟩⟩,⟨⟨Z300,Z3773,(R Z7200 u118 118),Z300⟩,⟨Z1289,(R Z5033 u76 76),Z1289,Z1289⟩,⟨(R u38 Z2032 38),(R (R (R Z5735 u42 42) u96 96) u106 106),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2987,(R (R Z6648 u104 104) u118 118),Z2987,Z2987⟩⟩,⟨⟨(R Z562 u76 76),(R Z4214 u84 84),Z7372,(R Z562 u76 76)⟩,⟨Z1393,(R (R Z5202 u84 84) u86 86),Z1393,Z1393⟩,⟨Z2273,(R Z5879 u70 70),Z2273,Z2273⟩,⟨(R u63 Z3128 63),Z6807,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4734 u76 76) u84 84),Z7642,(R u79 Z751 79)⟩,⟨Z1517,(R (R (R Z5320 u42 42) u86 86) u106 106),Z1517,Z1517⟩,⟨Z2493,Z6130,Z2493,Z2493⟩,⟨(R u63 Z3266 63),(R Z6916 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z88,Z3604,(R Z7080 u118 118),Z88⟩,⟨Z1081,(R (R (R Z4941 u76 76) u86 86) u96 96),Z1081,Z1081⟩,⟨(R u116 Z1860 116),Z5550,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u38 Z2769 38),Z6492,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z375,Z3854,(R Z7236 u118 118),Z375⟩,⟨Z1305,(R Z5055 u76 76),Z1305,Z1305⟩,⟨Z2048,(R (R Z5769 u42 42) u106 106),Z2048,Z2048⟩,⟨(R Z3016 u106 106),(R Z6713 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4300 u86 86),Z7434,(R u79 Z648 79)⟩,⟨Z1410,(R (R Z5236 u84 84) u96 96),Z1410,Z1410⟩,⟨Z2327,Z5980,Z2327,Z2327⟩,⟨Z3194,(R Z6837 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z786 79),(R Z4776 u84 84),Z7678,(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5341 u86 86) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),Z6184,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R Z6941 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z155,Z3647,(R Z7130 u104 104),Z155⟩,⟨(R u88 Z1156 88),(R Z4973 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u38 Z1927 38),(R Z5604 u96 96),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2849 127),(R Z6541 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3886,Z7266,(R u65 Z441 65)⟩,⟨Z1327,Z5103,Z1327,Z1327⟩,⟨Z2191,(R (R Z5821 u42 42) u106 106),Z2191,Z2191⟩,⟨(R u127 Z3063 127),Z6731,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z697,Z4482,Z7577,Z697⟩,⟨Z1456,(R Z5269 u84 84),Z1456,Z1456⟩,⟨Z2352,(R Z6031 u70 70),Z2352,Z2352⟩,⟨(R Z3225 u118 118),(R Z6864 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z887,(R Z4851 u96 96),Z7723,Z887⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5370 u86 86) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),Z6232,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,(R Z6978 u70 70),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R Z7011 u70 70),(R u65 Z22 65)⟩,⟨Z961,Z4890,Z7759,Z961⟩,⟨Z1798,(R Z5406 u86 86),Z1798,Z1798⟩,⟨(R u113 Z2636 113),Z6404,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3735,Z7183,(R u1 Z201 1)⟩,⟨Z1264,(R Z5013 u76 76),Z1264,Z1264⟩,⟨Z1984,(R Z5711 u96 96),Z1984,Z1984⟩,⟨(R u113 Z2940 113),(R Z6604 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4116 u76 76),Z7339,(R (R Z509 u76 76) u106 106)⟩,⟨Z1370,(R (R Z5174 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2249,(R (R Z5850 u42 42) u106 106),Z2249,Z2249⟩,⟨Z3110,Z6763,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4650 u42 42) u106 106),(R Z7621 u118 118),(R u15 Z735 15)⟩,⟨Z1504,(R Z5302 u84 84),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6094 u70 70) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6901 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,Z7041,(R u1 Z41 1)⟩,⟨Z1038,(R (R Z4927 u76 76) u84 84),(R (R Z7832 u104 104) u118 118),Z1038⟩,⟨Z1829,Z5517,Z1829,Z1829⟩,⟨(R u49 Z2707 49),Z6452,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3817,(R Z7220 u104 104),(R u15 Z320 15)⟩,⟨Z1293,(R (R (R Z5037 u42 42) u76 76) u106 106),Z1293,Z1293⟩,⟨Z2036,(R Z5743 u96 96),Z2036,Z2036⟩,⟨(R Z2991 u42 42),Z6655,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z581,(R Z4248 u84 84),(R (R Z7381 u104 104) u118 118),Z581⟩,⟨Z1397,(R (R Z5207 u84 84) u86 86),Z1397,Z1397⟩,⟨(R Z2289 u106 106),Z5907,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3153 127),Z6818,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4743 u76 76),Z7647,(R u79 Z755 79)⟩,⟨Z1523,(R Z5327 u86 86),Z1523,Z1523⟩,⟨(R Z2504 u104 104),(R Z6142 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3270 63),(R Z6921 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,Z7102,(R u65 Z115 65)⟩,⟨Z1085,(R (R Z4946 u76 76) u86 86),Z1085,Z1085⟩,⟨(R u38 Z1873 38),(R (R Z5568 u42 42) u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2808 63),(R Z6506 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z379 u24 24),Z3862,(R Z7246 u118 118),(R Z379 u24 24)⟩,⟨Z1315,(R Z5071 u84 84),Z1315,Z1315⟩,⟨(R Z2104 u42 42),(R (R Z5773 u42 42) u106 106),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3023 63),(R Z6718 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4378 u96 96),Z7444,(R u79 Z659 79)⟩,⟨Z1414,(R Z5243 u84 84),Z1414,Z1414⟩,⟨Z2338,Z5988,Z2338,Z2338⟩,⟨Z3199,(R Z6841 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4781 u84 84),Z7688,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5348 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),Z6192,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R Z6960 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z161,Z3677,(R Z7143 u118 118),Z161⟩,⟨(R u88 Z1162 88),(R (R Z4980 u76 76) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u38 Z1931 38),(R (R Z5634 u42 42) u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2859,Z6547,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4054 u76 76) u84 84),(R (R Z7276 u104 104) u118 118),(R u65 Z450 65)⟩,⟨Z1331,(R Z5127 u96 96),Z1331,Z1331⟩,⟨Z2218,Z5826,Z2218,Z2218⟩,⟨Z3084,(R Z6741 u104 104),Z3084,Z3084⟩⟩,⟨⟨Z709,Z4510,Z7583,Z709⟩,⟨Z1478,(R Z5274 u84 84),Z1478,Z1478⟩,⟨(R u38 Z2363 38),(R Z6052 u70 70),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3232 63),Z6874,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z4860,(R Z7732 u118 118),(R (R Z912 u84 84) u86 86)⟩,⟨Z1712,(R (R (R Z5375 u42 42) u86 86) u106 106),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6246,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3418,(R Z6984 u70 70),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R (R Z7017 u70 70) u104 104),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R (R Z4904 u76 76) u84 84),(R Z7777 u104 104),(R Z967 u84 84)⟩,⟨Z1812,(R Z5413 u86 86),Z1812,Z1812⟩,⟨(R u116 Z2684 116),Z6410,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3760,Z7190,(R u65 Z238 65)⟩,⟨Z1273,(R Z5017 u76 76),Z1273,Z1273⟩,⟨Z2016,(R Z5716 u96 96),Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z6631 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4162 u42 42) u106 106),(R Z7346 u104 104),(R u15 Z518 15)⟩,⟨Z1377,(R (R Z5193 u84 84) u86 86),Z1377,Z1377⟩,⟨Z2259,Z5857,Z2259,Z2259⟩,⟨(R u116 Z3114 116),Z6774,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4660 u42 42) u106 106),(R Z7632 u118 118),(R u79 Z743 79)⟩,⟨Z1509,(R Z5309 u84 84),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6100 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6906 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3561,Z7048,(R u1 Z45 1)⟩,⟨Z1063,(R (R Z4933 u76 76) u84 84),Z1063,Z1063⟩,⟨(R Z1843 u52 52),(R Z5532 u96 96),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2744 113),Z6464,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3829,Z7227,(R u79 Z335 79)⟩,⟨Z1297,(R (R (R Z5041 u42 42) u76 76) u106 106),Z1297,Z1297⟩,⟨Z2040,(R Z5750 u96 96),Z2040,Z2040⟩,⟨Z3002,(R Z6682 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z590,(R Z4263 u86 86),Z7411,Z590⟩,⟨Z1402,(R Z5225 u84 84),Z1402,Z1402⟩,⟨(R Z2293 u76 76),Z5935,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3164 127),Z6825,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4749 u76 76),Z7655,(R u15 Z761 15)⟩,⟨Z1536,(R Z5332 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2511 49),Z6151,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3274 63),(R Z6927 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R Z7111 u104 104),(R u65 Z126 65)⟩,⟨Z1095,(R (R Z4950 u76 76) u86 86),Z1095,Z1095⟩,⟨Z1913,Z5573,Z1913,Z1913⟩,⟨(R u63 Z2823 63),Z6516,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z406,Z3868,(R Z7250 u104 104),Z406⟩,⟨Z1319,(R (R Z5077 u86 86) u96 96),Z1319,Z1319⟩,⟨Z2121,Z5777,Z2121,Z2121⟩,⟨(R u127 Z3045 127),(R Z6722 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z678,Z4407,(R Z7469 u104 104),Z678⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5258 u84 84) u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2342,Z5996,Z2342,Z2342⟩,⟨Z3209,(R Z6846 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4787 u86 86),(R Z7695 u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1628 u24 24),(R (R (R Z5356 u42 42) u86 86) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2537 113),Z6204,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R Z6965 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z165,Z3688,(R (R Z7156 u104 104) u118 118),Z165⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4987 u76 76),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u38 Z1935 38),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R Z2884 u24 24) u52 52),Z6552,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z471,(R Z4066 u76 76),Z7286,Z471⟩,⟨Z1335,Z5137,Z1335,Z1335⟩,⟨Z2229,Z5835,Z2229,Z2229⟩,⟨Z3094,Z6749,Z3094,Z3094⟩⟩,⟨⟨(R Z718 u70 70),(R Z4538 u96 96),Z7588,(R Z718 u70 70)⟩,⟨Z1482,(R Z5287 u84 84),Z1482,Z1482⟩,⟨Z2378,(R Z6063 u70 70),Z2378,Z2378⟩,⟨(R u63 Z3237 63),Z6880,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z917,Z4867,Z7736,Z917⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5379 u86 86),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2594,Z6254,Z2594,Z2594⟩,⟨Z3437,(R (R Z6990 u70 70) u118 118),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R Z6997 u70 70),(R u1 Z9 1)⟩,⟨Z934,(R (R Z4883 u42 42) u106 106),Z7744,Z934⟩,⟨Z1770,(R Z5395 u86 86),Z1770,Z1770⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6278,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3716,(R Z7172 u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨Z1235,(R (R Z5004 u76 76) u96 96),Z1235,Z1235⟩,⟨(R u38 Z1940 38),(R (R Z5689 u42 42) u106 106),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2917 49),Z6566,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4080 u76 76) u96 96),(R Z7305 u118 118),(R Z484 u42 42)⟩,⟨Z1340,(R Z5147 u96 96),Z1340,Z1340⟩,⟨Z2237,(R (R Z5842 u42 42) u106 106),Z2237,Z2237⟩,⟨Z3100,Z6755,Z3100,Z3100⟩⟩,⟨⟨(R Z723 u70 70),Z4574,(R Z7603 u118 118),(R Z723 u70 70)⟩,⟨Z1496,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1496,Z1496⟩,⟨(R Z2397 u106 106),(R (R Z6075 u70 70) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3244 63),(R Z6890 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R Z7027 u70 70),(R u65 Z34 65)⟩,⟨Z984,(R Z4917 u76 76),(R Z7810 u118 118),Z984⟩,⟨Z1818,(R (R (R Z5457 u42 42) u96 96) u106 106),Z1818,Z1818⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6431,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩⟩,⟨⟨(R u38 Z263 38),Z3765,(R Z7195 u104 104),(R u38 Z263 38)⟩,⟨Z1286,(R Z5030 u76 76),Z1286,Z1286⟩,⟨(R Z2028 u104 104),(R (R (R Z5732 u42 42) u96 96) u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2961,(R Z6639 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z555 79),(R Z4202 u84 84),(R Z7360 u118 118),(R u79 Z555 79)⟩,⟨Z1389,(R (R Z5198 u84 84) u86 86),Z1389,Z1389⟩,⟨(R Z2264 u42 42),Z5870,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3124,(R Z6786 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z748 79),Z4714,Z7637,(R u79 Z748 79)⟩,⟨Z1514,(R Z5315 u86 86),Z1514,Z1514⟩,⟨Z2478,Z6120,Z2478,Z2478⟩,⟨(R u127 Z3263 127),(R Z6911 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R Z7061 u104 104),(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R (R Z4938 u76 76) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u116 Z1854 116),(R Z5541 u96 96),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2766,Z6476,Z2766,Z2766⟩⟩,⟨⟨(R u79 Z346 79),Z3847,Z7232,(R u79 Z346 79)⟩,⟨Z1302,(R Z5051 u76 76),Z1302,Z1302⟩,⟨(R u38 Z2045 38),Z5764,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3013,(R Z6696 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4288 u42 42) u86 86) u106 106),Z7429,(R u79 Z645 79)⟩,⟨Z1407,(R Z5231 u84 84),Z1407,Z1407⟩,⟨Z2318,Z5964,Z2318,Z2318⟩,⟨Z3182,(R Z6832 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z766 15),(R Z4771 u84 84),(R Z7669 u104 104),(R u15 Z766 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5337 u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2525 113),Z6170,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R Z6936 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z139,Z3639,(R Z7126 u118 118),Z139⟩,⟨Z1129,(R Z4969 u76 76),Z1129,Z1129⟩,⟨Z1923,(R (R Z5591 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u127 Z2841 127),Z6536,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,Z7260,(R u65 Z434 65)⟩,⟨Z1324,(R Z5084 u86 86),Z1324,Z1324⟩,⟨(R Z2134 u106 106),(R (R Z5818 u42 42) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),(R Z6727 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z694,Z4454,(R Z7571 u104 104),Z694⟩,⟨Z1447,(R (R Z5265 u84 84) u96 96),Z1447,Z1447⟩,⟨Z2348,Z6012,Z2348,Z2348⟩,⟨Z3219,(R Z6856 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z875,(R Z4795 u86 86),(R Z7714 u104 104),Z875⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z5366 u42 42) u86 86) u96 96) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6216,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R Z6974 u70 70),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R Z7004 u70 70),(R u65 Z19 65)⟩,⟨Z941,(R (R Z4887 u42 42) u106 106),(R Z7750 u104 104),Z941⟩,⟨Z1789,(R (R (R Z5401 u42 42) u86 86) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2633 113),Z6310,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3725,Z7177,(R (R Z193 u76 76) u84 84)⟩,⟨Z1259,(R (R Z5009 u76 76) u96 96),Z1259,Z1259⟩,⟨(R u38 Z1944 38),Z5704,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2929 49),Z6584,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4100 u76 76),Z7333,(R Z506 u76 76)⟩,⟨Z1364,Z5170,Z1364,Z1364⟩,⟨Z2242,(R (R Z5847 u42 42) u106 106),Z2242,Z2242⟩,⟨Z3107,Z6759,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z730 15),Z4634,(R Z7614 u104 104),(R u15 Z730 15)⟩,⟨Z1501,(R (R (R Z5296 u42 42) u84 84) u106 106),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6084 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6896 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,(R (R Z7036 u70 70) u118 118),(R u1 Z38 1)⟩,⟨Z1023,(R (R Z4923 u76 76) u84 84),(R (R Z7825 u104 104) u118 118),Z1023⟩,⟨Z1823,(R (R Z5491 u42 42) u106 106),Z1823,Z1823⟩,⟨(R u116 (R Z2699 u84 84) 116),(R Z6443 u118 118),(R u116 (R Z2699 u84 84) 116),(R u116 (R Z2699 u84 84) 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3774,Z7201,(R u15 Z309 15)⟩,⟨Z1290,(R Z5034 u76 76),Z1290,Z1290⟩,⟨(R u38 Z2033 38),(R (R (R Z5736 u42 42) u96 96) u106 106),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2988 u42 42),(R Z6650 u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z576,(R (R (R Z4226 u42 42) u84 84) u106 106),(R Z7375 u118 118),Z576⟩,⟨Z1394,(R (R Z5204 u84 84) u86 86),Z1394,Z1394⟩,⟨Z2274,Z5891,Z2274,Z2274⟩,⟨(R u63 Z3140 63),(R Z6811 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4735 u76 76) u86 86),Z7643,(R u79 Z752 79)⟩,⟨Z1518,(R Z5321 u86 86),Z1518,Z1518⟩,⟨(R Z2501 u104 104),Z6132,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3267 63),(R Z6917 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,Z7095,(R u1 Z91 1)⟩,⟨Z1082,(R (R Z4942 u76 76) u86 86),Z1082,Z1082⟩,⟨(R u116 Z1864 116),(R (R Z5559 u42 42) u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u38 Z2773 38),Z6494,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R Z376 u24 24),Z3858,Z7237,(R Z376 u24 24)⟩,⟨Z1306,(R (R Z5062 u84 84) u96 96),Z1306,Z1306⟩,⟨Z2049,(R (R Z5770 u42 42) u106 106),Z2049,Z2049⟩,⟨(R Z3017 u106 106),(R Z6714 u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4302 u86 86),(R Z7437 u104 104),(R u79 Z656 79)⟩,⟨Z1411,(R Z5237 u84 84),Z1411,Z1411⟩,⟨Z2328,Z5982,Z2328,Z2328⟩,⟨Z3195,Z6838,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4777 u42 42) u84 84) u106 106),(R Z7680 u118 118),(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5342 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),Z6186,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R (R Z6944 u70 70) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z158,Z3649,Z7132,Z158⟩,⟨(R u88 Z1158 88),(R Z4975 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u38 Z1928 38),(R Z5606 u96 96),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2850 127),(R Z6543 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4022 u42 42) u106 106),(R Z7270 u118 118),(R u65 Z446 65)⟩,⟨Z1328,(R Z5104 u96 96),Z1328,Z1328⟩,⟨Z2212,(R (R Z5822 u42 42) u106 106),Z2212,Z2212⟩,⟨Z3068,Z6732,Z3068,Z3068⟩⟩,⟨⟨Z703,Z4490,Z7579,Z703⟩,⟨Z1464,(R (R (R Z5270 u42 42) u84 84) u106 106),Z1464,Z1464⟩,⟨(R u38 Z2356 38),(R Z6034 u70 70),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3227 u118 118),(R (R Z6867 u104 104) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z888,(R (R (R Z4852 u42 42) u96 96) u106 106),(R Z7725 u118 118),Z888⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5371 u86 86) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),Z6234,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,(R (R Z6980 u70 70) u118 118),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R Z7012 u70 70),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z4892,(R Z7761 u118 118),(R Z964 u84 84)⟩,⟨Z1799,(R Z5407 u86 86),Z1799,Z1799⟩,⟨(R u116 Z2678 116),Z6405,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R Z7186 u118 118),(R u65 Z232 65)⟩,⟨Z1265,(R (R (R Z5014 u42 42) u76 76) u106 106),Z1265,Z1265⟩,⟨Z2001,(R Z5713 u96 96),Z2001,Z2001⟩,⟨(R u113 Z2943 113),Z6612,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4126 u86 86),(R Z7341 u118 118),(R Z510 u106 106)⟩,⟨Z1371,(R (R Z5175 u42 42) u106 106),Z1371,Z1371⟩,⟨Z2250,(R (R Z5851 u42 42) u106 106),Z2250,Z2250⟩,⟨(R u116 Z3111 116),Z6764,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4651 u42 42) u106 106),(R Z7625 u118 118),(R u15 Z737 15)⟩,⟨Z1505,(R Z5303 u84 84),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6095 u70 70) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6902 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3557,Z7042,(R u1 Z42 1)⟩,⟨Z1045,(R (R Z4929 u76 76) u84 84),(R Z7844 u118 118),Z1045⟩,⟨Z1831,(R Z5521 u96 96),Z1831,Z1831⟩,⟨(R u113 Z2738 113),Z6454,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,Z7222,(R u79 Z328 79)⟩,⟨Z1294,(R (R (R Z5038 u42 42) u76 76) u106 106),Z1294,Z1294⟩,⟨Z2037,(R Z5747 u96 96),Z2037,Z2037⟩,⟨Z2992,Z6656,Z2992,Z2992⟩⟩,⟨⟨Z585,(R Z4255 u86 86),(R Z7382 u104 104),Z585⟩,⟨Z1399,(R (R (R Z5215 u42 42) u84 84) u106 106),Z1399,Z1399⟩,⟨(R (R Z2290 u76 76) u106 106),Z5911,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3154 127),Z6819,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4744 u42 42) u76 76) u106 106),Z7648,(R u79 Z757 79)⟩,⟨Z1525,(R Z5328 u86 86),Z1525,Z1525⟩,⟨(R Z2505 u104 104),(R Z6143 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3271 63),(R Z6922 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R Z7105 u118 118),(R u65 Z116 65)⟩,⟨Z1086,(R (R Z4947 u76 76) u86 86),Z1086,Z1086⟩,⟨Z1886,(R (R Z5569 u42 42) u106 106),Z1886,Z1886⟩,⟨(R u63 Z2811 63),(R Z6507 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3863,Z7247,(R u88 Z385 88)⟩,⟨Z1316,(R Z5072 u84 84),Z1316,Z1316⟩,⟨(R Z2105 u42 42),Z5774,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6719 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4390,(R Z7446 u104 104),(R u79 Z660 79)⟩,⟨Z1420,(R Z5244 u84 84),Z1420,Z1420⟩,⟨Z2339,Z5991,Z2339,Z2339⟩,⟨Z3200,Z6842,Z3200,Z3200⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4782 u84 84),Z7689,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5350 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z6194,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,(R Z6961 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z162,Z3680,(R Z7150 u118 118),Z162⟩,⟨Z1171,(R Z4981 u76 76),Z1171,Z1171⟩,⟨(R u38 Z1932 38),(R (R Z5635 u42 42) u106 106),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6548,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4056 u76 76) u84 84),(R Z7277 u104 104),(R u65 Z452 65)⟩,⟨Z1332,Z5128,Z1332,Z1332⟩,⟨Z2219,Z5830,Z2219,Z2219⟩,⟨Z3087,Z6743,Z3087,Z3087⟩⟩,⟨⟨Z710,(R Z4522 u96 96),Z7584,Z710⟩,⟨Z1479,(R Z5275 u84 84),Z1479,Z1479⟩,⟨Z2364,(R Z6056 u70 70),Z2364,Z2364⟩,⟨(R u63 Z3233 63),(R Z6876 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z4861 u42 42) u106 106),Z7733,(R (R Z913 u84 84) u86 86)⟩,⟨(R u38 Z1724 38),(R Z5376 u86 86),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2575 113),Z6248,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,(R (R Z6985 u70 70) u104 104),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3510,(R (R Z7018 u70 70) u104 104),(R u65 Z28 65)⟩,⟨Z969,(R (R Z4905 u76 76) u86 86),(R (R Z7780 u104 104) u118 118),Z969⟩,⟨Z1813,(R Z5414 u86 86),Z1813,Z1813⟩,⟨(R u116 Z2685 116),Z6412,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,Z7191,(R u65 Z239 65)⟩,⟨Z1274,(R Z5018 u76 76),Z1274,Z1274⟩,⟨Z2019,(R (R (R Z5725 u42 42) u96 96) u106 106),Z2019,Z2019⟩,⟨(R u113 Z2953 113),(R Z6632 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4186,Z7348,(R u15 Z519 15)⟩,⟨Z1381,(R (R Z5194 u84 84) u86 86),Z1381,Z1381⟩,⟨Z2260,Z5858,Z2260,Z2260⟩,⟨(R u116 Z3115 116),(R Z6777 u118 118),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4662 u42 42) u106 106),Z7633,(R u79 Z744 79)⟩,⟨Z1510,(R Z5310 u84 84),Z1510,Z1510⟩,⟨Z2454,Z6104,Z2454,Z2454⟩,⟨(R u127 Z3258 127),(R Z6907 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R Z7051 u118 118),(R u65 Z63 65)⟩,⟨Z1064,(R (R Z4934 u76 76) u84 84),Z1064,Z1064⟩,⟨Z1846,(R (R (R Z5535 u42 42) u96 96) u106 106),Z1846,Z1846⟩,⟨(R u113 Z2745 113),(R Z6466 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3830,Z7228,(R u79 Z340 79)⟩,⟨Z1298,(R Z5043 u76 76),Z1298,Z1298⟩,⟨(R u38 Z2041 38),(R Z5751 u96 96),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3004,(R Z6683 u118 118),Z3004,Z3004⟩⟩,⟨⟨Z591,(R Z4266 u86 86),(R Z7416 u104 104),Z591⟩,⟨Z1403,(R Z5227 u84 84),Z1403,Z1403⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5947 u118 118),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3165 127),(R Z6827 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4751 u84 84),(R Z7658 u118 118),(R u15 Z762 15)⟩,⟨Z1545,(R (R (R Z5333 u42 42) u86 86) u106 106),Z1545,Z1545⟩,⟨(R u49 Z2514 49),Z6152,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,Z7114,(R u65 Z127 65)⟩,⟨Z1096,(R (R Z4951 u76 76) u86 86),Z1096,Z1096⟩,⟨(R Z1918 u102 102),Z5574,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2826 63),(R Z6526 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3874,Z7252,(R u1 Z411 1)⟩,⟨Z1320,(R Z5078 u86 86),Z1320,Z1320⟩,⟨Z2122,Z5783,Z2122,Z2122⟩,⟨(R u127 Z3049 127),(R Z6723 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z688,Z4422,(R (R Z7472 u104 104) u118 118),Z688⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5260 u84 84) u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2343,(R Z6003 u104 104),Z2343,Z2343⟩,⟨Z3210,Z6847,Z3210,Z3210⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4788 u86 86) u96 96),(R Z7698 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1629,(R Z5359 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2538 113),(R Z6206 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3355,(R (R Z6969 u70 70) u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z166,Z3697,(R Z7157 u104 104),Z166⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4989 u76 76),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u38 Z1936 38),(R Z5659 u96 96),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z2885 u24 24) u52 52),Z6555,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z480,(R Z4067 u76 76),(R Z7292 u118 118),Z480⟩,⟨Z1336,(R Z5138 u96 96),Z1336,Z1336⟩,⟨Z2230,(R (R Z5838 u42 42) u106 106),Z2230,Z2230⟩,⟨(R Z3095 u52 52),Z6751,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4546 u96 96),(R Z7590 u104 104),(R Z719 u70 70)⟩,⟨Z1490,(R Z5288 u84 84),Z1490,Z1490⟩,⟨Z2384,(R Z6064 u70 70),Z2384,Z2384⟩,⟨(R u63 Z3238 63),(R Z6883 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z922,(R (R Z4876 u42 42) u106 106),Z7737,Z922⟩,⟨(R Z1761 u102 102),(R Z5380 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2606 49),Z6262,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3452,(R Z6991 u70 70),Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33866 ok33866)
