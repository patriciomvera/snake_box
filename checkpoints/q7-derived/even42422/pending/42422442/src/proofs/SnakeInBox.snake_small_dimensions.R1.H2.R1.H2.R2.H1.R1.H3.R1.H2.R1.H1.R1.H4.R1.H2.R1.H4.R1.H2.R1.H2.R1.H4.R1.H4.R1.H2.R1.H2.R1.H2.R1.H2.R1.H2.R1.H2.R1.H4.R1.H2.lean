import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s44202 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224719085) (lf 135253084520516) (lf 57349)) (node (lf 48929945346069) (lf 1134996726765027356) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076626847213796245654) (lf 7896107267041817853976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443285653) (lf 140747891392526) (lf 16443285653) (lf 16443285653))) (node (node (lf 11208417415) (lf 3227941) (lf 8560118003799113007142) (lf 11208417415)) (node (lf 88253503491431971867082756) (lf 810743593928343587) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091037) (lf 6715389548831227346974) (lf 16980091037) (lf 16980091037)) (node (lf 8389402717) (lf 972878684984377400) (lf 8389402717) (lf 8389402717))) (node (node (lf 95118293049477) (lf 3375457) (lf 95118293049477) (lf 95118293049477)) (node (lf 128105521160359) (lf 6198790635077291409424) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 9298167911833444024360) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 8560036922513145774088) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161207443) (lf 918841536031588368) (lf 14161207443) (lf 14161207443)) (node (lf 3020234769) (lf 9297978747454954586128) (lf 3020234769) (lf 3020234769)) (node (lf 130305886822541) (lf 9298059833138968330294) (lf 130305886822541) (lf 130305886822541)) (node (lf 201218077835366) (lf 107762072190996) (lf 201218077835366) (lf 201218077835366)))) (node (node (node (lf 1335431) (lf 17249050849) (lf 17181573200) (lf 1335431)) (node (lf 101715094446217) (lf 900806791725080606) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825541145) (lf 7895918118056491204636) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748167) (lf 891797948437413910) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 110510650499207) (lf 3391797) (lf 8560181070686570725444) (lf 110510650499207)) (node (lf 8412526037914533249156) (lf 1135002771931029550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 7896017198347805163550) (lf 1597507) (lf 1597507)) (node (lf 6510338079) (lf 1062958374113345606) (lf 6510338079) (lf 6510338079))) (node (node (lf 9961448974183116652550) (lf 3244397) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 15772000427) (lf 7526974222785304559632) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 8264961094718503436332) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 8560226073697495678984) (lf 1892455) (lf 1892455))) (node (node (lf 99516339658901) (lf 878296495538143256) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864371) (lf 6715317487938654404632) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712209) (lf 698134917183275016) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 17181098006) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 16509747310) (lf 2483200005)) (node (lf 1286173) (lf 810740296400142376) (lf 1286173) (lf 1286173)) (node (lf 516123) (lf 7379481341585722294300) (lf 516123) (lf 516123)) (node (lf 53332287348761) (lf 14496784472) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 7379454313395251101828) (lf 3522881) (lf 972891876104011856) (lf 7379454313395251101828)) (node (lf 127005875364007) (lf 1008906383028650038) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 9298122870339612098590) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709823844560) (lf 140753058881640) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 10671480967) (lf 3187075) (lf 10671480967) (lf 10671480967)) (node (lf 130304812884133) (lf 6641584550441164013584) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 9297969756748374245422) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 135249326424076) (lf 1908841) (lf 1908841))) (node (node (lf 30238650327059) (lf 1008913529116033048) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702591025317) (lf 6641584554839210524696) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206673) (lf 1107970729612066824) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 129753378816036) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543577607) (lf 3277079) (lf 8707691955289546227748) (lf 1543577607)) (node (lf 105014031999119) (lf 810742495423397932) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 7896125283639350624284) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 90170356252708) (lf 778333) (lf 778333))) (node (node (lf 42333143932933) (lf 3457357) (lf 42333143932933) (lf 42333143932933)) (node (lf 57728185999399) (lf 1008918473160097859) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503909063) (lf 6715425583125804515368) (lf 15503909063) (lf 15503909063)) (node (lf 1925351) (lf 114358336749576) (lf 1925351) (lf 1925351))) (node (node (lf 79724190736521) (lf 878287698908119056) (lf 79724190736521) (lf 79724190736521)) (node (lf 25841409253391) (lf 6715398548333900709904) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 7527091336166825705524) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 135249460641806) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 100615985488019) (lf 810733699330375708) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 7379481339386699038744) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 1098963530625744908) (lf 16309215443) (lf 16309215443)) (node (lf 7986683961) (lf 108863999754296) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 155655) (lf 1153060609204125884) (lf 127556637229126) (lf 155655)) (node (lf 31337759285257) (lf 774708756708950046) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655861) (lf 8265060162915189489688) (lf 3825655861) (lf 3825655861)) (node (lf 1098997070428668052) (lf 747682760227078164) (lf 1098997070428668052) (lf 1098997070428668052))) (node (node (lf 1122313) (lf 3162407) (lf 8560262118987189125158) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 900815587817930787) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516143) (lf 8264916051025648255006) (lf 516143) (lf 516143)) (node (lf 8389369885) (lf 891820488761327684) (lf 8389369885) (lf 8389369885))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 128104447385737) (lf 6715299469142098378768) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 7527055302971760164908) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 7969822176946659196936) (lf 6778560549) (lf 6778560549))) (node (node (lf 29139004465171) (lf 1008913528579162128) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 9298059812248247402512) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 8265105215404137693238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248919785) (lf 135249863294996) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 1597579) (lf 3219847) (lf 134154915053656) (lf 1597579)) (node (lf 828746454143238280) (lf 918841536971112478) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 6420223628153316507676) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415255) (lf 11007123492) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 84122371432581) (lf 3424567) (lf 1153035866970128452) (lf 84122371432581)) (node (lf 88858040197222780681601030) (lf 918833290969448500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 680003) (lf 7527091324072197799966) (lf 680003) (lf 680003)) (node (lf 53332555800657) (lf 972891879123910736) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 96216999387275) (lf 3211631) (lf 96216999387275) (lf 96216999387275)) (node (lf 1417261) (lf 6198817656675055681552) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 9298059827641410191404) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274535) (lf 81373255860236) (lf 7047274535) (lf 7047274535))) (node (node (lf 12147957909) (lf 878300893584719896) (lf 12147957909) (lf 12147957909)) (node (lf 64325255864341) (lf 8264843990133075312664) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 747682759421771784) (lf 53331750363153) (lf 53331750363153)) (node (lf 1108019665060905138) (lf 7305649325995941199894) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 6789149506826970382372) (lf 10000343173)) (node (lf 103914386137229) (lf 918841537642201128) (lf 103914386137229) (lf 103914386137229)) (node (lf 94905178124558540946620442) (lf 9297942725255005323292) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287234073) (lf 1269870) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 1138699) (lf 3227973) (lf 9003056057440805912656) (lf 1138699)) (node (lf 8486285992611741450374) (lf 1135007169977540662) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758931077) (lf 7379472340983537303592) (lf 13758931077) (lf 13758931077)) (node (lf 843877) (lf 17181139054) (lf 843877) (lf 843877))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 1062952877763674276) (lf 7895963147455695224848) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262142083443769480) (lf 9297978763947629002798) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257833) (lf 8707691942095406694412) (lf 15638257833) (lf 15638257833))) (node (node (lf 47832446984199) (lf 734173611149213724) (lf 47832446984199) (lf 47832446984199)) (node (lf 6936804533563976614036) (lf 8264898033328603856920) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206733) (lf 698140415009931276) (lf 15101206733) (lf 15101206733)) (node (lf 16577880247) (lf 17181212708) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617368583) (lf 3375389) (lf 8707745998485074772004) (lf 2617368583)) (node (lf 104464276209806) (lf 878301994438541356) (lf 104464276209806) (lf 104464276209806)) (node (lf 1024061) (lf 9298122869240100470812) (lf 1024061) (lf 1024061)) (node (lf 778315) (lf 828753601303609382) (lf 778315) (lf 778315))) (node (node (lf 86321394720907) (lf 3244369) (lf 86321394720907) (lf 86321394720907)) (node (lf 7046766629) (lf 1135019269370642508) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 7379517376979811090472) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 134149546344456) (lf 1990891) (lf 1990891))) (node (node (lf 79724123619464) (lf 774708755769425936) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015105872015) (lf 8264925050528321617936) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 7527172400960118521908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 7231862345302922264590) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118208171532423) (lf 878301993364799516) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957927) (lf 9297942723055982067736) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564352149) (lf 698140415144149006) (lf 14564352149) (lf 14564352149)) (node (lf 7047159865) (lf 129754720993336) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2097398) (lf 135253218738246) (lf 77978150488493595035746308)) (node (lf 10330573028832560988180) (lf 783713201077731358) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655833) (lf 9298167903037351002136) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254343) (lf 936833944576983060) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 79790579942186610048679940) (lf 3309863) (lf 8560172056890246201400) (lf 79790579942186610048679940)) (node (lf 99517145063557) (lf 918829986596020270) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228243487) (lf 7379481342685233922078) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 1062957274601717828) (lf 15101304989) (lf 15101304989))) (node (node (lf 7527046286980775231620) (lf 3178857) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1044928033423917192) (lf 8264825971336519286800) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745161) (lf 6715425585324827770924) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241445) (lf 7969876220142187741192) (lf 15638241445) (lf 15638241445))) (node (node (lf 10182836929063844724740) (lf 734172511369134104) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 8265105194513416765456) (lf 12148170899) (lf 12148170899)) (node (lf 14027415695) (lf 9298077857433082495048) (lf 14027415695) (lf 14027415695)) (node (lf 140753327947984) (lf 91269531746326) (lf 140753327947984) (lf 140753327947984)))) (node (node (node (lf 1089541) (lf 3318163) (lf 15570157672) (lf 1089541)) (node (lf 972878684850667656) (lf 1008913529518686238) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717040857256) (lf 6641602571436743295004) (lf 101717040857256) (lf 101717040857256)) (node (lf 1108004270019068102) (lf 12349038648) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 110511187370117) (lf 3440955) (lf 1153040265016705092) (lf 110511187370117)) (node (lf 88859811120685952352403462) (lf 1008905283517022260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 7527172388865490616350) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348688) (lf 1098992668690514000) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9731956871) (lf 3342703) (lf 9731956871) (lf 9731956871)) (node (lf 3020201997) (lf 6715326490739862650896) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035269) (lf 8265105209906579554348) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 101164465455116) (lf 6912794663) (lf 6912794663))) (node (node (lf 12147925125) (lf 900803493190197272) (lf 12147925125) (lf 12147925125)) (node (lf 93091568025198314593337364) (lf 6641539518842936737816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432137) (lf 891787501265010696) (lf 14027432137) (lf 14027432137)) (node (lf 16980549875) (lf 7231952421693516349462) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 11074117765) (lf 3244303) (lf 8560036937906308562980) (lf 11074117765)) (node (lf 990895282651873420) (lf 1134999476013858856) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548443) (lf 8264952078723155656732) (lf 1548443) (lf 1548443)) (node (lf 14564384969) (lf 2097275) (lf 14564384969) (lf 14564384969))) (node (node (lf 11476787339) (lf 3162439) (lf 140751984771160) (lf 11476787339)) (node (lf 2751782949) (lf 963880284506996808) (lf 2751782949) (lf 2751782949)) (node (lf 12027664485213765386246) (lf 9297933724652820332584) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 876647) (lf 8559928836122088685576) (lf 876647) (lf 876647))) (node (node (lf 1140973577) (lf 3539325) (lf 1140973577) (lf 1140973577)) (node (lf 1062952877763625100) (lf 6641602564839673528336) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772262603) (lf 9298059828740921819182) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 91268994875406) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615582834835) (lf 878294296783290396) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 6715389545532692463640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085524113) (lf 828747552983023628) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577650871) (lf 114360350015526) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4765048839) (lf 3490077) (lf 7969885242734605287460) (lf 4765048839)) (node (lf 352291) (lf 918841537910636588) (lf 352291) (lf 352291)) (node (lf 4094009373) (lf 6641584558137745408030) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 972868789379727398) (lf 1810635) (lf 1810635))) (node (node (lf 112710479093899) (lf 3424599) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825541129) (lf 1135024764781297750) (lf 3825541129) (lf 3825541129)) (node (lf 40136939708425) (lf 7527172394363048755240) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 6789140484234552836104) (lf 1990819) (lf 1990819))) (node (node (lf 114358941237384) (lf 810737552788455440) (lf 114358941237384) (lf 114358941237384)) (node (lf 104465350082702) (lf 7527082309176361648144) (lf 104465350082702) (lf 104465350082702)) (node (lf 112713566560397) (lf 7896125296833490157620) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 9002749776382260445198) (lf 15906676909) (lf 15906676909))) (node (node (lf 7895918115861830975622) (lf 918820090991370268) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669463) (lf 7896017195049270280216) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443482329) (lf 828747553117241358) (lf 16443482329) (lf 16443482329)) (node (lf 1693417238545760312) (lf 17181376568) (lf 1693417238545760312) (lf 1693417238545760312))))) (node (node (node (node (lf 1335429) (lf 2015422) (lf 129756331606096) (lf 1335429)) (node (lf 101715094462613) (lf 819744752982736926) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639465) (lf 6641539521041959993372) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151174) (lf 140747891441684) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 79791760605869320014209030) (lf 3211569) (lf 9076734934150581715000) (lf 79791760605869320014209030)) (node (lf 125906229436549) (lf 1008901984982138926) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 9297942726354516951070) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 140750642962500) (lf 16980353229) (lf 16980353229))) (node (node (lf 25840603750411) (lf 3309929) (lf 25840603750411) (lf 25840603750411)) (node (lf 1400875) (lf 6346382602065745772560) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 8264952087519248678956) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 7969885227341442498568) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516339626131) (lf 756694357796782104) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308920467) (lf 6198808653873847435288) (lf 16308920467) (lf 16308920467)) (node (lf 114362766901390) (lf 8265105227498765598796) (lf 114362766901390) (lf 114362766901390)) (node (lf 17181769936) (lf 118757322850326) (lf 17181769936) (lf 17181769936)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 15838593132) (lf 4630585349)) (node (lf 1286299) (lf 774711505823563816) (lf 1286299) (lf 1286299)) (node (lf 499763) (lf 8264916049926136627228) (lf 499763) (lf 499763)) (node (lf 1108003719927611542) (lf 13288824902) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 110512261177481) (lf 3375425) (lf 8560262136579375169606) (lf 110512261177481)) (node (lf 100616656707719) (lf 1135006070465912884) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 7896125284738862252062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474265) (lf 118757658574936) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 96217938911371) (lf 3277175) (lf 96217938911371) (lf 96217938911371)) (node (lf 90673421238057828838834188) (lf 8264852992934283558928) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595131529) (lf 7379508373079091216430) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 118756651761676) (lf 16577781959) (lf 16577781959))) (node (node (lf 47830433718291) (lf 918817891968114712) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916265447589) (lf 7895918115857467949080) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206729) (lf 1062934733338279944) (lf 15101206729) (lf 15101206729)) (node (lf 139104664461493) (lf 108862657576996) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13221798021) (lf 3277077) (lf 7231952429390097743908) (lf 13221798021)) (node (lf 10551960965571011592206) (lf 783720897659125804) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1466539) (lf 8264961085922410414108) (lf 1466539) (lf 1466539)) (node (lf 15101272265) (lf 891802896575283236) (lf 15101272265) (lf 15101272265))) (node (node (lf 42333143932939) (lf 3342663) (lf 42333143932939) (lf 42333143932939)) (node (lf 3825541159) (lf 1135017065582231619) (lf 3825541159) (lf 3825541159)) (node (lf 14430052551) (lf 7527055300772736909352) (lf 14430052551) (lf 14430052551)) (node (lf 1892581) (lf 91268592222216) (lf 1892581) (lf 1892581))) (node (node (lf 44531361882121) (lf 734170311808974864) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449468971) (lf 7895981161854204739600) (lf 7449468971) (lf 7449468971)) (node (lf 15772246155) (lf 8265105211006091182126) (lf 15772246155) (lf 15772246155)) (node (lf 129758144315562) (lf 114358739402766) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 118208171548823) (lf 783715955829489692) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772698647) (lf 8264916047727113371672) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839151123) (lf 972862741059141644) (lf 5839151123) (lf 5839151123)) (node (lf 7986913369) (lf 11140972582) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 972867686848200740) (lf 13355786375)) (node (lf 1400995) (lf 1008913530458210348) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 8264898036627138740254) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 1098969578946330662) (lf 1663131) (lf 1663131))) (node (node (lf 112709673787525) (lf 3391835) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716168335525) (lf 1135030259721961539) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745223) (lf 8265060171711282511912) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 7231871349203642138632) (lf 7315726437) (lf 7315726437))) (node (node (lf 10134659219) (lf 878301992559493136) (lf 10134659219) (lf 10134659219)) (node (lf 385065) (lf 7379517363785671557136) (lf 385065) (lf 385065)) (node (lf 114912724033677) (lf 9298122882434240004148) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 936826795201265678) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7896026205551422750854) (lf 963877533110681628) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 7527091320773662916632) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443449493) (lf 972862741193359374) (lf 16443449493) (lf 16443449493)) (node (lf 14020088513050675347516) (lf 127556503011396) (lf 14020088513050675347516) (lf 14020088513050675347516)))))) (node (node (node (node (node (lf 90117) (lf 141304224719037) (lf 17181474884) (lf 90117)) (node (lf 31337759301641) (lf 1134992876326379548) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 8265042148516679974936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269854691524) (lf 698140415546802196) (lf 1098999269854691524) (lf 1098999269854691524))) (node (node (lf 13355901063) (lf 3260709) (lf 7969876236634862157862) (lf 13355901063)) (node (lf 88255274414894044227608610) (lf 810743601377476654) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1135011022027194524) (lf 7379472335485979164702) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6510321693) (lf 101165472530488) (lf 6510321693) (lf 6510321693))) (node (node (lf 112710479093893) (lf 3408225) (lf 112710479093893) (lf 112710479093893)) (node (lf 128104447402121) (lf 6346364587667236257808) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 6641611587432091074604) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 7231952413996934955016) (lf 7315693605) (lf 7315693605))) (node (node (lf 7748434236364146507923) (lf 963849490866397200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 368657) (lf 7527172381168909221904) (lf 368657) (lf 368657)) (node (lf 130306960629901) (lf 7896125297933001785398) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648378493627318318) (lf 114359142055956) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 1597575) (lf 3162371) (lf 127557845188696) (lf 1597575)) (node (lf 119307280490633) (lf 900827138461597726) (lf 119307280490633) (lf 119307280490633)) (node (lf 466985) (lf 8264852999531353325596) (lf 466985) (lf 466985)) (node (lf 135804250415315) (lf 936833944711200790) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 92919001325703) (lf 3424565) (lf 1153030369411907652) (lf 92919001325703)) (node (lf 8412526040113556504708) (lf 819754099167117364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 8264952079822667284510) (lf 565315) (lf 565315)) (node (lf 6376054815) (lf 108862053924934) (lf 6376054815) (lf 6376054815))) (node (node (lf 9961448981879765196810) (lf 3309933) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 11745452171) (lf 7895909104260166680592) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013063) (lf 9297978762848117375020) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449944167) (lf 8560262102494514708488) (lf 7449944167) (lf 7449944167))) (node (node (lf 10537345173) (lf 783715955561054232) (lf 10537345173) (lf 10537345173)) (node (lf 64324987412517) (lf 7379400274593406222360) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 698136016694919176) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 6125057705276382412822) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630683653) (lf 3326217) (lf 2097262) (lf 4630683653)) (node (lf 10478020865789331144716) (lf 819747495654899752) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1007679) (lf 7527055294175667142684) (lf 1007679) (lf 1007679)) (node (lf 5973401673) (lf 14496522328) (lf 5973401673) (lf 5973401673))) (node (node (lf 7379454317793297612932) (lf 3547567) (lf 9002983999846767853648) (lf 7379454317793297612932)) (node (lf 127005338427527) (lf 1008906378532118582) (lf 127005338427527) (lf 127005338427527)) (node (lf 15369576645) (lf 9298167906335885885470) (lf 15369576645) (lf 15369576645)) (node (lf 140752589652184) (lf 129752774852716) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 11745222791) (lf 3219847) (lf 11745222791) (lf 11745222791)) (node (lf 130303739076749) (lf 6715371526736136437776) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769540) (lf 7379517380278345973806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047028777) (lf 17181016076) (lf 7047028777) (lf 7047028777))) (node (node (lf 47830836371475) (lf 1134996726496591896) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025301) (lf 7379454317788934766616) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712273) (lf 140747891343368) (lf 1712273) (lf 1712273)) (node (lf 7986667575) (lf 11006754852) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 9076626836764408348708) (lf 2617319431)) (node (lf 855771350710796430) (lf 878300894926897196) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499765) (lf 8265060165114212745244) (lf 499765) (lf 499765)) (node (lf 761939) (lf 1098968479434702884) (lf 761939) (lf 761939))) (node (node (lf 42334217805837) (lf 3490125) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112241161) (lf 1008918479804039244) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430036103) (lf 7379508369780556333096) (lf 14430036103) (lf 14430036103)) (node (lf 1990887) (lf 118756383326216) (lf 1990887) (lf 1990887))) (node (node (lf 114908697059469) (lf 734173610343907344) (lf 114908697059469) (lf 114908697059469)) (node (lf 61026049810471) (lf 7379481334988652527632) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 7896026217641687826484) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484331) (lf 17181032462) (lf 16980484331) (lf 16980484331))) (node (node (lf 118208171532435) (lf 878300893853155356) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 7527055291976643887128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 1107970729880502284) (lf 14430134419) (lf 14430134419)) (node (lf 7852597337) (lf 114361557975096) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 548871) (lf 1153060608667254972) (lf 129755660517446) (lf 548871)) (node (lf 48929945329673) (lf 774706001822973982) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813337) (lf 9298077831044803428376) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269451923604) (lf 828747553519894548) (lf 1098999269451923604) (lf 1098999269451923604))) (node (node (lf 22541666230281) (lf 3211559) (lf 972868786359828518) (lf 22541666230281)) (node (lf 99517413531813) (lf 900827139535339566) (lf 99517413531813) (lf 99517413531813)) (node (lf 516127) (lf 9297933719155262193694) (lf 516127) (lf 516127)) (node (lf 1843421) (lf 936856485035114564) (lf 1843421) (lf 1843421))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 128105521160329) (lf 7379382255796850196496) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333810761) (lf 7895990184446622285868) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906709733) (lf 8560117987306438590472) (lf 15906709733) (lf 15906709733))) (node (node (lf 15944596496389) (lf 1134996725959720976) (lf 15944596496389) (lf 15944596496389)) (node (lf 3691421747) (lf 7896125277042280857616) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 9298122883533751631926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906709713) (lf 17181081620) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 1335443) (lf 3227907) (lf 135254426697816) (lf 1335443)) (node (lf 972861642219094152) (lf 963857187447791646) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107875993) (lf 8264898035527627112476) (lf 101717107875993) (lf 101717107875993)) (node (lf 135804116164807) (lf 11141341222) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 92918464454789) (lf 3522871) (lf 8560262135479863541828) (lf 92918464454789)) (node (lf 88859811120685952419553314) (lf 918833285130903604) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 7896026205547059920926) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 1044949473161969744) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9731956875) (lf 3244399) (lf 9731956875) (lf 9731956875)) (node (lf 3020251173) (lf 6346391609265000529936) (lf 3020251173) (lf 3020251173)) (node (lf 119310502125705) (lf 7896125292435443646508) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986864231) (lf 6051207673089068548108) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516339626117) (lf 819744752580083736) (lf 99516339626117) (lf 99516339626117)) (node (lf 64324987297813) (lf 9297861658262689251352) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513262256791060552) (lf 828747552714588168) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2007157) (lf 7969732112650693017622) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074084997) (lf 3293453) (lf 7231871364596804927524) (lf 11074084997)) (node (lf 846763051944411276) (lf 963862690173468712) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564861) (lf 7379508363183486566428) (lf 1564861) (lf 1564861)) (node (lf 6510288921) (lf 16510050422) (lf 6510288921) (lf 6510288921))) (node (node (lf 1006739467) (lf 3260741) (lf 9076843033735778336848) (lf 1006739467)) (node (lf 8486322021408760414342) (lf 1135014320695902262) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15369543813) (lf 7527046293573482151976) (lf 15369543813) (lf 15369543813)) (node (lf 876645) (lf 76974940848136) (lf 876645) (lf 876645))) (node (node (lf 9346855575561) (lf 3441021) (lf 9346855575561) (lf 9346855575561)) (node (lf 1062944631225090188) (lf 8264898028930557345808) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443753096) (lf 7527172397661583638574) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241481) (lf 1153035863212032012) (lf 15638241481) (lf 15638241481))) (node (node (lf 84022336846697872777953286) (lf 711654507528044572) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 9297915701458217795608) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556881) (lf 10403020812) (lf 123709085556881) (lf 123709085556881)) (node (lf 135805995245751) (lf 101166210285606) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4764852231) (lf 3391773) (lf 9002893903664964468772) (lf 4764852231)) (node (lf 1335331) (lf 900827139401121836) (lf 1335331) (lf 1335331)) (node (lf 4094074925) (lf 9298167905236374257692) (lf 4094074925) (lf 4094074925)) (node (lf 1007711) (lf 882796796832153638) (lf 1007711) (lf 1007711))) (node (node (lf 95117487743115) (lf 3293521) (lf 95117487743115) (lf 95117487743115)) (node (lf 31338833158153) (lf 1008923975214694486) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 7896026211044618059816) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925315) (lf 135249057988616) (lf 1925315) (lf 1925315))) (node (node (lf 936828446616682632) (lf 774698305241579536) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 855780147877691534) (lf 9297942718657935556624) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939107644646129676) (lf 7896107282434980642868) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639725) (lf 7305649321597894688782) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782210711) (lf 900805692213452828) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 6715425574329711493144) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443400389) (lf 10403037198) (lf 16443400389) (lf 16443400389)) (node (lf 1693418338862825528) (lf 12348932152) (lf 1693418338862825528) (lf 1693418338862825528))))) (node (node (node (node (lf 1106053) (lf 17181884606) (lf 17181491270) (lf 1106053)) (node (lf 10330573028832560988168) (lf 810734797835231262) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 466999) (lf 6198817663272125448220) (lf 466999) (lf 466999)) (node (lf 48934106488855) (lf 972862741596012564) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 79791760533807327459983364) (lf 3326247) (lf 7969930289725995352120) (lf 79791760533807327459983364)) (node (lf 125906229469349) (lf 918841538044854318) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 7527055295275178770462) (lf 12819292335) (lf 12819292335)) (node (lf 1810637) (lf 107762542297156) (lf 1810637) (lf 1810637))) (node (node (lf 7527046286980976582788) (lf 3211625) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8560118005452542083208) (lf 9297843639466133225488) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877828) (lf 7379508371979579588652) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 8560172030501967134728) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321931657363) (lf 702645109250031640) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308936883) (lf 9298122862643030704144) (lf 16308936883) (lf 16308936883)) (node (lf 14027382927) (lf 8265105225299742343240) (lf 14027382927) (lf 14027382927)) (node (lf 17181802728) (lf 101165136543766) (lf 17181802728) (lf 17181802728)))) (node (node (node (lf 872488965) (lf 3350935) (lf 134155988795496) (lf 872488965)) (node (lf 972878684850651272) (lf 1134996726899245086) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717040857240) (lf 7379472334386467536924) (lf 101717040857240) (lf 101717040857240)) (node (lf 972895731106496662) (lf 13153894427) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 110512261111941) (lf 3506491) (lf 7969930297422576746566) (lf 110512261111941)) (node (lf 100617059377319) (lf 1008905279020490804) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 7896107270340352737310) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 1107999867945271376) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 96217938927759) (lf 3482023) (lf 96217938927759) (lf 96217938927759)) (node (lf 7315234853) (lf 7379409277394614468624) (lf 7315234853) (lf 7315234853)) (node (lf 114912455598217) (lf 9298122878036193493036) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 107761535320076) (lf 16577798375) (lf 16577798375))) (node (node (lf 6641530511650192507012) (lf 900827138058944536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973740197) (lf 6715326495137909162008) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206733) (lf 936833943771676680) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576181) (lf 91270471270436) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13221601413) (lf 3326223) (lf 747687705479266340) (lf 13221601413)) (node (lf 8117414155484147122316) (lf 1134999473396146216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564851) (lf 9297969746852769595420) (lf 1564851) (lf 1564851)) (node (lf 14564384921) (lf 747687708499165220) (lf 14564384921) (lf 14564384921))) (node (node (lf 13624270987) (lf 3211591) (lf 13624270987) (lf 13624270987)) (node (lf 31338833174565) (lf 1008916274136809539) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736542807803314182) (lf 6641611585233067819048) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 843843) (lf 81372987424776) (lf 843843) (lf 843843))) (node (node (lf 44531361898505) (lf 3383707) (lf 44531361898505) (lf 44531361898505)) (node (lf 1433647) (lf 6715389541134645952528) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 7896125293534955274286) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 101164599672846) (lf 7449976939) (lf 7449976939))) (node (node (lf 118207768879251) (lf 774708756574732316) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 7379472332187444281368) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027399313) (lf 882790748511567884) (lf 14027399313) (lf 14027399313)) (node (lf 135805189939383) (lf 118758396592166) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 9597689991) (lf 3522845) (lf 8560181053094384680996) (lf 9597689991)) (node (lf 417827) (lf 963864884029186092) (lf 417827) (lf 417827)) (node (lf 8389107757) (lf 6715371534432717832222) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 1044926383417786406) (lf 1810587) (lf 1810587))) (node (node (lf 112711552835723) (lf 3473751) (lf 112711552835723) (lf 112711552835723)) (node (lf 7046897705) (lf 1135024762163740739) (lf 7046897705) (lf 7046897705)) (node (lf 48933703852103) (lf 7896107275837910876200) (lf 48933703852103) (lf 48933703852103)) (node (lf 1597603) (lf 7969732104954111623176) (lf 1597603) (lf 1597603))) (node (node (lf 114358941221000) (lf 810727102260609040) (lf 114358941221000) (lf 114358941221000)) (node (lf 104465350049934) (lf 7896017190651223769104) (lf 104465350049934) (lf 104465350049934)) (node (lf 130305886871693) (lf 8265060178308352278580) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980484301) (lf 9076536752677232869390) (lf 16980484301) (lf 16980484301))) (node (node (lf 7896026205551489900690) (lf 918841536836894748) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968418983) (lf 8264952076524132401176) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832836757) (lf 882790748645785614) (lf 14832836757) (lf 14832836757)) (node (lf 1024123) (lf 108864805060676) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1597573) (lf 2105597) (lf 13959544912) (lf 1597573)) (node (lf 101715094462601) (lf 819741998096760862) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639449) (lf 6715326497336932417564) (lf 3825639449) (lf 3825639449)) (node (lf 103366625961301253300994070) (lf 738675561106538518) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 79791760605869320014209028) (lf 3244337) (lf 1153035866164822072) (lf 79791760605869320014209028)) (node (lf 6641602578041397330052) (lf 1008901980485607470) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564847) (lf 6715425577628246376478) (lf 1564847) (lf 1564847)) (node (lf 14832738461) (lf 936857584546742342) (lf 14832738461) (lf 14832738461))) (node (node (lf 25840603750407) (lf 3342697) (lf 25840603750407) (lf 25840603750407)) (node (lf 3154485291) (lf 6420169578360718196752) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 9297969755648862617644) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 8560181037701221892104) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537312403) (lf 756688304778575896) (lf 10537312403) (lf 10537312403)) (node (lf 8929043885775664726162) (lf 6346382606463792283672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13960298638) (lf 9298122895628379537484) (lf 13960298638) (lf 13960298638)) (node (lf 140753327947984) (lf 127553416003606) (lf 140753327947984) (lf 140753327947984)))) (node (node (node (lf 1409392645) (lf 3178761) (lf 134156257230956) (lf 1409392645)) (node (lf 1302683) (lf 878296496611885096) (lf 1302683) (lf 1302683)) (node (lf 499739) (lf 9297933718055750565916) (lf 499739) (lf 499739)) (node (lf 1777753) (lf 13288562758) (lf 1777753) (lf 1777753))) (node (node (lf 110512261243017) (lf 3408193) (lf 1153040265150922822) (lf 110512261243017)) (node (lf 127005875314855) (lf 918834390481076278) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940559313576148996) (lf 8265060166213724373022) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 141302345474257) (lf 140751985139800) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10671480971) (lf 3424633) (lf 10671480971) (lf 10671480971)) (node (lf 95119232770189) (lf 9297870661063897497616) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668971721) (lf 7527082325669036064814) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 127552744914956) (lf 16577781927) (lf 16577781927))) (node (node (lf 30238650343447) (lf 963853888912908312) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447573) (lf 8264852997332330070040) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712329) (lf 85221278859272) (lf 1712329) (lf 1712329)) (node (lf 16980549813) (lf 114360215797796) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 7231862348606289805445) (lf 3293461) (lf 7305739405685070168100) (lf 7231862348606289805445)) (node (lf 10551960982613777399830) (lf 878297596391964716) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466523) (lf 7527172387765978988572) (lf 1466523) (lf 1466523)) (node (lf 15101272217) (lf 972867689868099620) (lf 15101272217) (lf 15101272217))) (node (node (lf 24740957921293) (lf 3457353) (lf 24740957921293) (lf 24740957921293)) (node (lf 2751782921) (lf 1135017070347386952) (lf 2751782921) (lf 2751782921)) (node (lf 15503794375) (lf 7895990182247599030312) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 101164197019656) (lf 1990885) (lf 1990885))) (node (node (lf 5435957261) (lf 684626312694005776) (lf 5435957261) (lf 5435957261)) (node (lf 3154436111) (lf 8264916043329066860560) (lf 3154436111) (lf 3154436111)) (node (lf 1679437) (lf 9298122879135705120814) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 118756785979406) (lf 1941613) (lf 1941613))) (node (node (lf 100615582834823) (lf 783712101566103580) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508503) (lf 9297933715856727310360) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761491) (lf 1044920335097200652) (lf 1761491) (lf 1761491)) (node (lf 7986913337) (lf 135251071254566) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 10134610055) (lf 3522847) (lf 1153040262869221412) (lf 10134610055)) (node (lf 1466531) (lf 1135001675037114412) (lf 1466531) (lf 1466531)) (node (lf 16980091061) (lf 9297915704756752678942) (lf 16980091061) (lf 16980091061)) (node (lf 120960373571738) (lf 882806692436803640) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 95118293082253) (lf 3490139) (lf 95118293082253) (lf 95118293082253)) (node (lf 92919941079177) (lf 1135030264486920288) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964745) (lf 9298077839840896450600) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 7305658325498614562824) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013707411) (lf 900827137522073616) (lf 12013707411) (lf 12013707411)) (node (lf 3154452497) (lf 7527091316375616405520) (lf 3154452497) (lf 3154452497)) (node (lf 121510062301325) (lf 9298167918430513791028) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590573) (lf 82473304375316) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253401) (lf 1008895937198424092) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 8264961083723387158552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443482309) (lf 1044920335231418382) (lf 16443482309) (lf 16443482309)) (node (lf 14020088513050675216444) (lf 129755526299716) (lf 14020088513050675216444) (lf 14020088513050675216444)))))) (node (node (node (node (node (lf 548869) (lf 1153060609204256988) (lf 114362497499206) (lf 548869)) (node (lf 48929945346057) (lf 1135014318951071772) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 9298059816646293913624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990910679371776148) (lf 9932333076) (lf 990910679371776148) (lf 990910679371776148))) (node (node (lf 13356032135) (lf 3309861) (lf 7969930279830390702118) (lf 13356032135)) (node (lf 88255274378863047984037892) (lf 819750800632234030) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 7527046288075924013086) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1098979474550980664) (lf 8389369933) (lf 8389369933))) (node (node (lf 112711552835717) (lf 3440993) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716168319113) (lf 6420151563962208682000) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745221) (lf 6715398563727063498796) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 7305739390291907379208) (lf 7852564549) (lf 7852564549))) (node (node (lf 1220629) (lf 1008895936393117712) (lf 1220629) (lf 1220629)) (node (lf 335889) (lf 7896107262643771342864) (lf 335889) (lf 335889)) (node (lf 8707854109071898132676) (lf 8265060179407863906358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 201218077835310) (lf 118757188632596) (lf 201218077835310) (lf 201218077835310)))) (node (node (node (lf 1204363) (lf 3187075) (lf 129756868477016) (lf 1204363)) (node (lf 119309428007061) (lf 918823944785068062) (lf 119309428007061) (lf 119309428007061)) (node (lf 466969) (lf 9297870667660967264284) (lf 466969) (lf 466969)) (node (lf 135804250415303) (lf 1044920335768289302) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 110511187370119) (lf 3359031) (lf 7969930296323065118788) (lf 110511187370119)) (node (lf 1368103) (lf 819754092724666420) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 9297969747952281223198) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 1098987171132375110) (lf 1843297) (lf 1843297))) (node (node (lf 9961448981879765196806) (lf 3342701) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 15772016811) (lf 8264843985735028801552) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 7896107278036934131756) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986815079) (lf 1153040260990173192) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516071190661) (lf 810737553325326360) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638464533) (lf 7526974227183351070744) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 10402988040) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 6789140491931134230550) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630814725) (lf 3178765) (lf 135256305746036) (lf 4630814725)) (node (lf 10478164998020038606868) (lf 878301994170105896) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 417835) (lf 7895990175650529263644) (lf 417835) (lf 417835)) (node (lf 5973401625) (lf 15570526312) (lf 5973401625) (lf 5973401625))) (node (node (lf 7379454317793767399558) (lf 3178821) (lf 9076770976141740277840) (lf 7379454317793767399558)) (node (lf 6715398561535624495238) (lf 1008913531129298998) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490495621) (lf 6420241649148895789096) (lf 13490495621) (lf 13490495621)) (node (lf 140752589652176) (lf 134150821412974) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 11745353871) (lf 3375485) (lf 11745353871) (lf 11745353871)) (node (lf 130304812884109) (lf 7379454313390888255504) (lf 130304812884109) (lf 130304812884109)) (node (lf 7969930299079227113608) (lf 7527091332868290822190) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282128667113555558440) (lf 6789140486433576091660) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 30238650327047) (lf 1134990677303123992) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702859460757) (lf 7527028270378879615000) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027432137) (lf 698136016963354636) (lf 14027432137) (lf 14027432137)) (node (lf 13798700558169410289718) (lf 134151425392676) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764803079) (lf 3490073) (lf 7305793448880598712356) (lf 4764803079)) (node (lf 87421510402190) (lf 819749701120606252) (lf 87421510402190) (lf 87421510402190)) (node (lf 499757) (lf 9298077833243826683932) (lf 499757) (lf 499757)) (node (lf 1007709) (lf 1107975678689460260) (lf 1007709) (lf 1007709))) (node (node (lf 80999653353768227677749252) (lf 3178833) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3825541157) (lf 1135019267223158860) (lf 3825541157) (lf 3825541157)) (node (lf 15503777927) (lf 8264952085320225423400) (lf 15503777927) (lf 15503777927)) (node (lf 1892547) (lf 127552476479496) (lf 1892547) (lf 1892547))) (node (node (lf 114908697059465) (lf 711647910458277904) (lf 114908697059465) (lf 114908697059465)) (node (lf 61026049777679) (lf 7527055287578597376016) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 8264961099116549947444) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 6125057700878335901710) (lf 15906726093) (lf 15906726093))) (node (node (lf 118209782145171) (lf 819744752848519196) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104703966975552176150) (lf 7895990173451506008088) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564352197) (lf 140747891376140) (lf 14564352197) (lf 14564352197)) (node (lf 7852597305) (lf 118759604551736) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 155659) (lf 1139544861982818492) (lf 13288456262) (lf 155659)) (node (lf 48932092846101) (lf 878296495940796446) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655861) (lf 8265105198911463276568) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854576788) (lf 882790749048438804) (lf 1098999269854576788) (lf 1098999269854576788))) (node (node (lf 40133852274697) (lf 3227943) (lf 1153040263003439142) (lf 40133852274697)) (node (lf 95119098552453) (lf 918829986595848227) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309039) (lf 6641611579735509680158) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 972885282054144068) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046280383705464964) (lf 3539297) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 828755251310133384) (lf 7526956208386795044880) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933703852041) (lf 8264925065921484406828) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443580645) (lf 7305793433487435923464) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004497941) (lf 1134986279256612880) (lf 29139004497941) (lf 29139004497941)) (node (lf 92487031301390908245950482) (lf 8265060158517142978576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898083468) (lf 9298167919530025418806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248919761) (lf 7305649324896429572116) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 1597587) (lf 3260675) (lf 17181638744) (lf 1597587)) (node (lf 972878684850667668) (lf 1008895937332641822) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101716973658265) (lf 9297915703657241051164) (lf 101716973658265) (lf 101716973658265)) (node (lf 135804116164759) (lf 12348489755) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 110510650499205) (lf 3359035) (lf 8707836088069808390212) (lf 110510650499205)) (node (lf 88859811084653856798556166) (lf 963869287243235380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 8264961087021922041886) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 1062963871671484496) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 87420906365063) (lf 3285391) (lf 87420906365063) (lf 87420906365063)) (node (lf 7315234859) (lf 6420178585559972954128) (lf 7315234859) (lf 7315234859)) (node (lf 128106595147913) (lf 8265060173910305767468) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 90169349013516) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537312389) (lf 819738699561877528) (lf 10537312389) (lf 10537312389)) (node (lf 93089501971846011145191444) (lf 6346391613663047041048) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1513254010118275088) (lf 882790748243132424) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8389566517) (lf 8560027923010472411158) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 7305658340891777351716) (lf 13221568645)) (node (lf 990878240020267148) (lf 1008898681950724136) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548467) (lf 7527082315773431414812) (lf 1548467) (lf 1548467)) (node (lf 5973286937) (lf 2097179) (lf 5973286937) (lf 5973286937))) (node (node (lf 9597722763) (lf 3293509) (lf 1153049062452035672) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 918844288233209928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 7895981175048344272936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827459) (lf 78074452492296) (lf 827459) (lf 827459))) (node (node (lf 1140973581) (lf 3473789) (lf 1140973581) (lf 1140973581)) (node (lf 1062952877763674252) (lf 9297915697060171284496) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663051) (lf 7896107279136445759534) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 6051207674188580175886) (lf 15638241449) (lf 15638241449))) (node (node (lf 84023517546404981246148614) (lf 878288799225069596) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 6420241640352802766872) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432081) (lf 738675560435449868) (lf 14027432081) (lf 14027432081)) (node (lf 16577781975) (lf 107763280150566) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2617434119) (lf 3440925) (lf 9076680879959936892964) (lf 2617434119)) (node (lf 303139) (lf 918828887084204067) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 6346436652957855711262) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608356753915930) (lf 891803996086911014) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 112709673787531) (lf 3359063) (lf 112709673787531) (lf 112709673787531)) (node (lf 57728185999397) (lf 1008923970718318659) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 8264961092519480180776) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925283) (lf 17180983304) (lf 1925283) (lf 1925283))) (node (node (lf 936828446616682632) (lf 878296495001272336) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 104465350082726) (lf 6715425569931664982032) (lf 104465350082726) (lf 104465350082726)) (node (lf 114912724082885) (lf 8265042163909842763828) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484325) (lf 7969732108252646506510) (lf 16980484325) (lf 16980484325))) (node (node (lf 118209782145159) (lf 900827138327379996) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107859607) (lf 7379508360984463310872) (lf 101717107859607) (lf 101717107859607)) (node (lf 14161584277) (lf 738675560569667598) (lf 14161584277) (lf 14161584277)) (node (lf 1693418338862694456) (lf 134152767569976) (lf 1693418338862694456) (lf 1693418338862694456))))) (node (node (node (node (lf 1138821) (lf 17181884606) (lf 118761215164496) (lf 1138821)) (node (lf 10330573028832560971784) (lf 810737553727979550) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825655849) (lf 6346391615862070296604) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254295) (lf 1044920335634071572) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 79791760605864921497911300) (lf 3457325) (lf 8560226100085774745656) (lf 79791760605864921497911300)) (node (lf 99517413499013) (lf 963865988708352046) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 7895990176750040891422) (lf 12819292319) (lf 12819292319)) (node (lf 2072797) (lf 1098986071620747332) (lf 2072797) (lf 2072797))) (node (node (lf 1171471) (lf 3228009) (lf 1171471) (lf 1171471)) (node (lf 1044936279962468488) (lf 5829873768000938803216) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99135164195684672269221896) (lf 7527082324569524437036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 1153029265873731592) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516071190675) (lf 878287699444989976) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 9298167898639304491024) (lf 12282388627) (lf 12282388627)) (node (lf 13624729743) (lf 9298122893429356281928) (lf 13624729743) (lf 13624729743)) (node (lf 15839592656) (lf 108861718052886) (lf 15839592656) (lf 15839592656)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 135255500439656) (lf 1409359877)) (node (lf 237595) (lf 1134993975838007326) (lf 237595) (lf 237595)) (node (lf 101717040758936) (lf 7527046286976412385308) (lf 101717040758936) (lf 101717040758936)) (node (lf 1108004270019068054) (lf 13154607172) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 92919001391241) (lf 3522875) (lf 8560226107782356140102) (lf 92919001391241)) (node (lf 96218610196615) (lf 1008913530995081268) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953940561512800755778) (lf 8265042151815214858270) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1585320401323098192) (lf 140751448268880) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 10671497359) (lf 3309941) (lf 10671497359) (lf 10671497359)) (node (lf 7315234829) (lf 7526983229984559317008) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906181) (lf 9298167914032467279916) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 108861046964236) (lf 15638257863) (lf 15638257863))) (node (node (lf 1237015) (lf 918817891967852568) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 7379409281792660979736) (lf 101716973740181) (lf 101716973740181)) (node (lf 1712333) (lf 1044920334828765192) (lf 1712333) (lf 1712333)) (node (lf 16443662517) (lf 101166076067876) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074183301) (lf 3457297) (lf 9002758795676143108132) (lf 11074183301)) (node (lf 1302559) (lf 783720896249823267) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 7527091322972686172188) (lf 1564843) (lf 1564843)) (node (lf 123709622509721) (lf 828752501791981604) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 7453250302387237781643) (lf 3227975) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 22542605918217) (lf 1008916280780783688) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 6715398561528040243240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942147) (lf 82472499068936) (lf 942147) (lf 942147))) (node (node (lf 5435957263) (lf 98966985793588) (lf 5435957263) (lf 5435957263)) (node (lf 3154468903) (lf 7379472327789397770256) (lf 3154468903) (lf 3154468903)) (node (lf 1925323) (lf 8265060175009817395246) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 107761669537806) (lf 15906726091) (lf 15906726091))) (node (node (lf 87421443301511) (lf 774704902311346204) (lf 87421443301511) (lf 87421443301511)) (node (lf 1499191) (lf 7527046284777389129752) (lf 1499191) (lf 1499191)) (node (lf 15101206673) (lf 891797947766325260) (lf 15101206673) (lf 15101206673)) (node (lf 1112522164304265398) (lf 127554489745446) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 9076689887159191650340) (lf 10134560903)) (node (lf 1351843) (lf 1008900885470511148) (lf 1351843) (lf 1351843)) (node (lf 8389107741) (lf 7379454321087469649950) (lf 8389107741) (lf 8389107741)) (node (lf 1728715) (lf 1062940781927301158) (lf 1728715) (lf 1728715))) (node (node (lf 86321394720901) (lf 3490135) (lf 86321394720901) (lf 86321394720901)) (node (lf 7046766601) (lf 1135024766928781398) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874311) (lf 8265042157312772997160) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 8560027915313891016712) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1543675923) (lf 819744752043212816) (lf 1543675923) (lf 1543675923)) (node (lf 385069) (lf 8264952072126085890064) (lf 385069) (lf 385069)) (node (lf 121510062301381) (lf 9298077846437966217268) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484269) (lf 7674593210272011567118) (lf 16980484269) (lf 16980484269))) (node (node (lf 7896026202252887867526) (lf 963859940924637212) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968418967) (lf 9297969744653746339864) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443449541) (lf 891797947900542990) (lf 16443449541) (lf 16443449541)) (node (lf 2072701) (lf 114362363281476) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138823) (lf 17249050849) (lf 134154378182736) (lf 1138823)) (node (lf 119307280507017) (lf 900806791724818462) (lf 119307280507017) (lf 119307280507017)) (node (lf 466997) (lf 7379409283991684235292) (lf 466997) (lf 466997)) (node (lf 103367511432038939215151126) (lf 747682760361295894) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 84122371432583) (lf 3309873) (lf 7674737355146901635140) (lf 84122371432583)) (node (lf 8412526040113757855906) (lf 1008913530592428078) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564831) (lf 7379508364282998194206) (lf 1564831) (lf 1564831)) (node (lf 16980353181) (lf 972886381565771846) (lf 16980353181) (lf 16980353181))) (node (node (lf 81604190059559036492267526) (lf 3178861) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11745468587) (lf 6641530507245635469328) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 7527091331768779194412) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 1153030365385375752) (lf 15369543845) (lf 15369543845))) (node (node (lf 12147925139) (lf 774708756306296856) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 6420169582758764707864) (lf 1482805) (lf 1482805)) (node (lf 13960265870) (lf 9298167931624653324364) (lf 13960265870) (lf 13960265870)) (node (lf 1990771) (lf 10067230742) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2483134469) (lf 3211529) (lf 135255768875116) (lf 2483134469)) (node (lf 1269907) (lf 783718705078321192) (lf 1269907) (lf 1269907)) (node (lf 1007677) (lf 6641611578635998052380) (lf 1007677) (lf 1007677)) (node (lf 53332287348809) (lf 13959913552) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 6198790635083801870468) (lf 3440961) (lf 8560262142076933308496) (lf 6198790635083801870468)) (node (lf 127004935774343) (lf 918841538581725238) (lf 127004935774343) (lf 127004935774343)) (node (lf 11953940561512599404548) (lf 9298077834343338311710) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 141302345441489) (lf 1062977065811017832) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 130303739125925) (lf 6346436645261274316816) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013001) (lf 7896017207143898185774) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 129751768203276) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830836387863) (lf 1008895936929988632) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702859493557) (lf 9297870665461944008728) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027399313) (lf 1098963530357309448) (lf 14027399313) (lf 14027399313)) (node (lf 16443547829) (lf 118758262374436) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1105927) (lf 3162391) (lf 7969822192339821985828) (lf 1105927)) (node (lf 10551960982613777399822) (lf 810742494416699427) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1400987) (lf 8265042150715703230492) (lf 1400987) (lf 1400987)) (node (lf 14564270233) (lf 1044925283906158628) (lf 14564270233) (lf 14564270233))) (node (node (lf 42333143965709) (lf 3375437) (lf 42333143965709) (lf 42333143965709)) (node (lf 7046766631) (lf 963882476215304259) (lf 7046766631) (lf 7046766631)) (node (lf 13490512007) (lf 8264925063722461151272) (lf 13490512007) (lf 13490512007)) (node (lf 1876163) (lf 107761266884616) (lf 1876163) (lf 1876163))) (node (node (lf 5435957257) (lf 734172510832263184) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 9297933711458680799248) (lf 7449468967) (lf 7449468967)) (node (lf 59928551710733) (lf 9298167915131978907694) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 127552879132686) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118207768879239) (lf 878297595318222876) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424633159703) (lf 6641611576436974796824) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990867) (lf 1062934733606715404) (lf 1990867) (lf 1990867)) (node (lf 7986815065) (lf 17181229094) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 7231952430489609371686) (lf 11208351879)) (node (lf 1351717) (lf 1135001672419401772) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 6420241643651337650206) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 891813891691561016) (lf 1810525) (lf 1810525))) (node (node (lf 112710479126669) (lf 3539291) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104447402149) (lf 5756068777307456864272) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 8265105207707556298792) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 7674593206973476683784) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161191059) (lf 918823943845543952) (lf 14161191059) (lf 14161191059)) (node (lf 385041) (lf 7896026197850478526480) (lf 385041) (lf 385041)) (node (lf 130306155323533) (lf 7896107283534492270646) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 90169885884436) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13745439023113) (lf 1008892084880957468) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 9297978751853001097240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832672917) (lf 1062934733740933134) (lf 14832672917) (lf 14832672917)) (node (lf 14020088513050138345532) (lf 13154238532) (lf 14020088513050138345532) (lf 14020088513050138345532)))))) (node (node (node (node (node (lf 90119) (lf 1153060609204256956) (lf 118760544075846) (lf 90119)) (node (lf 48932092846103) (lf 878294296917508126) (lf 48932092846103) (lf 48932092846103)) (node (lf 1515577) (lf 7896125281440327368728) (lf 1515577) (lf 1515577)) (node (lf 1098999269854691476) (lf 738675560972320788) (lf 1098999269854691476) (lf 1098999269854691476))) (node (node (lf 7305658333200028598407) (lf 3326245) (lf 936839989340799014) (lf 7305658333200028598407)) (node (lf 88255274414891845003001860) (lf 878301994572759086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516151) (lf 7895981169550786134046) (lf 516151) (lf 516151)) (node (lf 6241755165) (lf 140749837656120) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552966797) (lf 3473761) (lf 112711552966797) (lf 112711552966797)) (node (lf 128105521160357) (lf 6641512492847125954576) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166948361) (lf 7379481350381815316524) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564517) (lf 7674674271766769500168) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944596496403) (lf 1008885487811190800) (lf 15944596496403) (lf 15944596496403)) (node (lf 1369119578441187344) (lf 8265042144118633463824) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 8117504253868195217548) (lf 9298077847537477845046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 201218077802542) (lf 127553281785876) (lf 201218077802542) (lf 201218077802542)))) (node (node (node (lf 1335435) (lf 3195139) (lf 14496415832) (lf 1335435)) (node (lf 119309428007049) (lf 918821190502998046) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974313) (lf 6346436651858344083484) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441649815) (lf 85222218383382) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 110512261111943) (lf 3408183) (lf 8560226106682844512324) (lf 110512261111943)) (node (lf 30239724216359) (lf 900818892459933748) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 7379517371482252951582) (lf 614467) (lf 614467)) (node (lf 53332690018385) (lf 1107994370387132486) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 87420906365067) (lf 3162479) (lf 87420906365067) (lf 87420906365067)) (node (lf 8633859947400709554314) (lf 9297861653864642740240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 8265042159511796252716) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 78074720927756) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268876933) (lf 810731500307120152) (lf 10268876933) (lf 10268876933)) (node (lf 64325255864357) (lf 7895909108658213191704) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 738675560167014408) (lf 53331750395921) (lf 53331750395921)) (node (lf 16309182643) (lf 7231862349700968775702) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 9463472261) (lf 3195149) (lf 17181884534) (lf 9463472261)) (node (lf 10478164998020038606860) (lf 918826693899681832) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1007667) (lf 8264925057125391384604) (lf 1007667) (lf 1007667)) (node (lf 6510288969) (lf 15838961772) (lf 6510288969) (lf 6510288969))) (node (node (lf 7379454317793767399556) (lf 3195205) (lf 1153040265822011472) (lf 7379454317793767399556)) (node (lf 8486322024707362447522) (lf 1135007172595253302) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15369609413) (lf 6641602578033813061672) (lf 15369609413) (lf 15369609413)) (node (lf 140752589619408) (lf 135250333057134) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 6420178585566483398790) (lf 3391869) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 846771849111306380) (lf 7527028265980833103888) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560226109437932765320) (lf 8264961095818015064110) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257865) (lf 7674584201973245181964) (lf 15638257865) (lf 15638257865))) (node (node (lf 47832447049751) (lf 1135014318682636312) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322458773) (lf 7895963151853741735960) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 698139315498287116) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880279) (lf 135250937036836) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1543626759) (lf 3522841) (lf 7969876235535350530084) (lf 1543626759)) (node (lf 104464276209814) (lf 819749694678155308) (lf 104464276209814) (lf 104464276209814)) (node (lf 499741) (lf 8265105201110486532124) (lf 499741) (lf 499741)) (node (lf 761883) (lf 140748495478820) (lf 761883) (lf 761883))) (node (node (lf 81000834017446539126980612) (lf 3211601) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2751766537) (lf 1135019264605519939) (lf 2751766537) (lf 2751766537)) (node (lf 8486466154191170060422) (lf 9297969753449839362088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892515) (lf 129751499767816) (lf 1892515) (lf 1892515))) (node (node (lf 114908697043081) (lf 756694357259911184) (lf 114908697043081) (lf 114908697043081)) (node (lf 96218744414351) (lf 7895990169053459496976) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 9297978767246163886132) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726061) (lf 6789140487533087719438) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615985488007) (lf 819740898585133084) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407757334) (lf 8264925054926368129048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443449555) (lf 698139315632504846) (lf 16443449555) (lf 16443449555)) (node (lf 7852466233) (lf 127555697705016) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 548883) (lf 17249001663) (lf 134153707094086) (lf 548883)) (node (lf 48932092846089) (lf 783715955963707422) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655849) (lf 9298122867041077215256) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 891797948303196180) (lf 1761367) (lf 1761367))) (node (node (lf 40134926016521) (lf 3260711) (lf 7674728341350577111096) (lf 40134926016521)) (node (lf 125905692598437) (lf 918829992434565166) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309023) (lf 6715398556030482104350) (lf 4228309023) (lf 4228309023)) (node (lf 16980386013) (lf 1044942876092203076) (lf 16980386013) (lf 16980386013))) (node (node (lf 7527046286980976582794) (lf 3162467) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1044936279962468516) (lf 7895891089861657165840) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874249) (lf 9297942734051098345516) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 7674728314962298044424) (lf 15638241477) (lf 15638241477))) (node (node (lf 83417800140907063963435012) (lf 1135014318145765392) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282405043) (lf 9298077826646756917264) (lf 12282405043) (lf 12282405043)) (node (lf 14027415751) (lf 8265060189303468556360) (lf 14027415751) (lf 14027415751)) (node (lf 17248886993) (lf 90170020102166) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 129757942218856) (lf 7158066364012550996100)) (node (lf 7969822186296669536392) (lf 1008893184392585246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 833265998702641304) (lf 6420241642551826022428) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804116066455) (lf 12349300792) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 92919001325701) (lf 3391803) (lf 972885279034245188) (lf 92919001325701)) (node (lf 88859811120682653817520134) (lf 963869282075697204) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 9297978755151535980574) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 114359612063824) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 96216999387271) (lf 3309935) (lf 96216999387271) (lf 96216999387271)) (node (lf 59926403964965) (lf 6641539514444890226704) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013061) (lf 9298077842039919706156) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 91268860657676) (lf 7449927719) (lf 7449927719))) (node (node (lf 12147990677) (lf 900809545872900120) (lf 12147990677) (lf 12147990677)) (node (lf 93091568025198314593337380) (lf 6420178589958019465240) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513262256791027728) (lf 891797947497889800) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 13724936101522781798452) (lf 738672809643114518) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 10000375941) (lf 3211535) (lf 7969741127546529169444) (lf 10000375941)) (node (lf 990895282651873428) (lf 1008913530189774888) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548459) (lf 7896017197248293535772) (lf 1548459) (lf 1548459)) (node (lf 15101272279) (lf 2097307) (lf 15101272279) (lf 15101272279))) (node (node (lf 13624254603) (lf 3342661) (lf 1153051261475323992) (lf 13624254603)) (node (lf 1384489) (lf 963880277192015939) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 8264916056523206393896) (lf 1630279) (lf 1630279)) (node (lf 827427) (lf 6124958618387998687240) (lf 827427) (lf 827427))) (node (node (lf 44531361898509) (lf 3506557) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707709974640019669132) (lf 6420241635954756255760) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 8265042160611307880494) (lf 1679563) (lf 1679563)) (node (lf 15638012073) (lf 90169483231246) (lf 15638012073) (lf 15638012073))) (node (node (lf 87421443301523) (lf 756694358065217564) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 6641602569237720039448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206729) (lf 747682759690207244) (lf 15101206729) (lf 15101206729)) (node (lf 16577781943) (lf 108862791794726) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764917767) (lf 3473693) (lf 1153029267752779812) (lf 4764917767)) (node (lf 319523) (lf 918828892922937388) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 6420223629252828135454) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 936839992360697894) (lf 1810643) (lf 1810643))) (node (node (lf 95118293049483) (lf 3408215) (lf 95118293049483) (lf 95118293049483)) (node (lf 57727112224777) (lf 1008923977362178134) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 9297978760649094119464) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 6125057697579801018376) (lf 1990851) (lf 1990851))) (node (node (lf 114358941237388) (lf 783715955024183312) (lf 114358941237388) (lf 114358941237388)) (node (lf 96218677297294) (lf 7379508356586416799760) (lf 96218677297294) (lf 96218677297294)) (node (lf 114912724082829) (lf 9298059832039456702516) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 738668411596603406) (lf 15906676941) (lf 15906676941))) (node (node (lf 6715326495144419672198) (lf 918823944650850332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 7527082313574408159256) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832836805) (lf 747682759824424974) (lf 14832836805) (lf 14832836805)) (node (lf 1693418338057388088) (lf 135252279214136) (lf 1693418338057388088) (lf 1693418338057388088))))) (node (node (node (node (lf 1204357) (lf 2097342) (lf 127557308317776) (lf 1204357)) (node (lf 84122774184073) (lf 810734798842003486) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825655833) (lf 6420178592157042720796) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 85222084165652) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 79791760605869319544422404) (lf 3178801) (lf 9002947957855609290808) (lf 79791760605869319544422404)) (node (lf 125906229502117) (lf 963865983540813870) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564855) (lf 8264925058224903012382) (lf 1564855) (lf 1564855)) (node (lf 1810589) (lf 1107993270875504708) (lf 1810589) (lf 1810589))) (node (node (lf 25840603766799) (lf 3260777) (lf 25840603766799) (lf 25840603766799)) (node (lf 1044936279962452104) (lf 6198808649475800924176) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 99135754527523827993837576) (lf 7896017206044386557996) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676901) (lf 7674737322161552801800) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268876947) (lf 711652308504789016) (lf 10268876947) (lf 10268876947)) (node (lf 16308953267) (lf 5829873772398985314328) (lf 16308953267) (lf 16308953267)) (node (lf 13960298694) (lf 9298167929425630068808) (lf 13960298694) (lf 13960298694)) (node (lf 17181802704) (lf 114359276273686) (lf 17181802704) (lf 17181802704)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 17181769832) (lf 2483101701)) (node (lf 253979) (lf 1135014319085289502) (lf 253979) (lf 253979)) (node (lf 101716906541208) (lf 7895981168451274506268) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108004270018969750) (lf 13154345028) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 110511187435657) (lf 3350935) (lf 1153035867104346182) (lf 110511187435657)) (node (lf 127005338443943) (lf 1135006073083625524) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953832472922519257092) (lf 9298059819944828796958) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709890961617) (lf 1044953871208480856) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11745239183) (lf 3252619) (lf 11745239183) (lf 11745239183)) (node (lf 59926403915789) (lf 7895918111459421437968) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 6715425586424339398702) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 114358605185036) (lf 15638257831) (lf 15638257831))) (node (node (lf 17044108140563) (lf 918823944382414872) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702322573477) (lf 7526983234382605828120) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432081) (lf 1044909888595886088) (lf 14027432081) (lf 14027432081)) (node (lf 16980549861) (lf 107763145932836) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221666949) (lf 3195157) (lf 9076545771971115532324) (lf 13221666949)) (node (lf 10551816850382935736334) (lf 783720904101576748) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564827) (lf 7896026204447548293148) (lf 1564827) (lf 1564827)) (node (lf 119311441666201) (lf 882795697320525860) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 57727112241189) (lf 1135017068199903304) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 7379481348182792060968) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 106994141370981130044981282) (lf 90169080578056) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1140957193) (lf 123158389325859) (lf 1140957193) (lf 1140957193)) (node (lf 3154468879) (lf 7527046280379342618640) (lf 3154468879) (lf 3154468879)) (node (lf 1663115) (lf 9298077843139431333934) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 108861181181966) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985504407) (lf 878296495806578716) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772796951) (lf 7895981166252251250712) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728595) (lf 936833944040112140) (lf 1728595) (lf 1728595)) (node (lf 7986913385) (lf 129753513033766) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 8560262117887677497380) (lf 11208302727)) (node (lf 1368227) (lf 1008900880973979692) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 7895963155152276619294) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 91269867880486) (lf 1728667) (lf 1728667))) (node (node (lf 95117487743109) (lf 3359067) (lf 95117487743109) (lf 95117487743109)) (node (lf 57728185999369) (lf 1135030262339436640) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 9298059825442386935848) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 6789149491433807593480) (lf 1876069) (lf 1876069))) (node (node (lf 3422740499) (lf 819734301515366416) (lf 3422740499) (lf 3422740499)) (node (lf 3154485265) (lf 9297969740255699828752) (lf 3154485265) (lf 3154485265)) (node (lf 130306155323589) (lf 8265105214304626065460) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 8560036925811680657422) (lf 15906480301) (lf 15906480301))) (node (node (lf 7896026205551489900678) (lf 963856087936163868) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505322663) (lf 7379517368183718068248) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564237461) (lf 936833944174329870) (lf 14564237461) (lf 14564237461)) (node (lf 14020088513050675347548) (lf 118760409858116) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1204359) (lf 2105569) (lf 135253889826896) (lf 1204359)) (node (lf 119309428007063) (lf 900809546275553310) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825639449) (lf 7526983236581629083676) (lf 3825639449) (lf 3825639449)) (node (lf 103367511405016791359471638) (lf 882790749182656534) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 92918464454791) (lf 3195187) (lf 7969885260326791331908) (lf 92918464454791)) (node (lf 8412490009117514285188) (lf 1135002774548742190) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926021685304) (lf 7527082316872943042590) (lf 175926021685304) (lf 175926021685304)) (node (lf 6510338135) (lf 1044943975603830854) (lf 6510338135) (lf 6510338135))) (node (node (lf 9961376916589078724614) (lf 3195245) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11611234443) (lf 7379400270195359711248) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 7896026213243641315372) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 7969930263337716285448) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 86321931657349) (lf 774702703288090648) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638579221) (lf 6641530511643681980440) (lf 31339638579221) (lf 31339638579221)) (node (lf 13557612686) (lf 9298167937122211463254) (lf 13557612686) (lf 13557612686)) (node (lf 7852679219) (lf 135249997512726) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4630618117) (lf 3227913) (lf 17181802604) (lf 4630618117)) (node (lf 1269899) (lf 810740302842593320) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 6715398554930970476572) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 14496235547) (lf 6510288983) (lf 6510288983))) (node (node (lf 7379382255801213173892) (lf 3506497) (lf 8707836094666878156880) (lf 7379382255801213173892)) (node (lf 100617059360903) (lf 963870381587324982) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758963909) (lf 8265105202209998159902) (lf 13758963909) (lf 13758963909)) (node (lf 1153045214430691536) (lf 127553751597160) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 96217938911367) (lf 3539321) (lf 96217938911367) (lf 96217938911367)) (node (lf 130303739125901) (lf 6420223621556246741008) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 8264952088618760306734) (lf 128107132035209) (lf 128107132035209)) (node (lf 1108013067185733798) (lf 9396142092) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 47832447000599) (lf 1008889885857701912) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 6420223625954293252120) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843409) (lf 1098953084124430344) (lf 1843409) (lf 1843409)) (node (lf 1135041812513980596) (lf 127554355527716) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1006706695) (lf 3211543) (lf 8560118002699601379364) (lf 1006706695)) (node (lf 86441664369572064459407374) (lf 810742501865848876) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 855787295240175770) (lf 9298059818845317169180) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1008925627905540248) (lf 1062939682415673380) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 42334217707533) (lf 3391821) (lf 42334217707533) (lf 42334217707533)) (node (lf 31338833174537) (lf 1008918477656555596) (lf 31338833174537) (lf 31338833174537)) (node (lf 118210990497927) (lf 9297942731852075089960) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876131) (lf 108860778528776) (lf 1876131) (lf 1876131))) (node (node (lf 10035389073414974177288) (lf 702640711203520528) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7449468943) (lf 6641611572038928285712) (lf 7449468943) (lf 7449468943)) (node (lf 59928820162629) (lf 7379517383576880857140) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845590572) (lf 9530359822) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 118209782161559) (lf 810737553593761820) (lf 118209782161559) (lf 118209782161559)) (node (lf 93694038668630720082395158) (lf 6715398552731947221016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728659) (lf 85221547294732) (lf 1728659) (lf 1728659)) (node (lf 7986815033) (lf 107764488110136) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 7674674288259443916838) (lf 13355835527)) (node (lf 29140078370853) (lf 1135014320024813612) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091053) (lf 6641602572536254922782) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 936849887965347896) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716168335497) (lf 5829855753602429288464) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933703852101) (lf 9298122875837170237480) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258149) (lf 7969741112153366380552) (lf 7047258149) (lf 7047258149))) (node (node (lf 12013723795) (lf 918813493921603600) (lf 12013723795) (lf 12013723795)) (node (lf 368681) (lf 8264961079325340647440) (lf 368681) (lf 368681)) (node (lf 121509793800333) (lf 8265042165009354391606) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 101165002326036) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31337759301653) (lf 1008913529384468508) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 7527172385566955733016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443482261) (lf 85221681512462) (lf 16443482261) (lf 16443482261)) (node (lf 114852565098911132447113276) (lf 134153572876356) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))))
set_option maxRecDepth 524288 in
private def p44202 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46d613691b4a49309bc924525183ea07cc00b8135017d493e4468851926e2142926c62709cd492e00b801303dd4926394806d055d491e137817503fe0f641578861839a223c4968860a48b0c2c2a080c4a487170436043d3852206c41e7c3d3089a0f3a920c4d90c61450e0429142a47f068c34b8606a47b16fc362523b8936205a0fbc46908c6119468d41f383ee007c0f95239a47248ec7df82eb1fcd48ee17782f71f6948e67728edb05da3b5a91bc27500a20a6a7c2c54f0b313dee7bd8f851fca07fc7cc4f7ba46e3dfc1038f7aa46f08341008f92a46b05e40d952338d161964360489592662252918c59d0b2e034c0a3522f8e3a0a8a916c3f907e20c3a915c697049948a62f6867aa44f033408452258f421efa911c7a10e321efa910c451089609a290fc13b005d05fe0f0817f07a210ca166c49509320b3290ec49307f5486e378802ea19305e40f8425184720942861c0df18c5246e45b891aa12f20944885095a12e432485e87e721290a16136803d066e0a1284bd09721861f9484950978fd21f8c84b42518d2e094290cc1af0799485e0668146a42b033408651d9889247644a241818476060433d520b8336482a909c27724231cec166520f8ce2165a906c68b0d8122d622488c3116922a649e88a8a4171a5c86e520986920d4418f810aa29b12648a6520784720942902c0cd0215480e11f82390215480613c831f005d478603291e091a304c40b84825904a234426951ff8bba1ea28fec0210de947ee39884d3894a134a8fcc38f08bd47de228845d068d47d615791f3921e20ea8f8c073236547be04a887f90fe47b64a1883c913724dc44d51eb8e8a0ab48f4c90f122123ae47f88eaa3cf250444b51e58bca19ea8f1d1d311c9478625284d323bf02548eec8d1128220ea8edc6f50f4619ea8ecc9531159475e233849e9277252c3f68835906a24ea3fbc6810fed12e625184b8a3ab21f48e9c94111a147468e88fd505a23efa8e8c2e905ba3eca8e7c6730cf2161a8e6c26d05091fe63f987f8a39701d405f51c985e22c028e3c5e70cf5471603980790b311fde3f987f6a3871fcc23787f8a3830f0c30251bf9c9639043ee8e44a37b128c37e8501097146ee4248880a373153c2c351b78bd619ea8dac3a50dfe010414351b3863a03440a351b1a362056c0a68f58a3633c9c0aa8f36a35f1eec4044113893a205a087c10f002a044a87cc49521f146b634984bf0b0d46ae3e88814a35308dc24781bb04b5469e3db87b10de94696239875d0ff9468e484890b117d468611d8266a33f18748cec8f110f1466e34c880aa333155440b919788aa1d62414c80910161e8438986f4818f09d4025871b07820c1415040c5818e004c0624827802220a44134863927a218a8cac49b1031464e13b83ed06020b2a8c8c6ff0509221e256888690b7125c40948319062216a8c7c5db0c69463631284e6a31717ac2fd867aa3130fe48b5518781a20d9c0a351858e72460e3d083f10fa946061cb845ea2ff1a4c2c450cb895a149439a84e6a18b0e3c1fe5099a18a424c84a87dd2131431686290bd0fc2432a862c7e90fbe43128bec17903e945ee255827500b200ba8bcc5db0cf545de349867a90af250c42b51759222249e4a08926a2e737fc33d5171a2da244a8b7c71d00b21332466c8ff119945b64a1887ea2d71e843ea5169873a10ca443c6270a46139a419c833110d035611f80d4a2cf1a342a785b30b0d45662c98370907321ec3588839121921d68ac8874a2cb0b3439d8818a2c71cec165516184ee0b328afc17903dd438e34890e2a2bb05141b8515b88fa093a8acc9531201455e0d6819b005d069e0cb81a7005d455618e8370849f1a5c12751538d2618128a8c7c7229f1f3437a514d84760514134514b84ee1cf416651498bb6182a424c9371091451e40f881b1b39232e0c888cb10b324b442c4921926e24828a2c943118d450e39e82caa283002c00087010ec212e44908937119144fe48088ed92a623b289ec86b120544ee4a3890291eb242c47a48f1906a23c2899c239226544e646688ff1109439634d90e4a26f228c49e886ca2671a748995135918e250c489513389020942898c7ad08de1fea897c31d06d944b689687e30fca3f92896cfe70fce408a819cfed20521fa4819512b906e253a894c0d70eb64482893c947223711b488d512582060942891c27904f6117a890c31d0699447e0ef822aa23b11fc3be880ca1fb1fcc87e511b8fe61a243d687faa233121c87f5117a20a127a88ac8bb10d7252443551138516444623b83468303060413348a192922282887c4af096219ea2b7c56f0cf544360c287ab0c0d442e1c79109863a11dc22f5107846a1a241225105928e22ea881c47903424372880c489090e350a87fc38b07c543f634487faa1f706a411950f98476075c13350f790fa243e4a08888918320e446046d7904a243c36b50f58856028c0ed8230a1e705e401750f1847609a2877c5db0c0d251e4a48946a1db22e4875c95310e943a606b834ca1cf11dc1a450e58472041c871c47d04a120de41b8870a1c3120434e824f8472068c12750df8dd21b8411d826703b2075c3ea50dd8472093a86dc2350d06119c12250d9846e1a84245825aa1af02ec11946b58aa21612359c6b50cc21aca86ac75908ba19ea869c5550b2d) (q (ReplayFast.packedGroup 6 0x43c28d2c50b09e641ca8c8c73d09cd459639a84e682330464413513184024a7a0bfc17902fd1b2e03886caa25b12ac96551258a424c1288cc069259124ae034892aa06701ec928495385be47d24a4c72923d5250e37c92fa92831cb4933486180e2218249ec27722c924e68969032926f12ac988493380be4b6a496c06324e1242e255925a921309b48c848ff8fe64692122c2350489095e11b825684bb08dc12e48fd8d3644923ffc7f30ffd0a0e1368282851309b4144428184da0a02143c26d050d091e11a8246848708d412144b5894612d225bc4a3096d12f625184bc91f7102488c425f846e097a12dc23704b5096611b8258856309bc15842a984de0aa226ac4a509a90ab613782ac855709bc15548f98fe644c23fdc7f30ff5135e25284d68ffb1fcc3fe48c38a0a4c0a455c8c3115521ee461887a90e7230c43948679186219a458c90b1161238e4858908916f242c471486592162192429c8b710a5210e45b8842905f23fc41748d791fe235a425c8ff1095238649988e091b724cc46d485592662152451c93d114522be4a488ae905b252441648df9292237a459c953116522964a988a491ef24b449c48e9926e23a21c6c9430719211e4a1884690472504411466d91fa19b2459c8f70cd922c647d866c915f23e433644499166112244fc8b1089120b64578448871b227c1c64011905a0042415c82b0021208e4118010905f20bc008522b847248aa944c06b25114c56327920ca48b089c9224403895a100a166c277059948be13a922e850b1c0c14251fb80e247ea8dac2ed2369221e0418886a30f01f48c350e38472438a0c1c23d03050c9e13c8326859309dc16442c784ee0b1a125c2390495093611c824c84a708e412942a384ea0a8a150c27505410a7613a829c853f09d414f42c584ee0b12273c4ad09cd0e6e13d839a853709d414d426584760992131c23b04c543f623a90fc899b12ac26651638102458a967c739259d464e0409192a357125c8d5514b810a452a8b7c4ab22dd447634c911ca62701ac0388f64a62315e4266530f88b211541fe530d8bb618c2985c1cf005d4c26093802e86a318bc8c2434b8696113c1a853078ce2166a982c04d095a1c6426685fb0bd64b12981c04325b947ae16e91eaa60314ac256862508054bfe3388598a51b1c54946510b8926442a438c8710892242c45952fd80ee0bfc9404893916e224a97dc2f30e894a76170929c87d30fa422f46cb84de1c9c16e835d23d60ab436592b8a5f3153c2c451eb84de0d748f551e9a3d21d1297bc04d0a6e495a8b1c27707f2458a97ad2650e894bce13b83ef0e760b1a978c54f0b2d4a0613b9280a5df20043df52ed9002488c975c39d03214b7e25292dea4531cec1f7916a8bfb17f491444bb894612ea93ac4a30dfa49d2157c26f055d4a7613787292539499e137928906ca499a974c14b01294846040827707f24842973c72709a54b963658744a28709dc8a152e3806a082c04b52e1827a00ba96fc61309a9498e1379262a5bb128c37e84baa2870fb48a152db8e5249c296cc0cf0cf54b5e37e87230e894a0639d92809237210c48d8744a5ab246c42152d3a3da025a95ec22125794b468f98090a49b020c92645e98bd219ea967c4ad010618bc273524780da491a966c6930c0d4b2e02b84cd0bfa4b12964c26f0e5e0d943a992b9055d24ae1ad873104de1294963892b126224dc45b88d5111a214c26b82b1038e0492963c7530f05247e4a1891ea58b153c33d484d92822132961c93712554b0619a87010aca4a5294cc889070d49ce10f929890c30f7430b886124e54aee398807104de0d7495d52bf84464af602480c2a5771d4c15692b98f064ade44988b712614ad60648120a567207c36252b1866a159407352af826e0312456c953115a11222c6c6930b1909a6314826903e54ab623b83d0a4e309bc16d9270a5571b2426952a9908622dc46c84d1894a1342953c223254b012405f526d80e249b493952a384ee450a306c21701851826304866f0c1949b69368892a5431ccc8b551e789a6231e090885111a9026e463894300e2026a444d1e71111497e398807124bd4a1639b83030a724a1294fc04302ea12ec0e688c510bb250442e529d87b20aba94dc6750c614a36255805325194a6631483f103e50ed61dd83b508bd49be9378096a52f153c2cd52958ea61d82133c267242d4a4e0ba81cca49b1cd4256852924994a46373802ea51f12b438580530a3e4a362c084cc8aff15fc2b8867aa31b12b4399852923194a2e3968782a5131cb426943f780ca134a1f9c3f307ee117a165c27705954a1e39a851f250b1c3c3a8409b91a647ea04cc0990002026a941c35d0f054a061f782caa2fb08648be527f8e62478293ec4a324e949ee4358876a4f30c9422f51eda3da231a93bc03924c149d601c84baa4e709bc39882aea3271cdc8c951f584de080c1ec91f5013149c61ad82aca4cf235c93382aca4df210c936c8b711b247ea935c49d234149a62ed8638a4bf497c449526791fe2242412c825118949968e98910a4c70d74156526189461c1425d525f916e2364269525d8ca6463a92dc7a10e321bd2924c3dd24913d1e01b80331e8d496604b884191fe210292bc21d00ea030a201c73900f2139a200c40108a6100a92ac04702c24852929c70d0ea1) (ReplayFast.packedGroup 6 0x6dc8334f7d9f663efc394933f04423df47e188c306ca4d644624fa78c7648345a54fa3899e16727b9cfb71edf047c290859c9edb21ac86d4f6b80da4a727b4c3c30c053d9645988688d97047c36586f78a5a1672365cfbf023e1b2c37b8f6500da167427485211ed21bf44a48f6e8def047c18786f70b393d3629b90648def0b3c274852b0a421bdc82590530e460d7c3c39175266d1bde16787291f5a1ca416787dd0fc64cec4878911266e1d14836906b20de1bdc37c873922d61e84834842725dd1b2e187811f09d23d347b68f651ed61b2c7b74f6d9f76047c1878f4d017602e416784e926a23db4826815500d61c9c26991e323a6244499b904b0a6e4cc47b8c64b0c7e2c3a7b6cfbb09d202ec7b680690e520b3c7b983d51ee13dce39484e9055e49b44879071122214dc99b90649edb1ca416787dd1eda3dc60f98255249d3db616783d5245a49b483a4f4d859e13a429585211f463e9c7a68f6d0fba1f8c7b991851ee13e8e7d1904f0fba1f8c82b918520a93e9e3948fa71f5b3ea48334fa78e521f743f18fa71f531bf43a28911121e4cea7d3cfa720da46148354fa5a5ea134a7c6c9111ecf474c8fd4d7d8f461f52674c88b1122451446b91fb20ca4c0c7c64c018e520abc48781b792224cda08fcf4f023e01dc9929361023e01dc99281b726bd2096061804702dd06de7dd8f67264a4c7408f81b700ee464417f88251f7128760ce8182904b3eec0aa882526523ed41038fbc904b0554600861326523ef20dcc03f263d06de03b9191036e030c0268047104906de7d6807723223ea4393806b09a6235447482ff1f4a0554938411f9e9e3ecc08f93251ece4c747c791fb11b2224c398806b037209940db83d5143906e660081b9038e28761ad82b0823f047c99c8fb8836f06dc65981bb1af906de0df81bd194d047e7a78f67263a047c9a89325143a47440db4a1d823e4c74167932c837309945da411fa63a4c947b38fbb00f23ebc06280c3029200c402680470092047a0dbcce9269e4d3208fc2651f1e019c9a081b7196628840dc811f01963cb20dbc0671f7e3ecc0db81bd1e5a3edc1378acf019628729a0c06713623ecc7968fc32682032c1b2884f02414d365e18cf3037a31d2674cbc319e606fc6744faf9ece4c7403c84e70e420b3c7d7934d1f66019c7df8fc31f6e4d5637e8948a69b3eec7b39325263a01e42738721059e3ebc9aa816f01561b649a6535582aa2c2c5c281bf037a4d529b1c35b05593ebe7d68fa31f5e01a41b292e5855a223448792c312224b943c1536186064d7e061804702de0312415c82b02414d76026935b8e1e13329acc9270f0d4c7698e859ca6671ca43989072a5f70d6c97d531d80f2459427386d91f764c74999524f82aa493a98ec04d26394d5e3998750a6ab2ccc9a78b78a6a7010c9304fa59f563e943f48faca64b4c942ce53519f4601a47d48fad05ba4c429a7c49504c54c9e1ec926ca64b01e42019165264e089c9928fb4a69b13342b8859aa64f01e48b29326a6970c0c03b80c0a69309dc017534791f22cea965d2cb20be0b7482451f58d36093250ed1f5263d047e08f8a1d10554d167dc84eb1f6d20ae428882a9e57181433a8586904b3cac7d68fa91f4e1c9c035803f104a4c7a9a1c8e911914d06034826f1efa3cb47c781750076032c413533f9f7e1fa47da533da0ba41dc170904ea64f100c993533980f2459299ac55301a94c8e72c867aa63b4a5c2665319a28a12da955c5610971418e95584b89ecf3d9c03a906322ca4c628fac8231189418e8318f6780ea3d9c00b91f4a0c7418c98ccf67009a012410e92ffa5fe4c8430250639ece005c03a91f5259e086c10e932320c54c4e89a9336a34b4cdc37e804320b7244c82cd14509753d9e98e8075266a01d48d29165263a3eec1678303061641247b3905b00d24c4427590590e1e3e14266529f8c7e192c60051a5a63a01d47dd91a5043a495c05f814926324ce498982ff1ece417c94f905aa6270b3c7dd865f0d4a478e9898f6b1eca478c8fd53138b5e239448791d3262641cc8fd9050a6274cec826931325cd4cee034835b0e520ab299ccfbb09ce1c8436c865f0b36153c26686a5059e16bc47489151f6e3efc99bc6fd0e894c6603a933726323eea99bcfbb09ce1b642cd854f099a4cce7df85011f6d469698e80752666469499a51e3a3c616ba8d2cfbb234a0b3c7da82ff26594cd6061821b1f694cce96793279f7e3ef43ee8fc6a49f01a41ad82ad249e0492831d05d20c61f7482f531f8ac246f298ec075263a495c98f9322a63b01d4167931d264e0c0c8b2932ca6634c4c7b69311209d4cbe2b084b6a65b3d3c7dc8fb300d64c4296dd2db23f54c9e98e80751f764c8c10e80bf02924c9c994532b8e2a1332994cf4f1f7e3ee494fc06b0e4e4a7a993d2cf264b3efc3ef8fc6a6473ef43f48fbea63b01d498f931ca64319d42cc531fa2ca167298ecfbb00ea101c187919126314c6e2ab802ea6333efc27a8fb8a62f03a40175311a3f61cc41ad92daa60b1a4412652fb8242493c15651a5a34a41c427a9076a5b7236444982aca5970bcc16c9050a5934b2483884eb20cd4b2627f84f320c94a7e26988d511d249c62d786a50cbd499e02184ba8d8b1a2c362525b87aa07ca928c49d21e1004642c8010a3eb07c40fa91eb892a))) (q (ReplayFast.packedGroup 6 0x511e3b887670de9511609b836aa8631eb4a18544385160e441e4541b88fa03ec1258193033e027405a92012835510624b8816a83f11fca0f543981ee50e2a1fc31d026e50f624d8370a8770a2c1e4543981d600baa1bc12b01a950d61c783cca8670ae41fd543187165062a17c2a507c15066237941884bf123c35181c70f86097c1f1942d915221e2a0fc68f283d50ae38c84cca853452c2ce542789360db403e8370a4871a3c9215425872a4622a11c2bf025e0daaa10c8c1127d507e41093faa83b251c3fd541b81f6092c1a68347033e1c5c15054198762228c4a587faa82f11d4344875b0ff950560d083cca8270a2c1e554118bb618caa07c5c302e5503607d9132a817138437a54098f560f32153c2a707c1501e07d824aa80b061486e540388a60f32a00c1a907994ffe34592438cb6490a9fec07d005d4fee3ba880aa7c70c149f153f98eee03fc1a653ed89324fb29fbc63f0d654fd60c68244a7e7251c47c53f188b20d229f7c1af21b90e8e0df83e286730e8c19c53e5a7ca159a9f6c13321e14fae32d868b0d854fa632786c2a7cf1cdc16353e591c221ba9f1c04b01854f864a688e10ad14f7e07d9206a7bb015c99553db85660daa9ecc691240d4f5e384932ca7ab085c86453d38e224f46025829ea79f4ce429681df01854ce62969338a79b017c0a88090a7970824994887f013143ce03d90f2a7934cb40ab91ee82f705ec1cd53c7806e055c8f793a2a78b055c04c53c38e524f0637f8744a77f00e410792d3a5a649829b2c03926c94ef638e852f126d4eee41d890f12654ec601a93b08397014414f411990762174487883d04de4c941ec81750da60aa408c81caa7730e9414044bb89d212ea9dbc2e70e0e0eac04893b590fe0a1a3c3c0550f0d4ece384905ca763141c25d53af8e3a016483a53ad8592442c16553ab80aa1c6c1e382a0a7531bf482c53a791de18629d2c15123c14e8e37f932ca74322ec24f539f91360e1a9cec72709fa00dc9cdc6ff12354e66193845ea72f1bfc391929d26594ba6019805f25d14e5617c9142a727189c28e9190a72300cc39181591237246c04a538f8b1e4e36310867aa30b4614143538b8ab612e29c4c20f01314e1e28d89369f4b1c8c7d253858e1212e48e6855b065248529c1c70f0a6224da9c0c05920f124de0298936a6ff0cc41c3537d8e0e4cb283cc2fd20f14dee3879350a6f3165433d52638e5e498a9bbc5ad11d220fa3c3c3070e220efc15047858e5e24b2368c7850da21e1a9bac55b26e71c2425c4ce3874a338a955c70925554dc6396803302b247829b7c5510eb14db61c783fe911f2164447536b8a6a1d429b4c7350a3e494a9b3d1f305594d9682c8096a6c31cd42948750a0b3416441e535f8e6e1d429acc08120f14d4628f84cca69b1cf416451dd8e5a0194019815923ba134a9a1c05f251247768ee8092a68301dc061533f89ea1d1299ec8e90b594cce10e91caa66312e489a8744a63f01a498f532d807a0cc48e6532980860e9414352578a82012c1849256a64b01b41ec82aea63f032c0a692faa63b1c6c1505313871e124c1ff531188ee4482984c7110a5a4c0e39a8750a5ff06a487752ef83a6060a96fc2dd06b6335a96dc0750436030a965c309009601dc83c52a18e220a7a04dc7050086026a94ed16d12261d12938c69325f149b6022870909760e944678833050d496e022870920b1493e1989174a45b3e343a251e385d214148ba51898bbe060a8c2c88310b206428bac709239a44e425d50798e6e1c4483ac2cb05920a84885829ea0e71c741505071809a14cc060506f8e3a0a7a836d05911a541ae025829aa0d301e429680c08137026c25d4ceb880e10041ec8ceaa0cf416c99b5065834211e434d90dca0c7011437f8745122645148b684b9239a156c1949254a0bb011425d4fa98e523ea282bc3ed22963e3c95150558e520b8c156504d8e6201c41ae92da896f010c25b504b8e7a04dc1644fc38eee1e527d5c179261243227d3c02f03c2051a7c7c2b3028a07ca7bed313037117a62f985e8839705d40ff81ca9ee701bc96f4f6f8e7646222d7c64b0b5d239601f856111c93d3e35788af120523962d688e711ca45148e990629e9b01ac944835f118d33a639d82c898030c9437a46f786e21164191802f0306049633a859a824704940038122823f3e8c08f41b78cf2166208fc1b7023e16720dbc1b70dee3ee24a0c1d1005d047e4a0811e978f06e42b08f4c8def047c2968fbe836f06dc3a0933f0fba4bf47e346cb8c7e2f1a0dbcf4f1f663eec0aa8c01036e047c27486f70a723edc03591fb11b2224c398835b05620f5446a88510d96048400188d3228a49847c783dd20951b2e365812498033ecc08f8fc30ded25062958fbc8def047c2748f6f23a23efc394933b121e244499b8fb68d97095492d82b0836f3ecc08f81b7044e0884365852d0a724bfa365c1b7044e3ef47be8f72836f047c36586f700d213a49659311259601a47dd8155016e13a47d38941036e3004259852b04464ccc8398ce926c530066008faa9f4f2d2431f8fa6a0973f1c9508fc49f8714b47dc4faf8abe46f2600d077267a41741ec8c009f5b46f47a6d3430b5925064a0852b1e992506838852120cd06de274821d043641dc827933d0e5201a483c894106ca41c41568521121e) (q (ReplayFast.packedGroup 6 0x55c5498e6b05921cf439b8e891d1e019427e86f905ea4e446648b3d0ba63a2a549c35d05b633124a1c055009608fc11e917b00620b3c54983351bba36b47068157128639ac444c35d0e5e018c1c388890559250e167823f047a45ec17c82fd1cf63a3c10487231bfa250c96a93c49bfb115c22d84e909fa143c2888e891d163a348a591910e7a221c31283fe9bbb159438092c11b73248c46684bc95270b3c3a9804b1b422a2c6e782fd1bb61c8ca824a8b86ba1cbc0318a3ba5720ab2070c45108ba0d3433c823d08ae19cc11f80e104ea09f48bd951d005e162c2568a3b15260cd4a858ddf1ba637546e7950906da0d746ed83090e9e36842788a8a952712b433986790b16117411c84571bba3b0c7488ea11b720db473a835d1526038c4ee4db98e5a00fc16782fb05fa36e475e815709e229be0328a6b812a4b5499b4a3b9c8e114422e834d0ce619e411f823d01c245ec2c58a6f04ea00bc13e84572a160db49a4952481c3114422e834d047a115c11f95232a0e29bc6fe837106da09dc01784ab01c2546c51d94ff1bb61e3c6f24a3b8956159471a40e1aa0e08e44eb84ab1bba397c74880dd01c215844b68a6b1d5a3af40b28a3b05ce36e26fed50714de08f411f823b14b654949a48ec31cbe0d741af803d1cea37f413b8147005e05243728a6b05923af41678a3aa693296c5378679047a08fc2b1952f2a563abc2cb835d095a4d24737552f8cf208f411f952704ee00bca96c4ad0b3d54ae11f823b2a53170c0a3552594b608f411f823b1bba377c1ae835f1b9e371413b8147005e12ac2e1951aaa0f54a4a838ddcaa47114422e834d0cf208f422b8673047e16242c584ab005e09dc1b695252a4e296ca9495231bb954a619883351cbd549ea93835f06b639daa93c6790ce619dc6f7835d22e5549611f823b0b6e051aa91cdcf1b8a37341ad95218666296aa8ec23d047e5472a8fd1f30129547614f82750dba00ba538c48b093d29be11e823f14de29c4017551baa36158c2af8dd2aa37375c2b28e8aaa33545429c9517aa2e0b441738da8aa2f394c16d8da6aa2b545417482dd1ca5545672e82d11ce5544e290851f062154460b28146aa1f1c9c8f04a3b89563a443848331007e12b47508a3b060636e4278950e94d725b42568ea109563a4427782e9121229ac51d8885017221046dc806501294a7694e8908aa1f01949e4550b8dba12b425582392a160cd453889d70aca158c06e8e8b1cae3a244b6829f05f60bf46d68e8f09fa54362e98a6aaa17374c6ea8dcd0e020a7c16782fb05fa36846ed80390a121c9c83354ff88a211741a68ddd0e8208f411f8ddf0f2a542413b94ff005e0b3c17486dd053e3732a84cddf1bba1be4228845d069a08f422b823f1b9e0db41ae8a5b0666373413a917b005e374c2568dd500e213bc4a44a5b847a08fc52d8a57005d53fe39186f9047a08fc13b802f095612b46e98dd509de1d1448891d307ee53fca83c3331b990fde13b823d047e0fdc16782f51b42012c01786dd053d0fde11f823d22f6374c39182772a0a00bc25686dd1baa0a7c27782fb07ee3682a82c23f047a45ec6e9804b00aa36846e385092349540e04b93cd00ca3714a80c5931ba953fe2568dd509de16ec53551af8d2a11ec8d753af8e7a02149d7429d87820a72a7ec0e3048d53ee159842b062953e60d4842d045d53de3b2876f0de953d638a87130c0553ce34091170ff953c624383df093e53be45488bca9db09e413b836aa9d71a5c069867aa9d31a0c9fa54e7a266013ca2754e583c607a401754e38bb619443025497878e525aa70c32306e1537e25584af0b0953763b687630de91ece3d987b90de9536e24a81eb2341536624a81d704c5535e0ec8264a9ab07648d054d3892a079c13154d18ee6162aa67c683297946de240869d0ee616d42a7880d236e1612a66c683297a44f435754cba27a1ac2a64c10304a5531e33a8634a98b0974a61c8750d5d5306329949ea97f16d494b54bd88e2036c12350b5a14e3c8427890b49e0b13ac2818f04a9770acc1b754b98262138c2ce54b785721002a5ac77f0f2952ce04f8170a9631204404545b8d0a4f84a2d54598d3a5162a27c69d289d52be22794a6a95b03f4a5454ab816a05caa4bc71b05450dce34e949686df0dcc22a836ea953068c915547388f251caa53c13706e152963b98584a947207c91d54a18fa251da6afc41d0826357aa4fc1a30c094c3e159930f06d952760ee8230a937125c3ea54998d22440aa4bc1a1289f120486e468f8d1e513aa4ac0fd0499524e40f923ca9231eb4a2d8945129622b44518444a91f0e2c12f548d8e760b1aa45c68111f152260c994878bc6060aa42c4e31f09520e2d986c0a90320d43f5547f80fa0b12a3ed2a30b3951ee967919107f951e62e09314a8ef077c1ff54758aae0352a39c1a1049550260c29408a8e30f0c3df417b8f4a05eaa37c68b256551b641688a707bd51ae348923c8b93172434692b2a7d31a2c9f454698ad219a435554678b6e05baa32c44f0896518e159836ca8c30e2c20683aea8bf1894273545da59e1672a2dc75d0d0a1ffaa2cc481101523fe34288fea8af153c2c254558b8605c2222c44506560ebaa29c5c3026e166aa28c0b5085a08caa27c821247950de2ab9436a89b06a4114544b857e4872a24c7c90f9e) (ReplayFast.packedGroup 6 0x1e7649188cd09711b5e39684a5066a1d4c39b8a931caa39ec38887012582159437a891d14da1e7436b4a938e6e116c33b919325022a4c388829d8dea0a743d44a93899e19dc31c8e571c3639942b286171a55227600c801b08b619dc02c80571b9a397472a8e070e6e1c3c9408a610dea1ea4929936909d214c472c91dd1f751d861fb82cf08ba115c1bd836d0ce619e433b90d501c2006400d845b0ec222742598a9305d20b946da8dab0e6e1c3c94086f50f52494c9b485310b2d22763b08da1066a114422e834d08ae0dec1b88e490ea60d4c33c86730b1636b49608565123a249c09b8b5725163a823b0c45d08ae0dec1b8813701c2012ca8386730cf201342c5845108ba0d3422b837b06da0fdc72482390cee1d845498dd305d20b947478e7b25fa464c9228e971c3e3a3431a8615186e34ac06e8b588ec3117422b837b01c2012ca8386730cf201342c580490ea60fdc1b68353006211441a686770ec237349608565123a2d5c493815b0f063eec396915926451d8616786730cee0ba417287610aca546c6ed8dd10a7e1cdc92992450c0d1d8638087531b721d821fbc45d06f60d4c070803108a20d341fb889d19922a4c1998703239a21f4440892712423b0c6dd804d1d253b0e549870306660d4c22e84570ea61e0c3b0872d1d420134a8d91591d113a8622e84571b4236bc0ad91591b653326228845d069a0d4c44e845706e2332475087531d8636840ad92c11b6624748ac8927251636ba761c04b1c513a866dd804b1cc1332638080310666473443e8881110a249c49088cd1d4233246ef4ea18e0212cc3a9878325821d8439695012a352276018889d1d423684026804b1ba6541c6e68701070e4734756d16d11313a8619a83871132247c8b692c1050a2a4e5498059009a369a549cdad0096395a44ec6790ce6377c6dd8335009a162c7498565199602ac5ab43f788ba115c1bd836d06e20d4c070803107ee541c5498703239a21f4440892711360e1c22e845706a605740ab8dd71bbe45643a987830e5a37521fbc45d08ae0dec1b6837106a60384228834d0cf208f4339823f22f6162c1fb815d02ae375c6ef8ead22b21d4c6ea872d00ca1e0c26988d7125d0fde02a823f047a45ec1a9803104763a8476183f71d5a0cd41c38899113a247c42092c1012238340fd81fd0412387c73d914187da492a756cdd309e23ab21fbc23f047a45ec04a883d107620fc8a291d311360e1c19a8dd31b8e1c049d89261097237646f0951b07ee376c17e87370a76494a761cddf1d260cd42b28ccb05220acc17c8d151a3a10347414ea1847e08f48bd80071d423b0c04c883d107e4514423889b2282377c9588e92a28301840329141070e0cd46e98dc71baa1c049d8873d09723764443951a9d870184032823f047a45ec11d81fb1d8645040f881ef25260fb470782091cf94a4e0309141272a4a4c3138209041e384a8a0c7531b92450470f52938ea6374473d9141866a15948a04ec380c2019470b8ea31c4e08249ca8e829d4301940038ead1d423a4c75185031d7b164c7574ead9ba6375428185931bad3a8619a83871132247c42392c101ce3a4674485932a352a4e01886790ce619dca838dcd1cc2055c1c38899113a247c42388412582395c02b8e0714c20244003806501ce4c8c2b185931f75298611e823b03f608240fe8e551c36250e1f681ee86f7250c1bd8e288e574b5404a437b86f6250c39582cf2a2e0b9c17482c90e6e36d2395c37b1b4a1cac4a18e490ea6541c3818285110224843b085631136397c960823f0476055c1c3835d1c562984a8d95291be52986a8380e10032006c228845d069a19e402b8a610b2e1cf48a582c90e7a384433986790cee4354228845708b61e54180870f0e9e459473f83c90dea0e9410487cb28ee2f3a530c23f047654a46f549258d425312395c37b08a211741a680e112863924a8386730cf219dc86a80311b9a368438182e7239a21f448789250e56373c03192628e571d4c6e6870300620b9c8e6888112421d848b68913110a210443e885d04da006400d8a931bb61cdc18091611ba229846e9951b09461cac36b879d0e9a1bd2395c72b0e5a378c6ea918d0b2637646e2820f279929866e88dcd04da006400d845108b6015c3878dc707921bd41d2879d14c21b5c39587c91bc52a4e391874509d2142427e85111ba637546ec8057272646448a58dc71b92183c1ea806103fa4a4a492c45108ba0d3411f823b152633146e7835f0592371439b8ddd028d0dee6e586730cf20384026858b08a211741a689431c921d4ca83823f04760dec4928703050a2204490889b25821d84a8d8e5f2a2237ca72fc35f029a0e1a492c04d047e08ec72b85651a12332c1af80ab028e37b21bdc04d059e249472b85651a120d741bd8e531cbe2d5a492c2cf009a0ba416889250aca3a3c5458e6a924b0b4438182cf00921d4c01882391a1230d43b0837b124a2d5c41980a91cbe0a245ea818d1c1139d60c3882e9993159425e494392863922545c7370591250e3398679047e08f48bd858b01c2012c018845108ba0d343a98943199236845458dcf05921c8439b8ddb05ea5412545c2db1515332619a8cc90aca1c049608d091996248c1ae837b119a2d5c25c8e5f1b52140c2e18e6e9cbf0b2439b8ddd8b861e52664c3351b5a)))) (q (q (ReplayFast.packedGroup 6 0x15dc9ee85931b8e17d49768dc51bc2017c9db81fb03fa540252ac7d71c92164c17a8dab14aa396c52c8df89b57395c52c8df294ab164c17a845108b614bc2bb80570bea0f4452a8e071bce296619893a31d5a397a52ac45d08ae164c1b8815700660bd411c8a55066237b4065805f06be2a440718d3b14b206345e34a918b862c6a52cc0e303122a34548882694ab055c01982f51b56211c8b68dbd1bda032c02f835f01ca295452c8d030312209a6d5c157006620f444c8cc91cbe0e1c6f493932a4d1f5e0ab803305ea19e4339867726463a247518e9d06624e8c29780571102221470785f511362104752838719921f5c1a9835d1c423a9c9088e6c9b5303843c68dc298b70fdc22e823d08ae08fc8bd8c5b1b4236ec6d684ef1b5e164c6d18371029a0d7c6d582cf05ba4d346d44dab847e08f413a84ad005e08e42e185b5167e2c6c5b2828d19e3038c5a74c5b847e08f48bd845d08ae0bd428484fd1ba63a4c74481570e46164c1b88df30196017c1af85c325f62cfc73582f91bf92f1e41e8090978b3ae496b8e8c94df4b5c37e905a8d9f477ca824523a6be387a1fbcda505ea0fdc291872b1b5600cc3678a6f2a1e0bd433c86730cee51c25ccce89273a395a537c0330e560bd43a08679047a19cc11f917b0b0e151c537950f1d1129be0198b991d361c9c5374b9984ea08f411c823f037215847be88cf159a33c462d8727108600bc14893c500aa35a40c68e0e8d9f36941fb85231b5608f43398677047e12b43678b991cb609d48bd802f00aa18125ccc2f5272e3ae2367c3f71b4a148c6d58db51c521d0429180e11b4a0fdc6d587990e5636d4256803305ea19e411e82390ce608fc13a917b005e161c02a8bc71d2638343918e270e8a1b3436786fb1d2a20049d48bc51c3e07f40308cc902ea20f441d8827121e2e649318e971cd52f1638b8291051a1efc374877e97332f1406c8b989d2f08fc11e917b1b4a1cac17a947b1d2e1f7c73d82f902e619745a2547b8c4a19748c853a9847a115c22d823b26be087c31381f90cba51ea713c033122624648a28841278a33240fd935f1c4d2f1e256803305ea2f1c4898919228a21049d481b9278a33240fd935f1c452f1e96b8bc71d5d4ea611e823f04ea45ec01780551c2206e47064e27847a08fc70d8e2322f606e470f4db585ea4e8c9e39397110a018442093c503f64d7c7134dab8e560bd46ec8db52752373437f80371b56210448c87450e46377a6d5cdab012a07ec0309500a7530bd46da84ad047a08fc13a917b005e374c01880551b8e4ea46d58cc903f654069af8dc8a753210448c92d71bbd36d611e823f1baa4ea4393806522f6374c01c8a6a8e5705740ab8dd68a473694291872b02ae372a395c2f50cf219cc33b872b275236d4a38d323272e3a8a6dac0331b694ea66e68dd5273b01949ce472b85ea08f411f917b2752374c6ef8dd500724b5c032872aa75308fc11e917b05ea51c47498ea30e4e4ea2a38c033047e08f48bd82f50e464ea48f08e88a75300cc833c6fd20cd148e6d282f507ee39042e185930a461174228845708b60dc49768b4516c6549c39e91612322221c31283ff05f20d1c1ba8b54a5db05440ab8dc4a3cf19e42cb4e6580e22522701c0cb029a3d326e0c06b23cd36f617493a28b5f189491443f7847a08fc2d783f71b4236b48bd8da705d24e5c6dd4943806608f411d93c5012a07ec107820500c6395470d89431ca536aea81927487ef0bd431d80e1047a08fc3f487e30fba36ac8bd8dbd07ee378473193971d8936f617a8de31cca4e5c76343f7847e08f48bd82f50c0236f47438de51cce380c1fb93a29b7b18043d0823f047a45ec38a82f508a2116c40087bf07921e346de8dc124ea380e11e823b03f608141058e0307e207ba93ac099278a05746eb4dc18e4619e43398677107a210442b89190e8a1bfc6e68fbb1c0e00cc9b8820b25da4c8c0ba87391c3618bc8c14dbd85ea377c7308e172746082c1fb4dab8ce619dc73d8e951d3249d474b45af8c76038425987e90fc61f746d582f50b5d36ae33986771b5636f46e18dc124eb1c4c3d0880128e218122d7d275228a244c99b93a924ea451448992d7119223a43938ea32a0205742d78098a75300e49d4550580ca1352a80ceaf0b26377c9748dfea9ff16f40b954778ce619dc9c8c605047a08e433986771ed206ca9b4c71526314d7e11e823b0c4e07c29a4c295068d486e11e823f0dde486a297c7150a5e4c662bb84cca573019417592b8a5fb0b7c95cc20f012d4ac633c87350b2d4a4e370877ea517025498c883ca3bb224446b84d69d871c3c29a935e9d4321fc0484e9187ee0a126dcc15b0ac22d5a6dac2f52a1d03860708e46999301840fe809095270134024860494db032c0a680e6923b17d41e8489d9c7213bc72247618ce619dc30246d780ca1be417a84fd0e4e246a1fbc88510824f121bdc4b9053b47b404a40e181c2006400d845108ba0d3433c84570ce6116c33b90d506f60db41fb82cf0ec20b9c17a82f1113a1b5c7308ebf053a3a0a44ec45b0cee37346ed8dd1053b1c4439b928105391b5e339867901c219dc86a845d08ae0dec1b683f7059e1d8417382f505e222742c583710062006400d8451069a055c36b891d0aca3a4248ec335026e2d5a36bc6d71d1e1c04960856509e2) (q (ReplayFast.packedGroup 6 0xb747154e5d85b60bd47394e559b7a388675683869c370bc47344e1989ee4dc26fcc78b0b2d37961ae929924c5004600881909baf37346e5814d02ae37ac0398da494c301143848a6127ad332e6eb8ccb09de141474e4dd79d123a3c27c8e8c9997332c74f4dd38dbe00ba6e6c0e107ee1e347274db980d24bea6d5c715009a14cc98c489d913a38d2665c4ed1d6d298689c84b8930300bc256859887ef0fdc4c0827718b6298466582cf05fe0bec6d58db91b9a376c6ef8dd3008a1bfc280905b25ad36e61fb898104ee316c5308ccb059e0bfc17d8dab08a211741a386790ce6161c2cb815b05f609dc62d8679047a08e411f823b095a00bc05580b31706166c0a383531c4236e42808df89b57375c7458eaf1d5639fc7dd93970a0a13bc7548e9b26021f7c7594ccb94c219e433983f7130209dc62d858708ba08f42288239047e36ac6f28dd71d56479c256934d005e0d4c02583471f760ba46de8c271996220406e939e9bcb0fdc4c082770cf208f411f8de5009638626f2c3f7130229846d586790ce609dc62d858708ba114422b83471c3601248f3934d06a60dc46f2815b1c4204dc6dc4e219d1e395c72a8e211d5a36f26f2cddb1ba614046f24e559d1e0ba472b4e1b8cf208f411f8e19805e371625685969b570ca47098dc51b55384e025951c9b8b09dc62d8a491b8a1404705cddb1bf30cc472e4dc584ee316c524823d047e23a46e284ad005e00c40248de502b60cc42b08fad1cb937966e68ddb1bbe371c1748dc98e464692530c67907ee2604070870b06061cdc53085969b57375c1988fba949329246e940078ac2001a52dce2905ca38ba4c0c3f701c211742288457047e08ec4c083471866370c1b691e7028e296c16795150e164ac4530c52d0ea1296e0a48a5b14c2372a52dcdab14b5371633c86730cee375419893229b8738ac1ae8e489b6b37ec1ad8e729b5b394c1ad8dec9b572d3c0558cc498b708f411f84ab009a00ba619c6790b352e0e5c18b1f01c62d52530c3311c5129261988e56930338f411f823d22f619e4339858704ea0fdc025802f14c2372c11f823d04ea012c017917b1c6a056c33986770ac213ac4c08acd0172292471582dd05b2391471785410f0e1812530c4ad1c71295613a804b005d250e22e8457047e08ec1b6814691d3133c8f348e79d424ee22d6c2db24fd001e275803f0b5a23944738007108e039a22dc42d06190fde6da91e707ee116c722472b8a0637e452a445b98b6116c18092811c15116e070878911d2116c6da8dc31d32140c75a44b7896e3a342818ea8896f141c2868e8a88b723a411f823d095a316c13b802f1b6a038422d85290e561e246f28e871d760bc41079275107a36b48a28eb51d32399c2b08055096e3862395ce9701c1116e0708e971b6a19e42cd8c5b0e56116c17e8eb905e238ba22dcdb518b64644474845d08a20d1c6d5845b249a372c4a18a611b8a39ec1078e8c94c339541078e5a928749d441e916d1c6a2954714445b8e5619e42cd845b1b960cc44a1445b88ae116c5aa813722961f441ff49439b561cac7dd8e551c36395c101856126ee49d2474c0e10e1608fc11e84ad18b609dc0178db508ba114411c845b22f6147c02b834723223a5c3958dc91c463a946d583c91c164b3c1178f4718660cc47dd8e5b1286381c41f8a6111d22e8c07185ac9c17115c40c4c33847230cc6898bd3031a384c1078e0a9e8f114422d83c91b9a371c6e88209074a2fb275cd34d1d6304dc5a24ea58cee0c048a18e81a6ae18d2711c4571bc7463440c4dc99b6a038462d845108ba08fc11e917b068e3a5c395851f2322183c2568277005e015c018873d1c46375c6e68dc70a1a0b9c6ec918d249a378c6e4806102ea07f466493b71076378442e9253039a0c041ed8dd09c4719e428f859b232208fc11e84ad04ee00bc02b917b0062114422d8e811f7638441988eb11d52082c7119193079239fc1d28b51179e04dc0ef914a9c470b9c7118cc9107a45b49dc8ea5250d3ac6173873d249a388c03081fd19924edc41e8eb122da494c9dc8ea5860239fa740c51f232208fc11e84ad04ee00bc02b917b08a2116c2868ea522964d3418083c91d72396c7098e81066208241d28bcf03be08ba75cc45708b6463492683fe9d4b04dc11f823d095a09dc017805722f61cf475283311d4f1e247334ea58e161e247528b3d05ce4dac72d4ea588a2116c18082b307922d4c5a884091d0d3a5e3c48dc29c4f02548f9926298b736d433c845d08ae08fc11d836d18b6166a710d37f1cad37f603192d124c537e689c92aa9bd305a459f4dc580660b9c9274dbb847a08e402a83bf044a06ca6dac3f71c8a1e2c0704db3806600e46e94daf8e5a47826d6c83d22da295474c4dab85ce0bc472a4da98cf2167a6d3d1bb01cd368e87b926294b300dc0198dcc94ab0b9c9eb43f787ee08f411f8a5514b245ec6d0cda10a12143c7454da19b6614046d64a5994aa0fdc11f823b14b236846dd8da71b660cc417493a302b6220444d8e5f070e368c1a98c5b82e6051a52cc23d047e144417a85090a1e13f43958e8b1d52375c7a38eaf1f763a6c255833127462204442889b10820e1c1ae8e6f04ee4e4c0178e2300ae33247084a5587ee13a4070845d08a2316c1a38da90a22142427e8a551bb237346e98dd5006e) (ReplayFast.packedGroup 6 0x450470f4ddf82ba04746e5804f0026376c3eb83f71bbe025404c806300c207ec7048e1d26be082c7384ddf823a372c028805307ee210448c8ddf1bf6210448c83f71b7537ee1fb884112324f0a6efce571ca61bf439487449b97376c3eb84ad023a0fdc723823d047e3ad46ef855b0b0205746fd8e07012a20f441d9145121e46f472b8e6b04ea24cc017807f1b95381e11e823f00ba018c01782751ca537ee08e8ddb1bbe05743eb84ad1d6a0fdc6fd8e470b02156c1fb883d1082451448c91bd278639aa6efc7d7095a3ad46ed811d07ee08e411f811124060ca40a48ddf121222144208dfb812a37b60318e2a9bbf480c0a48e47047e08e40888343065212b475a83f71ca6018c6f28e609bb71f5c256811d0112391c11c823f006200e401b80351d6a36a42c0928d022214741a18e5b1cc6381a6d4ce571c1a1c5c3b0834305460efc18a4c338b0238d2537d14525b91f5e08e87d702920fdc723823902ba29bc032872718663abc2be8df9021e00c402883291cc224248ea84d298671c9c1fb8e47047230cc5cc9203021e00c402980510652395c37f929c98671c9c03283f7212e4b5a537c3f71c8e08e47518e9b0afa37e47d6810f0062014474483291cb24b5c8b889088faf04741fb8c3304ee1f5c6ed8ea30e4629bc1fb8e47047a08fc74484ab00a600bc6d4805d2735376e1fb950e9b9f0ca40884b998afa160474547d784ee0fdc723823d047e00040188003007200dc01a8dcf1b523d346e5807d005e12ac5cc8e0d0686525c3eb8e949b5319e411c86730cee08fc9918da91d11373e11c823f1d2636a47304dcb847208fc6f98ded1b5316041a18110986730cc724872900c60fdc1ae92e49867047404483f71c8e39b473b8065273a394c38b87610686014418a82a3078239e43ebc6fb1f4904761fb8e471b9a375c009805d023a30cc03e807b0fae36a46e58dcf1cda387473b80330e4e4dc404a8e6f107621048e989191ee636ec2978e709b970fdc6e68c3300fa391c08e87d71b52372c6d98033006a37546ef8dc71cca1bec3008de09b97373402e8dd707ee025441d890f20aa0d741fb87291bae47847514da99b9a01746eb8ddb1ce63afc0198e268faf373400987d71b9636a474f4dcb89fa143c74d84e90a1237a474447d79b9a004c3eb84fd1b5336a427b8eaa8faf3a7c6ea850f0a1214443eb8e9a9b5313f427d84f11d6e14bc7474c33823a36a2524cded251239823c2c7d10c7104766e6807f186602246e68085023a0c4422b807f08ba0dac02e801307ee391c66587851ce6394c6e78a491cd5332e28d93688f0b373402e87851d7e39846ef8e93149314249e3478594b247dc6e6805d1bae498c4488841012a38541b28cc514921424705411d9b9a01fc042808300ba375c0448e4719960c547098db507ee04743c28dff1bf637bc9aa8df28f0b372c41d8841121e24646dd89330f0a3afa6ddce731cee4b5c7354db58a3637a208ec3f71c8e13a46f48db31c2a04742848e7f1cd6387c6dd89331c1a22444208cc8823b38546d98ddb1c4a39cc6da8e8f0196141c08e4e159bf614246f94e139c26373208ec11d1d6e20ec6dd8cc91c29384e03f8c329b974ba46e54de98aee45ba665cdcd00fe02141fb952708ae373403f845d010a0dac6eb80891bd10fde72382cf07ee399c72e8e130ec2373404282cf07ee399c70987611b9a397403e8da887ef0b3c74b87611b9a0fdc6d28ccb1c3601f40428da899970b3c74b87611995386e16d8e1a8ec301443b04e9787ee3a5c1738ea69cc718043f18e629d031f442024e6787ee3692709ce2905de391252dc1df0459260610b80bc8ec31c5c1a1829e87ef1d84715807707ee0b3c6e68e1314b51d861fb82d91c5d0fde16783f7044e46943b09281130246fa6fcc57d24052606113821b0cee4a0431a8679267237e23b0c3f70436089c16786770ec2399c385852d1d024ce23b0ce67234a1d848e282cf237626028e2c1611b9926064c080c0a37714fc8f3476187ee089c11081b71b561d828d2c07300f236a2709c3431c250fde1fb8c5b802626060238dcc87ef46948e28c5b2376469416780c3017a0fdc0b089812a2a1504a3b49818cf208f411f82771301316e8dd91a5059e47140618c5b04ee54628e2c679238946ee8d282cf0cf21c5c14f8343238a37328d2d1a502ce373403b878b1ccd46966d582cf0ce619dc062853d2721461638383ab230944e6183936085530b6c1ad820307b24f348f982a89f5b014c2bc92029e8f11742288239047e042c087805106913b0627884d29d77013c0844eb982ce011c0604eb5847a08fc13b8085005d3ace38480451d5b47bc8e64ea58cf208e4339823f021e042402985849d431c449b04deb85aa025252ac23d047e295208ec26f109a243c15682a9023a1b4c0e0882294d736845358e8a999737ac6654e999d5e498c7374e878d1211d43fe4e01a1da127a6f5cdcd00fe19e42cb845d08ae373403e836d00e6369403f878b1cba37ac2dd8dc319ad37ae6e680131c8a142428884fd1d1214bc74e4ccb88ba115c619878b0f1a0dc42dd8deb1c02170c6e68dd7199636947438ec0999736ac03c80c5044e332a743c2f5167e0d7c7644deb88ba115c1b88deb1b96392472292df1c0638ac7348e389cff14242888e8c9cd302149a64e679c8a))) (q (q (ReplayFast.packedGroup 6 0x404077802f056a0c34039836e9c27383c37a83932211384607d94729c1f0adc8974e0d893a04d440c945d04c9382e0dd90d89c131a7c34186ae9c0f467c12d4dff88aa37ee22583489bf311e41274011819600ec0084df78d4606f412d4df5826a43c26f9c49327b537c60eb849507f537be22c844d1bdb0a2c1a44de786da0dc406693fc9bc711dc9f883ca9bc31a241234ddb88aa112c3bb834c9bb3153c2d985889bab01f49094dbb9b76166a6e8c69b240d373e3be919a9b9720e412e4dc98b6a4be26e3c0dd048d36ee90b807f0b2d36ce24d88129b5b01441a182a287cf0be494043e587ce10fc1f242cd859a46826d4c06320a936862938eb886831c5c1a0829e98674ce42968a6b26b92f16387851f26a202148b28a6b8d26153c8bc4a5994b20bd416d8f7694b33b3c16e8ed09493193432586451b251f5e11e823f0fad0a1e1d5828692871ce4a2f492da3d20ab225bc07b03f10a7637e8505129100c60188da5053a12dc474c073238912de72391a518b619e46e684b70b3516be71a8e4109da38e214ec29d234a373214ecc5b053a391a291c0bf0182089c18744b782ce37e21fbc0450e12473214ec239047e04243bb810a806300c414e91e6806319e40188dcd00fe0fda08ec07f128500c601884e91c8e4a3408e84570a46164c03f8de3096d148e33c83f78b360a76723878b023900c6723811d0f1600c42d78e38806323a4018811d07ee391c2568eb5251e29642918943029237b471a84ad1d6a08fc11e802f04ea0a7401c80951076243c9318a48853b0a747354523895a00c475a852300c6017c6f74523895a00c475a823f047a2964017827511d20474723928f07ee24b214ec239047e394c14e85231d652966474811d1c8e4a3c25680311d6a0fdc11c823f00ba020c03f8a6b125a1d841a183070222156c52c80392515296670f8e6b1d2639ec3978952925b29ac524892d1d163a6401c951e949308e411f8e611d2600dc7598095065220f4088914526e924b611c823f125a0ca4088855b053a498c99e888c853b394c7358037053a4dca496cde51ca63acc73548e98cf23734474807f0b3523a61fb85af1b9a375c02e8dd50066025441d890f036e01f473692631d4516be08e88e90b5e00cc01a8dc71b6617dc6ec8a590f0e374430087e71bc123a62d780371c52391c01885af007208e411f8343186604422d7c065006204741fb8e47047208fc49688e90b5e15f46fc8163022205241948343012a20ec8e98a491d6637cc9448e9297330bf43b04a6b82ba376a499c02323f924b61fb8dd71c8e04748f0872d0f123b222d7c53126d1148e2ad8dce8063004c6e68051009e014c018811d07ee391c22e84570a4616bc39b892d12660dc4164830114d601945cc8bc50412368404b8a911076474c5244da19d2637cc0a89342978b004c6e6804f0062385c6e58dae97333a0c6f8872d27492a4633b820924b22212535ce891c1e39646fa8e7d0e1205449e549338472004c6e680530a46391c08e892d126619e42cb857d021e0ca4028803107ee38a48ba8e34926719e40b185968b5f24cc29183f7002637340298e6b1cda13c40188e770b5e1cb49d28dee9267148c723811d07ee24b41528031002616bc4998df5209a37fa499c06302a2025441d890f23a6498c8fd8ea2925b004c6e680530f1624b427885031d3524b674484f71d1516be22e845706da373411f823b23ce058c0a34523823a148c2d748878e124f2a33bc709265116be33b867300263734029804f0c09148e0098e22823b02241fb8e4708ba08e422b811d0b5e13a49468e4509fa143c2848da11cfe2e64744892d002600c402780511c1a395c749859306e21bfc6f9805f02a20d7c5488523012237f441e883b1cd645b442e873d2322452c14388870c1e0f540c481cd1c3d148e0fd81fd0a4524b625683f71c8e08e411f8eb51bf20444735816306520d0c3948df31cae24b401b90f712111f5e13a8051005d16be2d78e448e4b45149c581108b5f04740448e47047208fc3eb84ad0b5e1c940188039006e00d475a8b991b5204446d683431f751c9608e87d70b5e1c9425683f712663ad4029804f00a23a2c6fd81510b2637ca499c11d0fae16bc392893307ee391c11e823f14d645ec6d68fbb1d5e39bc37f8dc894d739ac53580631be605445e280949b5b1c549c34bc5aa4e36ea499ce4717320fdc009805d010a01fc90189330292332c04a8e6b277637ca392c5af0fae04741fb8e47047208fc2598bc50e4a004c02e807f126615f46fc811102920ca41a180951d6636b46dd49339cde37dc0a8951f12651c965e286fd096616bc3eb811d07ee29aca93872500be36ec6efc151012936ee41d8841121e246482a8dba8e4b37bc3928dc980c62522535c089022a250c392814902c61c8c737806314d52f162d787d7095a047475a804f178a05446e48e110b26379a6e4c3f702a237243924ddb82a237da6e5c1511bcd2f161fb87d70dfa16bc82c86fd20b6025402f92d70e4b19e433986771d7a45ca2d7c7d7023a0fdc6ed8dcb00a6013c0288ddf02ba37ec37e905b25ae4cdc7308e170e4a4f2c7638e8307de16bc46788431066026414381fb22d116be96b926111863b142d78bc49bf708ec72b8e0d0dfe3a4c3918745122624648b68841236a02646648e7b03f6) (ReplayFast.packedGroup 6 0xe4c3ea536b88264daaa3dc42508262feaa3bc41319d9517e93b8de11bae517c92c9342a8e3075c70e545fa32a1f446eb8469229a51761c18c891a622f64a24c48b084a38046fb52598e9e4962a0dc7bd24fd50563a58794a8271d2c93f521988f248626ebc38f09360c74884912f0ce600c46eb8277232a1d6c7a385bb1efa537c9b7927ea813108c2128bc8a7fb126c53a8a791a5a4eeca7b8c0126dd4fd6244848b192d4fc60d483cea7df484449e93df80fa09929eec28b061e0c5c053893ca7b724f403e90f0a7ab125c40c53d3837e0842600c459089e117460053cb88b2113c1e54139827200ba9e4c29301760c5a9e3c195005d4f16257952c8f530e4c3d453c387960f3402a829ea77729d453c86f490cb219445f53b99a4210445ec53b78d0a1a2463153a9893605148aa53a58aaa1d62988c31d08ee44bc1b89311069209dc066807d1e8e0a2c14a907522121b949d1c391005d4e6e23b910922460e4c37a50978d2612fc84b8602a6ff11cc344905922561ff293bcde124ee4e6c9bf9374a7431a6c129537f8eb6101c73b9343084e10b48a6846926ee127c45c88bb21d6251c3fe86610d124dfc62c539f8f560f4294cc1a9253149fe3e7927ea737378493b939aa73b1a4c2c2539b8b761e543a79342a72f19d42cb539386da4d7c1b853918e721f523d1d1950cf61ce43d1862b0fa93a9633986791d4a16229c5c49b0f9e1f24600535da1ba4d749034c01a246300422f537f975246a461153778916121c656537586fa4dce1c18d0ca67f122499f5371854a0f929b5ce7707064da62348d211a5a121c9a693a0a6c701f4940535f80fa0b2a9aec04f02194d6690390dd009e48529a1c38526854d364a3886b11fe371c61c53438706333a97dc497289220628bed17d07a1219e10987ed10ce24fa93bd2fb24ed4bf60d48434a5f71ddc3b887670eb6101c2dd8dc525fa166c2ce867509b64d0c97d848508a611a4407849f1176251c3fc87fd0f561a143d48adf0de94d0e3ad803108ee448ca23839308be0cfc8d852fda6864bec08a87770ee21d9c3ad8469080e1e249a68485093e22e445d90eb128e4bf43fe534d8b76371401884771032448c9a6828b1c264d44053935580fa0c429a8d1b3242e444a9a6d2b9225e050c94052fb8b761e6491d92faa68716ec6e2849d022620643c490f108ee1d6c0189123027605040a2846908ee101c8d083f124224ae4216828b062202cc017817f0f561fe44a888c1093e0df499fc4871a8d4cf624d9154a6770e4c22f533783520f42994c4c30f7a1c7a991c6db0db21f5298ccfad07a14bf6330868504ba32ea490c921110149de1f3927725f71d3c95c52ed88be448c19086f49b8b12bc6e252e9810224f2972c29706954b7e70091a887cf11dc24d831d225e509c1a483e710314b764938780a5a300940fa52b9870a0df466e52b180e60992955c07705894a7e25f8584a53b03441935299897e1974304528f8766117a945c49d103149d60d78252a3cf0ecc1a74de19af637848f391fca4c3249c36851e78eb611a43bb8d730d0a1ff44a888c123ce126c897926124e949fe3e486f49bc335ec6f091e6a4ef16ec3ca4de1a3fa126c234831d284e44bc9309275117621ac93b8d730b8a46f425f858d18a2035c6f05277863a0dc45588ab51b8e314423e8e2b8d2e38aa930c4230826498293ac49f090e0e14930cd650566339292cc2b301760c52927c487222d48be460849ea43b0fc48d05203830a1eac30451fd870634628f7c65d293d47a63a78794a3cf0df469f51e38d4609728efd0eb238b122c12e51bf8b6246b28dec47d020e0d328ddc1bb04ad46de209849ea34b125422f519f851637bc1e45191836a084a8bac1b5045945ce2e284bf28ad39de23c8e76a2e3071c8b4c6a304b5450623b828b1bde0f4284bc6750b0941be23b81af020e094a82dc1a90c11416634494bca0ab39ac14f804b0a95412e1c78e9a9f5b11641a74fa985260c3a7d2c0bb05160c5a7bec477052e3dde18e8348823301b408c4f7385ce4f22708ce1128353dbe02093b691cb13ac4724dfd85b637f2154c06305513d3611c94ea9da308e48db4ecf88d253ca764c06325f93b1e27d92b8888b11ac2224ec5808a478a760c727267d3afe17e93589d7b14047be4eb78a023ea24a9c06312a52f167368bc4850f1c1c143472b806e1caa75ac0651d813abe24b94a09d57176ca60412f825e52ca664c03519913a9e34c94d09d4711e4a0a4e9f88da4fd274dc47728253a6602093b89d2f0ba49cb4e9585de4e72749c08520953a3e01e92aa9d17191c94f4e8980d24d8a1c6c2730719395e2388e569d0711d46f04dd98d1a37626d0c0791b4139fe02293729cfb141c93b4e7b80ea4f5273cc47d27bd39de34b93ee9ce718a47b74e7185ba4cea737c72d06be4b1a47ec23911f936b638b8dac9cdb12b475a4e6b80b241ba733c69d2961398e18493d29cc314e49ae4e5d810a464272dc059245d396624d8e0e9caf1a1ca7e4e538d0e127c88a94fc9c931a0c236864b0d5e44f4a744e47a2de4a341a34e45a40e539c0864e2ba1ba481c06691569c4f06b41294e2588ea1a244358947048a502487e4e2388f606a43dd83cc9c3f0acc90e4dc78d0e371a70ec499028a098a70dc5970cf6385e39c862b09cd385618e847d068e)) (q (ReplayFast.packedGroup 6 0x3b6a9cfc469063a11dc5d48bc90d120a2c889834901ae1d6ca88531186fa375c95c933f17ce35746a3841108d20a2c6238477093e22ec435894726224e7c3bb8deea73f441c87e8185273d103e2078421082233b2207cbfb081e2f22aafc08b011e300a9edc49d27b555761c881790791556e22c83d0aab311a43fd55578fa22062aaac115297537b62298decaaa71a5440655518eca4dba7d6c4771f5a0f22aa7c28b069554b60e7921ea36f1ddc1a54e158e2e0f42419c8331261375e8db8dd72a5a48ec1c2838310362bdc57d8d011a6a126c216828b22123852aa6c32527494e5e9cb8632aa97115440c552d9bae06848db944f2a59552626c8544aa8f10a41c78e22aa8b443c414554385220f22aa0c291079d54fe24d836d0e764a2aa98c69508f654c2a93c7c1232937b61c893fc9baf37b42148dd69bdb37b4a93842d27de4d0aa93d5271bd954f63e08810aa5f1eec88e4dd79bda0e3c8db952f1bae388c94cc3831a69375e0a48dd7253154be8db838f1c4654b61be8d5c9bdb46dca978ded1b1a451e40d923a9bdb54bc91d84872a5e46dca9684670826127c45c88bb21d621ac6e38ded1036451c69a94bd0cc2546c661953baa5609726f6c31d070a206c23b8d9d1a021ddc6f65539834a0f228cdc773233554be8db952f1b1a54de40d91aeaa6b119c6e3553388f61dcc34c95318f762032a97c4131fe246dc1be881b1ab954b640d8c6aaa570454a5f552980a618128dbd1b7085a4d0c8db842d2a524fbe18e942709364fbc8ca5529a36e549e21692b8aa4b01cc03d822aaa3b087c8d053efa50244ba8dbce77236d4f2626c859c8cdf19bc33a858aa36f4fbc9e4951d236e0e3c1598df1071e387c0da82b3092652ec1b68115089e0e0c61c8c891c4a122c43b8256a36f4fbc23483831a4230e4243952510d622ec8db5525870611a47418dc702b634b469084130b6a3f8aa91d4e1005d547e0d483912a1554769f79342aa370514a5f551984f64e8aa8bc31d093636cc9c9873b225d5456160912eaa231ff4a68d12b1d054fbe73b81490fea0e742d593c9063a11a40a4849b267a44248978277070a4a64a6893ef129e121c9bb8837158a33b49948139020a444a94cc49b225e0e3c757910b1cba19e401885970eb616d494c53ef893644bc13b831d08ee11a4a68894f12a220dc460849f27de0a2c889834901ae1d6c3b387711d0600c44ff8e12a9a3126c897933d02920c7423b91950e764e4c14594d122260d240d2877724094f7e4a3886b08ee1a247128e830ffa116406b93deaa1f0c8422f550588a6112c1e6530b83aa4c2aa81c0730181534623b828b2a054ff690f90f0a743041c9d053df8eb60d329e4d3752a0a0e3c757846927be4f249fe8115297e4edc1be931110e625443fd92b90f563a6a9fed3f508ee0e3c1be8c97188e356435193fd04b94f7e23b838f25161f3ca6893deaa0b54149ba4ea38f563a8aa85c1cf2311487e0a0921eaa1306d492e550788a62062a82c477267e11a41be92b91a8e0a2c209849f1176251c0d4950387920f3c6f787ab0eb61fe2a80c28b061d53f68928604a47f194c2ed923e9c3752fc2a781411c3553e634487fca9e7124412e52e182864b82884c23d07224422a75c68908ea378412254d1851651da09cc13f0271530614a81a5079d52c61878077062d527e148802ea92f0db4452942ea7bf37c40eb93df059151fea3f9428a8bf3d4ca3f8fca9bc344ac87e45ab8b564dd42d58de124ee517c193547783520f22a2fcfa525714fbe2119476a65331646e38d84a623311c6e38d54a37717147e143278b56378493b9311267e11a419385bb28f63f8c24f88b921d64cfc1be8155192e2f9c8dd8d4686c7485c0099214864f16ac6f0927726224cfc23487f3093a4a2c3e093ef28f6127c45c832706c60e249ba933f08d2127c45d84771c4a0df46234327a51616ec24e823b08f24ca4a4b845f064e1ce426c945f0fa90c9e869859d02760c9aa4bd47b093a4cfc234849f11724a2c9f787c10fe60e241b15329893a4a2c2dd8dc50476525c994847908be448ca4f54a1835e0f22a4fc3210b76527c3d08e9b2571527ea2394150de9525e23c849d0476448c945949726531d1c9945497872611642dd8dc50faa511c26c834921a60a5c37a545f8f424862a2ec7ab0ff54f7625f94e29c5b1a5c8874363914a46847f58e2d1f9606d445683e306c6351a9b5c4770ee20a5c1a75329893a4f7495c5311a65243e42dd936b26ea125c2dd8dc5262220629fece2510ed4f2623b8497071e08e40d0845f07920cec125536981020b22994c49708d24da42dd88191b8a1f449b5932928b94dae11f86790b2e166c26e8146a6d308ec94585bb1b8a4ca49ba534d86ea2a62994c49726230e3c23b912308be4bec190927f20cb1d2c14b932891d706640d5802e8b5749dc6f0849b28be46543e085ab20ca4dac9bb846907064d0c690874f01760c5420982a5093e22e432e88a529f206d41f245ab8b760d4c23484e928f645349bb8feb1fc6127c36888bb125e251c47585ab0ab61a143fe875b253239dc9a652999efa4c42832d28b09360e0c832936b268634843a780bb2792104c18a93690e76156c94c87a127f94dae18e912f0e764e4c7d2c74f1f4941961c1823b20ca5354a4b936b1a41525e89791090e76) (ReplayFast.packedGroup 6 0x57e2b20c7752b7e201ab1fd63f1efd586620e9618ac7f492c91a563d872e0ff2b1dc38b075d58e606e8f30a9e30e2ca7856378d1258aaa78c40929e158d61cc845eac67009400b810aac6306d470e562f8d2a202ab16c40b075958ae20d95b11d3d58a614680af062d589e13a8277061d589614681050695588e023810aac430e541ff55ed8d1257b2b0fc7d12329416625584af20b23a9a89bd137048558768cd961b8896205ab0cc4131ac9227e451889eac2f393c53556159be6116470f5127a24e22ecb09c41d093d441e23a9106a85f0e5470f44498f8250ba195c32b089158460ef87d124b958261a387172c11583e15f836aac1b0d24028960b8e220a82b04c04b0541581e439895111f15816388834aac071d6c2c65601927e19d48d655ff83be4972af6d5ed2235441e4358947220e0ea487e55fd9c3a458caf255fb917657e6243849ea25311d4344886b128e44a28b8c48f22e157de3d68de0abeb1b643df51299d0644a43fe55f386320d32af8c86b048941ce02c9072abdf21b445183aca85b071c35183e3285a096aaf6c94f106e3a7aaf5c017003e02f23ffc68908ea1ffc74155bf869a0d24ab7c051263954e601380190215430e028804f07910c9e40d81128117022ca9c913308f60c9c40d90c2aa7339dc0a48327021e54cc045544ba4ee55bc08653b980920c3293bc01d0026043282cc029003604226ebc2912a71022eadf914d01152196349858b0cea182a0e5c4790395022e193808b253116aeaeb804b0791022e43283270116109c9a1408bab7e2194249838f073a05246eb85ab01160acc70f83fd06da5774a2587d1089e0c940f890c9005a571493f408b82920314a04808a839706840e5947290cb0c9caf593b91bae101c193839d029249dc1c18bd91912349c82c846926ee06ec326849f10ca084a9dccdd7073a05242d58327277257ae1c18d20a7730c9c1c193b88117022c76d53b982924ee45ec8c8920b206ec76d8f932397492c8e555e98b36562c2d892ce8ff30c8c0789334865f0cbc3fc55e78e221c341e7401188ea441c0088e82a62313649885059a0b22f62af2c14506dd51f6a3e836e8dc31ba437087d4abc719442ed893f897e454a455c8ab127d578614c83ceabbf1cec3ea55dd84f209dc1b6544b857e512c03d836eaba34b84ae855db8aaa45e2aecc47924ea06bc0e555d78792571414f55d5856e0dbaae9d5cf244d079e0f381e1005d57461b794e1057e00baae7c04f00a20f3aaafc69322f146fe2a791be8117557c0458bc8a187466c8618f42ab9b1a643b98dc8a187430c61c80dd1a590f0e1e18e66a187036c86152b1a56202fa70dce1b25150e8e3e183a2ab97176c30586070ca24a32aa1c5e30cf506ae23c81ab2a854ff688793fcab93136491852198f764862ae3c87910c608427c2c0831f09502e2cd859d0aaa502a571cadf15c600ba0e5d5c503960f22ae2c3c90e360f32ae1c54f0b6a36eaa19c495286546961c791a4ab830c3c18b807722c155060d29540ab7f0c9c9ba55bd81ae1d6caddc5b524e156e603d81eeab6f067490f55b5833a0f32ad9c073017955969678596a733441487e529d871e559273fc55f1cfd41660468d269e030e3c7574de19bc241623ffc8730ffd3bde94e845e9ddf034c2aa939885db3bdc77782ed1e0155eeabd8fe728be0b8c76d55a7aaf6569c76d54b181de52c40175553884a27021e1c3c3289d0c9e19387752aa556c688a849e9c0f1a8c7035217a42e004c9025553864e11dc3dd9552ab5f136431955ad89c25682ad5c07300ee0daaacbc1db28950ede22c83b706910ece23b83b32b2d56a623a8dc6ab4f0bd416d90809df30b6477c55a588ea441aad1c4db0b395686a23959fa74a1bd2acec4ef1e2d566e1c783faa56301d4958559989be5042abbc0d72aed1ffe4a887feab2f0cf422f5595a34201ec8785593817a5644024824aab23011c05e558fa43e098aac6c6710b3d562e2a7859eab13557403a81eeab0f1d2437a55858e662062ac1d1b3242e0d32ac0c4d90b2d3d7e02380be9ea33d441ae8f5e85931cec03e82c8aaff00540a3557daafa0bac16f8fb2aafb3b641698ed6aaf755ec17082df1dc955ee7ea82f71db117fe37a85ff221d55e619093a4a637487c131859b03aa4c6aa96d1a12a5a43c2abbc8371d0555d623b829503560f22ab9c07503e94f7e23a93deaae3011c1a3556f802e07d2ab6c077059555ae18b830f2ad301dc909543383ce50ca837c69b20dd3df63b88f7ca2bb12648ae5567893254fc9c9556583d60ffaab1c1bb07c5555e0da91a0aa2311641e44215811a193410a54a1884e11dc145838f294149d634b9274a91b125caab539f8d0a158c3fe53298d364be2988d3210c650f9ea46914b058a020431b43279cee0c9a045c08b011a33d2193c38507ce4c449f78d011bae0e140a483e726224e7c9f7839d064e4ca29f7c493056644ba994c14919ea03149f784252a214c461c7837d08ee4ae46ae8c470516109c207c46907960f243d581851bc2441a1f3c38508ee4c4418e83e715ee2bec680828b06921d6c3b887670062126c70943e79bae0e14988939f02920e741939329063a0e1423b834907ce0a2c207532988d21d6c3bb93b70ffa253c4a8883711824ca4ab0c4870822127a207c149081e33d40629511811a))))) (q (q (q (ReplayFast.packedGroup 6 0x412482f90811e6d530e11582e2a51f113c22c8225085245ac1e8508182963b8282fc14f02a63b2a828c0790096030243ac87504b541267ac8f2702b23b327ccd14b06213c2ea468e5c9deb11dc3c487352e5a1d42778c4770f121d2c904834b06920064027845908aa1bd41e887a110312fde35094c304b5250606f80db183d0bde025950285df0ee494742ed8436060a171c0c5086a48e45e19023202a3e647e98ee31fca143c1ec820317ed0b5e11583bf04610a6613a838f085249fc1fd829912810b4e16982f705c60b5c17782ec85ef0b4c17b82e105d90b8e77882e320910b4e77a8f0b05a60bac1764f0ba1020b547854ef5a0be414416f8ef4a11316a42d18b46a0ef41dc84482d705de3bfa844cef305c6413a83bd0771e460b548444bc38c96191c5e157438c524682ba0c47700a6015c98c573f9e723cec3ee8f40ae7b408c7fb8f391d7a4052b9dd73b1e6e055c770573b82b60574765573980fe203c39c967d0f8e139ab9bd48d092e139c3e78818ae6b116422783d0ae671dbca0a573180fe1ce46e6862b09cd5cbe80d90171e6e3a5c7dd567d8dea5774b3e5721ae425b7208ec11d26f15cb6386920906960d24027955aae572d845b59729890e3b3a315c62b26f15c9e0ec86570c655c9618e8f7d2bba5682b91c07b00fa566ab6ed4c52db95c86a6283852e3f0e0c6365413892e577440c8dc50f2a5534a09571d9e7240548138fd302b60d745b185a316c95c6e3ca85430e2a1dfab8ccb6506ea2d5ab8bc6810cfe32f2b8ac46508d229eab89c6050c0e4dec38c94b4ae1f5c34b87837916d65c463409558ae1f2d0c8b88b48ae1b0e141be8cdb22e23352b85d70706ea5c263238b62ae0f191c5aa570587060df431f8d0aae07104c68257018bb645e42c78632ad9b4cecb6694c4adff45bc1e08608ad9b1a0433f8b8f070a33eab64d6c92dbe1a0433f96ad070a2e3ab64d6c92d9e1a04b6647a38b2a1e8c6dd4d918b523642b7ed12327474e8c22f5501885a54027ecc35f06b63f62b7dd2a32df30dbc5a7508b8d4222ca662c35f06b6422a5a7ccc5169d5bde03d8073045d5bd66ab85a31aa15bce145954f22261e2422a893d06215bc6a62933aaddf0df42d38d5688b70a2c22d533ba6760df41c28c6ea6772cb41bc8b28a367592c39c807f2366560c99d94469ba303f46e856edad72095c87588b9093e11942348cd106f2343ab74d6e91a515bae2328375093e101c1e687ab0ff635443248be8add319245ed56e786ea2ebc64c8c93191e1d742088eceadcb2494b7056e3928e23fab70d6e118fa0df459556e186ea0e0c59656df8d42122c6e556dd96560dfc59456dba00e3b8c79c9025204600cc0ab86d6adb3341c3248bccadaf122cb6ace0104b928de480890321d6251c51486a104b128a65148a0d11fe28dab69c8ff16755b462098c80a48f1cbc92353918b52169c6a5448d8b7656049c88596854f123415356cdad9a119445d88bf128e238c3fd86b10d425b3e3238cb6ad9b119424f95f90706122c59856cb8c7e2d22b64c63f190d5b1e00e85572d815b162e180fb02e55b0e039802f1b8a170c2dd80bead83125c40c87cf291a167c2cd85bb09cd5afe31f8bd6ad7b0dfc1ba8bbead775314b5cd6b918de0dd463656b986f20dfc63e54c58d42122ca624421884210445a156b787224622b54c8e30d652d3eb548b4f06fe2cfa662c38306fa0e1466256b58c961fbab59c7410f295ac63ae8ece8a2b192404685a90a295abe1be838317995ab631f864719e55aae34f8618a5a30074968545b8eba11cca2d56a986ea0de459e555d85165572b53c1d92a5a1bbc37287d4ad4b04d4a6c4361892208dc1b056a38a9e03fc2db917ead4302d40b8569f8d2a586c405569d892a37d2b4dc13524a15a662488df6abdf1a548d38808a9f311d443589471d0653e406b95eead2f19140de95c71bed0f7e34b8e7886c343ac45288ad04ae0d841ef544585665112b49c2392d255a560d18252ad271a74aa256918e361efa755c6971d552a4601c8a90ad1f025c43f91ccacfb592cb3e86f4aaff01ccabf80be896f59fc25b55b9acfe56e2b46d123243d5a2e080819f04955a262198ff0ad0f0fc4219517d87e253946f6916b22f95a1610d91a0aae757acab95683809602f2b40c6572b5d59fe012801f028d476e88791daacfb24cc0148146acf7112c4045679885a0a44057830cacef1e941cd5675871650b6247942cace7050c1b75671858a4aac0408228acdf08d411b8c22acdb5354b35c44b049d599634d819f2cc950be0e8942ea74311f49d054ef88fa53ba713c69708fa040471356699e6248dc7da43b188c60ec2b33c1b511f55996081824cacc711a43fe54e7a266539c722921529c1111645084451059598634b9178acbf49dc7af565d86aa0f7ab2dc73923b5596634288f8a37b1ddc8de55638716102cab155c18db21c5cae054ef83464e826e7c47f1b9d0f96afc94ef07c9595e1c584872bf253bc1f05655a1da57e2b29c47f08bd449e2369126aca310747f8564f843a4682af9c0d72be55936147830eac97009c0108146ac931dac3bd927eac8f164c7f055ef8eb60d2a9e9c1850c15227e32293d28ccb063423682352bde0eb4332889e90e30e2c43855ef88da0634af78e9eac8b49fc40c47a78f4e178c1cd56438812) (q (ReplayFast.packedGroup 6 0xb5c3ca849b103644bc1b6875705c64be62cb86750ce2153ca7a877e85c7206c2b482c902860b5c3ca849b225e0db43ab92a1232a37141a89737259e0b8c0d494c2a543152c25f905589861dfa1a8c71720aa5ce216bd195093637143c495852bba553416b82cb291a49fca09907722ca165a16bd54d09365774ac28dc5225e0db422c844f05ae0d442cb90770ea21bd425b916b8f6a4cda83bc6710cea1ef4387860286a3371424d95852bba553489782d706da113c22c919520ee06a487d822b06a20f4283bc49b06da561425b97370ea210d43de93ca896f126c1b6844f08b244bcaa695dd2b0a37143a594130dea10d43da93c285af1c449508e6b0dea06c43da8608859315a416486932b864be43bb8b4e859315a498d964b1b8a0b240399503017a48c40a384db0352148406886090f7a1ed4ad08b4e85930b2440c849728fe115c22a844b08a615a473b921722d60b5c1a38b4e85af1e5498d964b0e2e0a7c83b81a921f60b5ca9296ff2b9212da83bc115086a55ec8d985490b2a41da8d9cbc32e3941de6e2854b09b617f4ad087b507990b26164916b0f2a1d6c018880f0ad239dc90b8dc52bfa2d3c23b91b30a9241daafec7950eb600c498d8dc5022a1c5c1a0829f2eae0ecc8d9833d2af643ec2a48e4717865cf28b5c5690f1257f48b586932b863722afed31b00e6540c2969230a2d715a473b92170f124c6c8b58819089611541a692a12e994c6e00a8013028d45ae3c485691cee203c1648733242e5d34388875126360b5c0d490fb00f60fc48b59230a637485cba6967f2c964c6ca9695b92b365044b9d8f71202a3f9479c8fd3204e3b8c80382d91c31566e03f8b4f08ee560aa96d48d2e4607c4acd531b886a371438883bf078249fc304928721a515a624e90f1251615a4afe85bb093a08ec2c8931b0bd2471c35291a10c52197c10f90f9079e09d4b538295169d471e2f891c6a6374a2c2b495fd0b261e3c3c685bb073a4c6c17b952ca6374a2cafe814119d2164c2dd85b5093a0e7498d916f2d1a535487c9323126e5d361a58b4ead1b20cc8e88bc2aa5b55cc419531ba51657f46f6d573210115a624e90f11b8a12746f685692a060314026931b0b2e593cadb531b9bda48722b4c6a51bda4c6c0a081452ebe4a2c24e881b243a165c2a791a10ad245bc83b85f70bea18a41e7951d0cbd15a68d085970a9e19c433a854d21a605146e286a52b6e18ec314865f035243e410f860b26461eac3da94b50faa1b9ca96829505a65d3406b8568ab6f19c433a823b0c0a180c0d8819d078a5a3283bd0772ae7191c66bccd7070a0de45b15077a0ee335c84497628ad31e543ad8cd721121acc48188df128e1fdc67d867f0ad1335e5a2837d19ad4876945849d24394c6e6e2928b093a56143a886df0f7a1c3c90e85970cea19c430581b12b6d487696791a09bdb05040a28dc5251612746f69573241e4874a8f94d521f202c498d977d8de21b9c3ea521d817a06c426294e3243955ce0a081451b8a165426c921d2a3e43e4058931b0de2123290ed1a12d0602f4ab981b1071e4874adac3c908ee2d3a8c1c1a90c0937b624e91a1028204ec9458ded2306151c2a485f50986131432e86510bee5df421a81f5079e0e44ada577da43a07848bd83cea30737b46e2928b093a16548c1865d21f2152c24684c50de254b28c1c4d90b2a37b424e91a102824a2c8c1848d264610d40fa83930f6a005c0ce83cf2b6b0f3423b829ea307051411d8dc50f2a2d3c778c4772ead37b624e91a1028a371494587472efe165c869920f0cea153c6f694d50352197411991830c0d37b673b87470e965df424e823b086a2d3c23b8ef122460a5437a8ded27fa1ed4ada577daefa4a2abbfc74b0e8e12748d08141028a4a2c2ca84d9250e14a4bbe848d0f6a18240d4819d03e95df624e823b071e1f245a792ed88ee4bb2bbdc7b50c0d45ae26c928722d618225d1c64b17455bae1c88183259e206422583cd2dd61eacaac96e8aef33b8c7fb8fd3202a409ca62850306ba3242b9ed0232e7a1c8c81357778f8e18d2bbad0151fa6408c7ad8eb71fed5dce2258818aee3125cb9b84290106566abb7c02f08a6060abb6c46708d218fc634576bae6e452abb4d67908b60442ba5d74b062d5d9e13b830caecb04440b95763a16642f427e8f1eaec330742d18c1e943f287c2d18a24aebf51fc67493d49ba709d438b93a30efd35f66be8429053211dcacd83cf0efe07440d28dd2aeab1c3438886df2bce5d549e38172ac6b1bc40288111005e11dc19d96349ddf00640884d7d871e125cbab8eee8c574de439c862b1af95d7621a8bc31fca5314639575b8f8e1f34a2353a388ee0cf414a93a2aeb331cc7675757892e448c97d53c780924f1c0615755ab9e378c0885753880e127aba8d0271fa63ef480382d1209931ce211841318e55d3e80a8ff71fa6401c79c807111c958f624b87c92c795d360d2805aae970c44ba4c4271279245696189150c8e1d12ba3c37f084657e45a9574582a20534765515184ea11dc14b829502160d3422a915110315cb62c7938d09c63d1c6e64f0b9e164a8a97ac4772a9e0a2c7bb92169067401c81290271f7a408c39687030ea60ccc174878110660a0a840d0071dc6409481390231fee1cb427e8eb50df20bd497a505f88ce11942348c3aa093) (ReplayFast.packedGroup 6 0x52fc7de93c506a218ec2f9859f0aaa155c6f681a90ca62cfc1149089198a46548b1836e998b1acc48090eb2de259c46625089871e125c0ed881922c60dbc14c95b4967f37b432981a90b3e19c433a863b297e1a9470a8b3f0936465499e837106de1cec914928f1cd6182a59fc6b3120243ac7de96f1169e11dc99d8b3f058a0b1c00986d924121334838c3c10c1537b62cf85570aaa18ec359890310d652fc7de93c50d4a197ca4684351bda043cb90974520e22cf458b8e57168d41c6359890d1182417cba34ded88ee45441a583492412116486145f38b4218ec359890121d616ec785836f0be6194cbb896f1198b4cec59fcfd92e1a2d848b88b668be716eca5f86a50cbe5234b968625086a5bec2f885f3103211dca0143518b764f14a5f8b3f0b3e19d433885551dea0d440d490fb045610a430386050f7a1ed449b84cd0696005c0098019169e07e437a83ef8f9a46521a8c59f0cea19c477a839d198a0d4421a8ded07de465277ad16f298537b697993d5086933161ce968d06de45bc6f64b3f8b7652fc2c78f0b06de2cfc0d490fb045629649678819089611541a48b4e967f0dbc5a78329167e569c5e18f5b204e3b8c7e9805f02a2379259fd4bf086a5b1cb60801302160d2c52cc3bf2dfd0b5e070859b0b3a19d4338867905ae01e4ae482e3260214ac40c80c520a212de229844b044e0f22171d4fd0c0d0b5e0708e770ad2206c16b82e3198a1674785859b0ce219d4a5f879506de1d6c25b8b3f03525dc47238a5923a245bc30583c12b4d391e0a881551dc12cfe2ce86a50cbe138c2708b3e998b39dc2b480e105ae0b8c2ce881b2b46197426e8b3f8b36155c2aa86790b3a4f14a5f8795167e09dc73482cb093646541b8838f24fe374c940844f0f7a0f2a59fc7950eb6166c2ab8679278a52fc1b78b4f08ee3bc421a95a714b246c4a9c810b288e0e4c8614a59967e2d0c5948b4d0922104c76742e38b3a52fc39a85290ea23c2c388836f1dea2d3a16bc0e11cee15a440d82d70b36155433c86710cea16749e294bf0f2a53d43bf933d1de239a41718a59086a569c8d98bc3251a5dd252cc477035208ac30292cf2a96391a25bcf5914b2422466b42e38b3a39a43ca85572b46152c26c84dd098a042c8d882e3096e10d47b895a7198a2cfa25bc6710cea06a4115860703f21ed4015944685c73d6c52c96ca85af166c33886750b3a52fc3c48735250e41dc30286030ea206c41e383c509ba482416b8b4e81c3038431d85691cee206c17185a10b6a16ec2c884b7028641c475c95c905ee03146e682272103471c1e750718c7612dc0a19195022a1a9483893630e76458c165948d289a197a838cfbd093618ec89797209f7b1a04341867f18c93856a4684290cbd12de359890121d6045499d83818d424712171c0e10ad2206c6e282e300e657241c0849b232a04f4aee916b26021d6c2cb90d30062153c6e984b726c61cec165941b079d12de897836d0efe11642279524870301cc98d92310a56540a171cdc501c239dc2b486a510360b8c24d9195028657741c087950eb600c425b873b05964eb43e494f7021e18ec08a973b05925b72387c37f165512de3ad80312bba04f40a18dc5225e0db422c844f0eae12dc2cb854f1ba6043c3bf91d10f7a5cec9e58b29169a101c2458ece896f16542f491c71c2a55ea1c0c49b2bba050c8ca8dc50f1256148c6954d0b2e19d4338838126c60b2ca46941324fe197c0d495e68703126cac295dd1b8a0db41c0875124a61c3c388860b279606a40d8819d2ba210d21c0c65d096d0b8e07081150ad2206c1718380940f1ed48ff43818b2e153c31d96cc85c70e042b4931b01c204542ca807f1b76051c06882e322222d3a171c7950c76206c38b829f1f860b8a1c0c0e10ad239dc40d878907011b2e03e975e870318ec08a959b0b2e153c90b82e3a6765ceca6282c98d0219fc5c740e19cee15a440d839d059216842da85bb0f1a1e3c2c9859105c6126c8ca81432bba553407090712b92540c17b8609003620cc3de87b50dea1f3439d91d12d5903861719195073a03849b1916321f650441a8916f1d1642021a8d239178620ca070c2e32a9a126caee8143232a04541ce912f06da043c0708459089e0d448e888332d1a06a487d83d1080e10a43d587bd0f6a5b243e691790dea19f4b6f8a0686a3126c1b6912f2bba39ac84083510362067414f86dd25c10d46735844f08b2465424d96ff0c12571487d95d70f6a006c60087cd1d150b8e98d9503169e335c23b920922de191c84042c98592050c17195c9232a15a440d916b0eb61e24018835126c61cec8b182cb275a08b47bd948d018a5a0c05e9591098a3ef47b896bf07021b2a7decfe51f7a0b94b9e4351893657748ca912f06da1164227875725f21d6c0188dc50b2a0d44a92957aab9306a40d880bcaaf71dfc349965aa2d7126caee813d028646546e287952a9a56148b593630596504c93f93c72bcd45ae24d87952b0a5534aee813d02863714897836d1cc61164227957b0e9612dc8b5967caaf71d449e395258f7a0f42a61c605078e180a9e1c609266f067401742e38ad20b240a182d7027a465424d8dc50f2a57743ad803105c6461c39d916327260e3c99b859721a619d433894f524fd4cde6e285951e16152c26285fd231200ba171c2c90286))) (q (ReplayFast.packedGroup 6 0x38523fbc1f91cee04540708135026e18ec176881b1f7a170c098812b0d9605cc2e187950ec21d6c01891d10fed385619d84e70b2e434c33a86710efe37b63de860a98df10d4a628c731fce3faca2f835d05ba31ba6becdc5291a0e3c24b8ef11c2a5cdc1fe865f1bba165c869927f0f7a35f239fc477167e1cfca8883468e7f09d49d185f3101e1cfa59fc59509ce471c39c95070799222624b83fa85db02b40fc863b01c2170c09b86cb025604c409a81151b8a39dc40d86a50f122cfc7de888905da058495f8ded01520874329822722ca5d542cb93570ea219d440c86e72edd37b621a96bb0186012c7d64b3f8a9e4e749438596911318ec2e181370d9604ac0988135022a37140a486a51f7a05cc1768b3f065203dc6f6865322ca165c33a8671111206a423b821f1dde0d2422c818324013bbe8b790709bdb10d4444d4c518e63b6c7f5945f05b6222259fcfbd0c765aea176c5c31b8a0e3c24b8e1507fa5d549ab40ad83f203840958131026a170c6e2881b0cba19441768161015a23a429b852b0a824bc42cb90d30f2a19d43388cc51de22cfc0f98de38dce00bc50ec391143933166ee877f005e1ef40ce860a85db39dc070813503f218ec2e181370d9604ac0988115103605cc17687950eb61d8401891d10fee1a043418c2c8fef1d6c2e18dc52d7611dc77880f7067e5314b7e8c7318f6121476742ed9cee038409a81f90cba170c0b984e90c7604dc365812b022a371440d85290e8e1d2c2cb90d30cf2153c7de82d7086a53146398edb1fc23fac7e582db20990b5e1c7849710321f2493f92ed1ddd07e640d8e7701c2170c17685970a9e3ef40fc86750ce23bd433c90d305ae04dc3658135022a37143ca94f50efe3bc43fb8de3035202a499586048fef1e5440d8fbd1dea04540b98de3251a460a176c1f901c204c4b9b82d70b8604dc365812b026a04546e28e7710361e543ad803105da058494687610fee1a4c53580f926f2281e84084e68fef47443ca875b1b8a3ef46f181a9045643ec30492cf080e1ef43da881908aa1214bbc87f71d9e5ab452895ac8fef417c66242ed81c2170c16b87950eb600c40fc81312e6e04dc365812b026a04546e28e77103642247de8ded08ee45443fb8de3068e06a4054845904f200bc1e485df05d91fde0709151103639dc2e181f905ae04c4b9b87951b8a04ac3ad8031211237b409b86cb026a045413a93a322de17cc9e384850c1213843d58fbd140e4444350825d10ee43ac4a389010fee1ac4b5683792de94546a0780e0a2235d64b6750898d2629ac8dc937909ce1324840c5df252137b609b86cb025604c409a81151b8a3ef419d84e70bb605cc66c8ddd1bc602a401793c70789378e8e8975c9bbb1b7c376877e99b31c5c9e84cc5ad72122c1e3c6a12da90f161c892ee86771b6494942d783f203842e1812b0262371473b878905ae165c33a86710a9e41dc77a87510dce5614225845506920cec0b98111036254a219dce61278e181216bc735250e1d4436f87bd0c1206c499b41f981c2170c09b86cb025604c409a8dc5103607e42cb90d30cea19e42a782d70a9202dc0b080ad0f2a5c6c7788b3f0dce1cfc01787cd072206740f9818285af206c73b80e10b8607e42cb854f1f7a19e43388675026e1b2c0958131026a04546e281490f120cec0b080ad1cc21814301974f033a1eac1e383c5005e0d2c89196b9090a203c350825d0c6221dc16b894708465564528433b8e8e03842e181f90b2e41dc3c4854f0ce219d4869812b0262371473b8545098a05cc088847706760d2422a8279240220640ce83519216181a19dc6710cea09d48bd833b2b420674bbd41f989d203842e181370d9604ac0988135022a371473b881b0b2a136c0fc80b702c202b4474852d0a421e548d68fbd167e0d4436f87bd27852cfe23b8ef1086a17cc1a38459240206741e445f384ea17cc3da944686a3281c3bf829f0dda00bcb9796b90722177c0ce86a7030618240da87ab04b221dc4a38350940f408c7e982dd2e7907e62ca80e1025604c42e18dc51cee07e42a584bf098a37743ad80310bfa15a40b98761022211dc2fdc33f07a2114cb7e45f38eb600c413a93a3288e114c40791fe8ad317ec2f5937883f303842e185950f124a1c9ce874b09b6136409881351b8a15a40d4822b21f6182421487b503f115a607085c3026e1b2c3c49287103639dc0b9874b09b613642ca812b026204d46e285690be610d40f98b3f08ee03dc662845308aa203c1a48275140e5682662c819091a1ed490d96351bc52cfe08881b11ef65af4b5f45f3871e125c40c87c90be611dc976845d0fae0d222f9c497022a0444b5c80172a5a101c350976d2dad15a681390151dc640947e98ff705b60d742af8cd886a3122cb7695590846337c1ba8cd083f31f540fc881900561154acf42d7a1d622e4bb6849e81c339dc40d856901c252fc9e282d70b4216ec3c6878f06a203140d485f30c76194c11386b31202240c8758947167e167c33a86710aaa155cb118cc509364cf41b88459089e16aa662c0c503524cec5a7847706960d3413a829722de115430588190f5649fcb874b3f818a089c0d4858f1b4201e48288dcd210117ce2dd80c5035252fc2f9859f0cea19c430386050f7a013426645f38b763684785905106965be21a8c5bb0b42) (q (ReplayFast.packedGroup 6 0x155c24d95dd25c24424662448d8b761d3c3ca875b00623714246828b0ece1dc4188807d26a2126c707939a891b1d6c0188dc50ca2197431d8115021e377414c91950be612349398f8f062917ce86990550a8d12362ca851d0bd2016c177d6b725c10a667de94c52dc105fe2dd80ad0e9e1e543ad80311cee034432e8dc50ca213a431d881b093a4a2c0a2813b028246843e09211036a0a6404480b30a56434c17796231ba611dc1a38ef1061e5cbc900840702fe1eac246972b09123b3c4338b12891b056c2d396ef06fa1ffc62142ef9bba079c2f942998eb600c4ba5831505de374a068c0ad1cee03442da878d0f1e0a64066810b021e588c009829108ee4bd47bb849d2e950a6640d8e7701a216d47de85930f1e1e342dd85a1022a02b4aa7848d085a06a487d96f7045a022405781b517860964b70849b232a04f4aa682992d9e1924aac87ab0c1245bc1e74649929a253c42a88370c925c1c3d1cb151cae2cd2324c38302be32142b4c0dd18290a66216839d1e72409435988331fca0cd451b82fb05325b42246c81b1cee02b406885a10b6a16ec3c6878f0b26553c7de8115073a12342b481430c9220ccb6d8291017d192674585db0c6606d412c86490c8e2cca12cc6a110720962324d6df07062eb43248c828ad30454b25957f0722461c03e93a5028e00a42b48819090a125cb7295b928223a2a2b4c80f24265d2c149927e891b02b406885b50b761e343c78593073a12749458145028246849088391017e012c419970b07060df4b6c439194960c42068c0ad1b8a1234068854f0d26165c03f9737072215a4ae187a3232a117401889990eb61e522b4c23b1c350e46068854f0b2e01fc2468693015a0b3c8dc97311b9a17f42b49195103229acbb5845308960f441e6842d060a3a2c8138fd306ba2962068c48d1b8a02b473b839108ee0a2c5c1954f068e47dc3c48ef108aa0c740688819085a55aa068c0ad07220a2c23b8e77091a2e0c1a3882523e203425c1cdc5019a042c0d880530c121ed45c192170936383cb924b839b8a127494591a12b6e5592068c0ad07220a2c23b8347063a03421c8c81b1cee02b4246810f170610b40d490fb2dee08b40578bc307220bec18183cf0f2a1ef43bf90d32ed64b3c8ca43919b8a31bc24d91952bba4b841b692cf0722177c2278597079219c477a4c6fae3a48c4b9b92cf1032114c22583c906121e5484c875b18de191c5bc84131c2931be0ad973e9787127494594d521f25df4b534b839cee043c40d80ad091a37141678825170601cc05f957f0362013424d86090f7a1ed45e1836d05fe0c0c15987952e7a492c3ad8f7b18de191c5854c6f8c8e2e8c602937f17a52f0e24d832518021dfcac287949707123440d8e77015a043c4128dc5059e034424d91951786461c15b82b318de1f1c6be87950eb62e0cb9d864716f22c2c2088e1596f25ca45c4405b83620a4402d4b83821e3b8c80a8f3920465cec2878b829afb1e243a693a52cf931be72e8e8b200e3b8c80a90271c323ce25e1c49b06a60b3c1b68a591d161f1c3e68c010e9a0a4c1884a599dc6409c7e980630da24adc93140d1891a2094068807d2ed648c2068c48d015a20946e2971d1d1652342ed95b90c6a5044407807f028e03444cc974b1497296418a49998f121d349d29738904b371424e928b028a04ec0a091a1259e48442cb90d32e3a56dc74581e30f8e1f343fb86df099600ba3fbc4cd00321bd23abc4b712de0dd44b444b787060df452b448d815a39dc40d874f0f2a12dc246854f1f861d948d69227008e4a8225bc42d0352435a246ce77015a1d3c3ca881b0fee12343ab80b323e212da3abc28b0a960c442629187096f4814889448d903639dc056874f0f2a1fdc6e282cf021e377419d848d00e602cc25b92e10722177c0ce81830eae434cb8d4757893613642908f8f03e618241b684272c7a1ef460044b7a4621364290973d2e0a3dc2246ce77021e206c056874f0f2a1fdc7de875b00624a842a585490dd215543ab856909b212dc24d919506da0acc24644b78a9201fc08a84b72296109c49c44b7896e1214b72973b1ee11fde3ad803109d23714167849d2516051409d8141234248443fb84770516448c188830f0166588ca72917d0e725d447b8972f02b63cfc797904d1e691fde908849d1bba12dc05994e51f4e1b842f9d3230efd12de3ad803125425d2c18a82ef8eae0bba176c7b50de903863238d94815b03842e180ad0b36155c33886750b3a371435282ed0be61fdc3ca817102de01e49808761104a4afc25b88188fef1cd4943875124a61b7c30581a90362067432f94b9005d17ce295817085db03842e180ad0b3619e433886750b3a52fc1768f0b1dea17cc3ca94f50fee06a489691d117865dd23fbc2e30c0a4a340b645f38e6a41dc3a842ed9036038405685c30b36155c2aa86790ce219d42ce94bf1b8a568c26e84d905da1e54a7a877f275a17cc0b880b70a420b8c30191d10f6a17fcbba8a4b0c8a2662176d33902e107e66438cc10eba32e2056c0e1025604c42e18dc5015a0bb43ca875b006207e42a7869314d6165c33d84e72112177c373873f81f200ba0fcc0e10b860bb43ca875b006202b40fc863b026e1b2c0958131026a04546e28e7710361a947de8d7d18de06a432987f702c202a4113932b0e7e) (ReplayFast.packedGroup 6 0x1f5c7148dc32a410cee2e1854f0b2e1a4c6e280b90e9e136c3ca875b006219ec2ee94f704ea09dc188417f81a2170c6e2812b026204540568e7710361a947de817f0c760cec2f980b502c202ac32f85db078e53142cb90d30a9a19c439d87952656331423b828b068e11542fd473b9cee04d405680b5015605842e18dc50256206c3c487490e9a3984aa7873b0c160674b618a09144a287c4e480e31e6d1cee3d587b50dea28245128a1f14662724071945a8be7206c73b80ad01a205fc19d85c31b8a04ac09881370be610b432988250e76165c86986750f4600bc50e8173022211dcaae47a3885a20941489541062e1ef43da95868e775dac8b283148be71a9440d8e77015a03440bf833b0c763ef42e18dc5025604c409b81350292045432f948d02e6531406b83c70b2e434c33885f3022211dc145862b0eb61e24188974b04ee114ca1c819d07a21eac39d8ee1202e401474a8fba8e775d843ff8cb70b4632f2315c28b08ee176c1a48dff0bf7480440c8629143917ce2ed80190362014c925860b0c721ef43da914e878f176c2ca86270c4a287440c84530896115c2f491c707a209d4a4f433b8b8637140958131026e02e43a7879502e61d6c018833b0a8e17cc2fa85f7098a11dc14585fa8703114c1e8433b8eb600c42ca91c704b20444177c28b05333bc47cc425985220f4c1888427229505fe06885c31b8a04ac0988137026a045405682cf1cee05fc14c80b502c202ac12c84770516553c1a387892656115413c973d10325d6c74542599cee034409a80ad022a04dc098812b053202d40558161103605fc2e18dc5029209642cb90d30cea19c4177879526563312177c5970ce219d41818e612e9e1814745819d291a07bca0842599cee034409a80ad022a04dc098812b053202d40558161103605fc2e18dc5059e5cdc12c87950eb60cec9958ddd09ce5cf401785db033a28740da92cf103212147de82ef080e0e0486c887721d6251c45c96ea87035b9cb6842efa0be3b3c1e396ce84b3034409b8131103639dc0568135025605fcbb59737022a0a6405a80ab11d205847de85c30f120c241858e6122ca176c1c08635143a203cb61912305de11840c2825920363cdc7e88fbb20323f8c1ae83372e05096650f86a1298a096412291df10d10bbe0958a1d2d8605842e18f7b05de3fd479b90190aca26da1c0d2cf2ee65622177ca1d1ef65b0c4d785a3136d0a6673b80ad02fe170c6e282ef053205cc07b83810b2e19d4338848d0f2a0e4499582770c0a0674a1c448d851611dc3c4874d06921334900819d0c090e0614584770b863714bb583910f1245941a48dff0bb6480440c862f14390bbe6e2842d03520bbc2cb90d30cea19c477a86070c0a0c5c3de87b50e921fda177c42d104a06a4bb59679072200bc8b282d78bbe0f1214cc81b1cee02b40bf85c302e6035c08881b10522014c30487ab0f7a1ed414c87890efe0e44bb590d2853300647de8dc50f2a1d043a486f50aaa434c3ac976b08aa5de41868819080e1f047de8259053252044364299848e3a0c23896e884b3191c5d1417f8b86371405c874f0a9615243ca84c52eca1d6c018828b1de2452ca8940d1815a39dc40d80d102fe153c2da859700fe096414c82d71286465216bc5b50a9e165c03f86931b765dac8dc85e502390a662da8dc50a9e165c3a791ad2e6646ec3ca95c30eb61d9424d91952bba00c4abd42598b6a153c2cb807f0d2608ec9458e1b238e18ac8c691ad2376109cae9417f81a218ec08a80ad1cee206c7de817f053216843c6878f0b220b5c97a86b31202240c8758947091a10b40d4962704b20874057873b05de0e0212cc42d035218ec359890310d63ef408a8229036a09644cc87a3165526661c18c85182a56a4645448d8c760b5c3598903128e240487592f5021e3ef408a86a50cbe1cec24685db093646540a195dd2a9a18a43e387cd1b9a287437a91c725c2219e14984cb0e3d1ceea628a28891b04541c0c3812dc10b5e352849d251605140a082d7091a10b418a86498e764844166429982fe03440568e770d4a371414c8073254e0b5c324842d0ca6087405792051b9a219c2cb92310cea126caee8a1d25c1219e03984032ee62cfa324c073254e371432f80bf2afe176c026849b232a4c043e387cd0b2e434cb3e86711bd90b5e24e928b2c9e123214cc17f01a202b473b86a505ae266432f842d035208a414c80cd0216485cbb495411ce6465214cc0d10d4a05fc4cc865f1cee02b416b81a9085a08a403d829908ee0a2c9a8831d068d0a6605680d10d4a05fc4cc865f0c9239dc16b81a9085a08a44128dc50c76045440d82990936465497092cf0bbe50bc2cb90d3264619c43bf84cd0c161e543da886693331a9473b80ad01a205fc16b8dc51332043ca9c921725ea1dc418e8e59232a1f1cad049998d4a39dc05680d102fe0b5c31d81151036266414c828b2a9e4d443c493549333176c6e2849b232a577431286290f8e219c3e690d3143a1e54b3e92e10e2a016a433c7890e921d34aa6967c85af371411d849d2516051409d848d085a194ca8f8825243e59e4aa0864927b6397439d87bd21a60b5a412c2752ecd1926216805b0bea5502246d7430cbd05fe06880ad1cee206c2dd874f1b8a1e540bf848d00e602cc29b852b0b2e434c91886750ce2)))) (q (q (ReplayFast.packedGroup 6 0x3eaa5e1c4a3226123ae23c88eb2a320f42514c46714512e8e09a81709287189c4a14b839e2214047914b3f8c962eb252cc4730ff52956238824694971ef4ae74a37803a004c0884a29ab62091a16bc19505ad2896512907d05b63c0a512c2f11df1287e89588fe943b122c6fb4a079c4a3a0c22c90e8935f122c8eb4999822e53ca4bac51d0cbd25663c7859c9287020c273493d8d4221a443590eb120609740aa86b0923b5d1476681571e4d21d630386050f7a219e02984cc9067391c766815d1eb1203e37a83212b410f1678883c51e451fde33a86710c0d1ed623d880c8f47159479b43cd84ea0f3239dc69d1019152632e85488e1f1a0433f8cfa8cf31a043418b268c5711641c793928bff11e493a45f38c8e17ca2fdc5df143917ce3258b0a8b0b1a0c33f8b208a9b142485244dd8476469226dc4711ca50a5647590dc82ff11dc14a94c102fe0f22246c467048d0efe1df90ab09e242e21e6c27906910f162778f18877f13f4284909e876f23fc64c435186a20e143874351ae3e2ca219fc75b00610bbe1be8d0885db191c4f642e38c8e310215ec8ff18910aeeb698b2a8533169c2d4864b17fd09a634c84db01a1096602c974082ff11dc1db40d18d321612056c4792a320f341e5827511d5027e04f8eff05a23bca04fc2e705b6413a02dc6a5103639dc05680d1297e4f147de805b0b86166c2ce86750ce219e42ab9455016a027c05c80ab2e6e38340b7811108ee50fc145914b02fe1e54187875b251a0cfc20396fd090a096431d865f0c4e287401782691d9e28ca134c6a1298a1abc7ec8903153e53e44ec42599ed20b8a0bfc789091a18ac8b2405b80b603449e294bf015a39dc0bf8269085a06a405780a304b2167c2ce86750ce2155c3c79627005e287410e86050c0e1ef42664259815a016c13480a3015e06a42168e7701a205fc928881b297e3ef49e282990b3616843c7962704b20dbca80830f14aa0aec98091c72a0a206215dc22d2dc206d496786a110321ac42428874853306a433a86710cf2155c1718653043a378c27342699cee02b4068805b02fe4f14a5f86a524a209a414c859f0b3a19d433886790aaa155c2d0878d2c46553c15e80bf004201dc03a836f05da197c31c87cd0f8e0aec37a84071f510bb61ce8ef510665c0474542bd803206c402686050c16197c3de87b5291a1bd492587cd0c710a6605680d100b639dc0bf82690d4a52fc03c9737017e00640d88c5b0096011c02682990b421e34aa782bd09360dc41b78459089e0bfc1e442bda4a2452c18784070577206c7de96e10d421ac415bc90d118217ea14cd3c50b3619d433882e30c16197c3de87b5281509a69e2878f0e921d34185859b0b3a155403c80bf00320bb41e9417fa97e0b3c2dd874f017602cc2cd859d0aae148429584d9021646c47b8973c80b7206c73b80d1297e3ef49e280ad02fe16ec3c7805b085a06a44128315062e0a44149828b22de09642cf86750ce215542ab86050c1618ec3da86f5056e0af415d93db077e5b8212cc1a9278a021472e976b0bb60f1424d952280b705fc3c7878d0b760344a5f80ad1cee1a9412c859f05de016c23b933d05160d24904831708aa004cba4405b815a0344a5f817f0b761e3c352878d04b2167c17782770aae155433c86710cea39dc9e2810f0532126c8ca94bb06e20adc15a8459089e016c017819d143a09a41a8860480b706c402d84dd06a10a6673b80d1297e043c056817f0b761e3c352878d04b2167c177867524a2168440d8fbd0532153418b84070be618ec359890d11825b842fdd05f14e117ceb6d8e8b28224844318454d8b3e155c2aa86710cea49449e294bf0d4a0a4c77a863b0cbe5234b7083bf01020af449987c70c710efe13b802f127a28742428391836a2fda177c6710cea0c5418883bf1ddd0a6600982912e96114c225880f09ba18c474596da84b316ec9e294bf0b1e096413b80851cba5dac39e85db09364654a708371259e1f1c50e8c01005e1ef44334259862a0e44188865f04ea0a4c1e085db0c4a13843d48819232e1bd20bfc0d1015a16740bf842d035208a487d86270cba493472e831482ff206c73b80ad01a205fc2cd85550cf219c433a859d278a52fc12c8477267a0a2c17792090f120a62177c28b002600640d897372ed65bcc18880530e921d34176860a84b3206c73b80ad01a205fc2cd85570cea16749e294bf021e096424d919506de577496780851cba287401787c700b6132ca05425981a2166c2ab85550ce219d42ce93c5297e02b440d82ef0f2a1dfc3de82930e2a0964188808519890bbe3528e7701a216742cd867524a252fc08791b1103602b40bf85571f7a4f14177863b249a197c50e948d0c4a138c40c84530896121426e802f12c625d44ac81bb17ed13760d88291123a016a177c0ad0e9a1d24068859d0b3619d43389251297e155433c93c510360bbcb89937b0c061ed43ab85fe85df004c00c973722ca1bd4925977682ff167426e874f0b36155c2aa86790ce219d49e294bf0f2a05fc99e82ee82ff043c950817f0a3a331226dc5890992489a1e3c49d06772f0c8d0417f898a016a068c0ad01a2170c09b8131025637140bf854f0b2e0cec1e3816111d242221e3c5c30a9e165c19d976b0a9e165c3498dc502e603e407f83c714d6281c33d43c78062) (q (ReplayFast.packedGroup 6 0x43dc996489d8b6612b44908da32012141480384ab113a12bc8e385b3095a24846d1900f2011368e2568da3200a1e3c8094da39ffa13a4278900b20423bb436e86e50ea21e2c167830b06120c0c81f8ff11f923f7482187011b45402e7fe84f109d21b9436e8751059e1e3c3c4901b1dc24064185830906061c047f18fbb1fa2368e02280711b46431a7fec4ab20061e3c7fa49218b6613a437286dd236224843a84a3b89fe13ac80349218b6646c48cb84ad09561e2451d850322fa13ac8058edf201a1c0418583091fc24d1402283331242431a51dc2cf236212b42558ff31ffa3fec27b872d0ea63b741818fcd00e20d7451d51b1895a12ac8d88ff309ea3fe28d8c4eb0a0240228cbc4ad0956400c2759012a26344c425684ab232d24864909294a34b1424ace5197a32e3c342798f0ea32f13fc2768f16a263141c898512b8fea1b7437787bf2255461e37586e50dba00b4011801b0dde00a48958ae3230e253c41b95a51cae06149dd84770516556c88951878dd61b9436e86ef1d0e23fc3ad954f277544ae25784ab09621a4c305858b030a1d6c89595a4a3070e3c23b943a943f287c72b516b9e0656a28a8c27104e620b235bc6b71c7a2b34810514f816e15122d9c5b3227f12b425785bb0b2d3c0e06e93e495a32b448b584ab0d7638d48874ebb830a5692568c4ab1fe92b3635c910e944726240458ab49367158c7fd497b8b423712432c47510d6251c9cf8e828b6716cc4328ad51d7625ec4d985a10b4e454456649b390ca2b542d98689095a3c0c35986b10d421a7c5118ad12822076432589b29e0716cc255890310d6251c89f4ebb90ca2b542d98689095612c48a789031e061ac42d091831d76180a8c1c4ad241d45f62b0855f22ed44ae8958e869e071a84b4d8a2290cb16cc25584b10d16219475dc6051d6f1eac0c294ea90cb12ac2588f028d7b1754a3745b38c7612b425785970b662b344328ad50d6f1af472786b690cb168423a86b3120621ac6e385c312f516ce4328eb70b66288c11d86b715aa1a7c5358ad08b671a842d98ad49d6f12b497848659d6e168475d86b710ca2b5235bc6b7221d3aee2d086731d762b5435e8e4e9d771a2425584b10d5e3aec48187ab10d64f4cad24eb78d1212ac8be868d15aa3adc357486589561acc75d89030f5621ac4a395a51d063a1c0c280d70eb621928bec4af0956537c2c3875b22f7035c8bbd4d11d0d45ae2559002a2a312bc25584b10d26180c9ce85870f561d6c06b87fea29f251c43584ab227f43f490195a4a26312b4255850d09f6427279cc7031e7144b63c5834a87d30fac1f4511180ee4af20a5c14b0121435e02f81530a1e02527d5c0611f553ab603280371d593eae01b820305d6025a7cad3530752232a530c56114c118563808faa8c27435c811901509ea401a308c6111f2a185480846118c2618447cf50fba0460bcc7f250ef8e06431a807c7e5201d39ae8b780ff1cd5435e86b901709f2401286bc50b09e640224a9c73109ee05744a950c786660b948e64e6d80b239b49d750bb88ea445c74350b9844e030a4c0c0751301428e1ae8da8a1330b6c0ab806326ce3c8a844c06b25cd3eae01f8faaa10344fc356507d80ca00d4104809692db54344b64bff980a2ffc3ae8bd2a0ef4aa404b5055a28a4152838c8d725cd415637e850924f9413e3a292d51e4540ce256965a9f5b00cc0ac80949f57159425c4fa98a56189c10e90329f4f1cc41688e8921ee0fda7ccc07705fe03027c7c33323993dee03b804b05f60302496c72912593da620995f89e7f153c8bb428980821c1c144418f83fe05d4021818e9e730ccc173968e9e4b0f04ab74f1d8c125044306c0750092183278acf151e4a3c72797ce8914da21244464f0b9e1642dc85184ff21753c96851850721753c5678a8f2509e242c278ac4ed09f63c52785cf0b216213ac8634f0b899e13cc7854f278eee5a8a6f5c0371bd53c8e03182db01291e762b2803f0f3a4b02785d0a909da42da16acfb51f960b5476d4f038d16180a77fc6750ce2180a77cc64b0d653bce0dd848f17ed3bc6345864f21dd3bbe23b828b26313b1e23b845923cd3aee34486ab227643f275bc90310d6251c7418e8701ae580a754c5b90d813a561c7842928012c5e49d95588b0b126492891a1039e04e2134c2690b6a161235ace95093d19e611d8a6a8bd7191c35942698cf21614341826916320dfc58b87731ce61ad2134c6830b0a153c13486790cfa44743be9457097e17ac2fa8b1f0c8e3aa433d4e95ad5222fa739c7490f291ad613485850cf21dcc341867d12c2257435a8e730bea12fc58f8647217e54c458c8e5b06663eea739c5850cfa19e43d8c7731036201235ac0d10b1a1ad433a8553234e182c88e8eba84d309a42d092f10b0909a62d086790b0a09a439a877310361e42134c6830b4225744b086790b0a19f43b99457098e09a488e87b1101d09a62a782690b35396640d919a8ed31da49b74e538ef21edc4064e4788c6584a712c69f0c7e1aba70dc46d0489386603e8a8a9c2b1a5c8f74dff885649626fbc0371d8d37b616e8eb69bcf10aca174de3832e542a6eec32526dd374e34093b6850f01041434dc388da53a26bec45d00621d6c228834c8def53b437b4cfb88e65242675c04527093316aee8de698df06d46754c5b80f6) (ReplayFast.packedGroup 6 0x38c79443bf877e227456a46eb8eea391236ecab50dd61b9436e801b0dde00a44c4837d07062a749dd831d1b9e11fc3ba810b06992ad67768afb030e2ad278ac35511593c4620e87ad08d23c42776ceed15f611a42e7802d0046006c01487ad083a061c4ff90e515c61a14788c8f92832254421f922e9e17023476f8edd09de3b92776ca79070626241ce801b0dba0a8c57d86eb0dde1efc3d68fc5030e0ccc4ff903b0efe12bc255869b0b9a03f42c34e2d847238b26f7c0fd0bfd288e3ba8f769383441453845cf944627040c28def0b9d388e34d80fd04a537be0c284b109561a5c30586dd0dde39dca2787be956b27fc73b8ab48b9f27fc0c685cf15692bbe2408252949f03ec2ff45cf949e173a566c49d29a92b1634d9494949f12ac25887bb0d2a182a511ca23159a2bbc527865d15a9293e52784ad095637bc20e8413156a2b141c78df91c46173c4ff4a4f8dca1b7405b80b515aa293c3a8874308463f9a74dcfe11db613f47f34aef959a197411386e50dba12b42558ad50ca62bbc2158a4f0ea21d0c7fc90091ceb13c47724a23959a288c1138e750856197456a865315df2b1437284ad0dde12ac57787d50f863bac80084f1202139d656689891446089c32e8a4f0dca1b7456a8751011e1d0c7724a23944610747178e750d2a443a73ac39d0dba1bbc57d87bf0f5a3fb26f7cedb1fbe13c47f04ad1871610343e1942c959b0efc56a889d1312061436e86ef0956022c30487bf095612c434a8604947708e434e910e93db37bc74d49a9a15215947a549a188d255824abc4ad2026368c277903692430a2c1e748cba27a1aca16ad57d05a9227625684ab0ba6453a361c4af09565292346c68d29051aee18482a08d7323fc4eb46b795b6061c4f643c5847619ea1dfc3bf0d7613cc35c86b71b460f1235bc3bf0d7613e435c86b709561e3c7fc46bb89561ae42568ff28d730efc276850509fe12b46d190088d6f0efc25684ab202613b480145cf830e2bea2d9c6910d8516be3818f8e878b12b425583c52142142c84e43c589f213cc85343bf877e12b425585b3059e1adc35c85af0606173c8418f0b0b5e1e241e292bb2159173e35b84eb0d72173c85f84ab0b5e12b43c48f0a8b9f1adc35c83bf0b6612ac2d7830309d6421403883090b9e0b3c417887d121e498c86046b9913a16cc1df86b9061241ec35b88cb00e222742d986bb059e12ac85890cf105e21f4487926321a1232e44e83bf0b661ae4181908c913b1e3c35c482f86660fda35cc6b920451aee35c878b0f1a433235cc6b709de12ac7fb46b7895a401a2d9c4ad200e13a437286dd0ea216ca2e7c4ad09564b247dd45b38956408c2778ff68b5f16bc85284ef217916be27a84eb21550f1686084eb215d0efe25584ad078a16bc1df878f1e290efe1df84fb0a22141c85043c58b5e173c3c785b30789173e25584ad1e2916ce25684ab0b6613b427c8f128b5f44c42d743c5895a12ac1e245b39e1a141478d45af895a12ac2d78f111e3213ac78f45af895a12ac2d784f70a06427a2d7c4ad0956429427890b289434c9c7f743a9893243c2137c68b292506262e79232830f12b425585b3030e062413785af1c7213ac35b426f84de062425784b10752128435c867a894312b451d8da30c250ea625784b10d7619ea137c189095a404c8cb84ed0d6e40b20c4cad1095a12ac8018ff31c6a13cc5668ff6830f16cc27484ad095624846d1889d1fe63fd47fc84fd09f23b747fb88cb07521acc481886b128e569487e8e870f56061c11387e51fbd061e3ad803b030a035c25584ad1fe61284011801b017e030c0b28f55066a01ac0658f9b04de20bc0c4818713523bbc4d0426f84de09b47c343a99196227425584ad1fe616cc4908da31ff213e47fb84fd1dba3fd427484a10046006c4ab83a9144605947aa806b01963bb406189c11f363ee47c0803b1ce93ee600d80230b6613a4255889d095a3fcc4908da31ff213f476e84f91fee0ea45118eed01862ad446580d70bf2461a7cdc891110a39c46de8f879f9a0bec7db4eed8956089c05a8fdf05e6293a1d4c89d095612b47f985b31242368c7fc84f91fee13f476e82410fea0e747768f81031a0ea44e082271fbd3bb6016801b044606ca1d4c39d0dba1bbc25583a90f7e3ffa465c89d095612b47f985b31242368c7fc84f91fee13f476e8ff509d2008c00d8e831e6621ac43981671206254495380bf0d6643f47c0822714460ea47ef489d8b6624846d184e90046227427884ed09de405c8118ee51dda3f9c46580d702ce3a0c953886b10e63e1c48189510d6643f41d48a22919716cc44e84ef1242368c274901709da408c2788ee51dda3f9c81b802d0046006c0148f3b007e3efc7dc92a7266602fc7c38f9b03f605d446589030d66288c571839d2255232e88388cb1f9d3ee62d989211b4622742778f3b206e405c7ea83351f713f562d9889d09de24846d184f11dca405c0b28f5d206e3cec7df803f09da00b4011801b005229b442488c91f9e240c35985b715c53f3e4a390fd0e0a12f27dfc5651f731e348174eed8046006c11380bf0186059c0b2830505fe3cec7ae8fbf1faa0cc47d3489d8b6624846d184e9095a008c00d90052012142437e85051dbe401c44e8fe1044e02fc061816702ca0b3c18282ff1e6a3d5c7dc8fcf1ce2))) (q (q (ReplayFast.packedGroup 6 0x40ee0c2886b2b4940de87590d8a05f118cb1b401ba1e2006c8d0500f8916571c12d500d884a11a4255500b90d6251cad2910d0ff5400e3d6841d162d3ffe2818a868d9f00dc0ae84f70d9d029605880a5005d3ff616d926286f700e4281806306f53fde19a80e69fab0334027801a9f9f141c9c44fc5a1e2112c9034dfb863a37ec8974ddf80d2498a56ac05f1bbd217e3848ad523da41720a5ce7123e64f32019c05f0066052a1c6d01f1ec2054c775417782ee0f5c1c6885f03993efe4a2894f21d620dc008825c8983130408185869f7307440ed873e9f5b15542cd4f9b82c6485200dc01b21e5161600d8584852b006c14a40ad803602b2475c01b11d53e3e00d92ec901f006c4074f87803654627c0c01b2df93db600d95ee9e97006c9e34f29803659220f3c01b03cd3c6600d930a9e1b006cb224f0b80365742776c01b2b1d3b2e00d94b09d5b006c9704ea78036487a09cc01b0271300600d8c009cff006c93f4e5580364e2a722c01b25f538ae00d8e2a998b006c6624e138036384a716c01b288d384600d94e4834f006c0d34deb803653726e7c01b29ed1ece00d87b29b9b006c8ab4dc5803650e26e0c01b1c211bde00d86f698b7006c62d4da380364802674c01b234d20a600d88288deb006c37a402f803600ba5e0c5031cfd2bee030820301212bd60b2950295d3013403c852109ce29ac266405580aa41e235dc04b0d752b6e67483ff05892b5601b8061012d2b2e0aa8120957b013c6754ab5a446181254ec07502f24c540fa4a9180ee0c0c95f4a879d1e47b47d64a7f80c637aa53cc4270f7d29a617f90b894c75b8c45d4a458e4e4f0251dc4f71d5928c60a883331d6528360b38f5e830305344e8417d82fa060422590dc940b0994317859c93f3122c2338683127a091a4f9c41b095527a62ed864f0c0515c612986050c0e014c38c85710999278e2fe91b893bb006c249831d071e442c884823f1afa430c01797232c1d275e22c844f0791274617483311ca91cfe00d80ed0e7d273600d80f5262d271e212841d17811f5e00d87d71b99000e6e0800323c126562149312931f23044c4c4671ed125ee09994d892f33db4481496d826612648aa496188c6106c24f495785d62a42361c64b0d850d967ed904106ca3d82465c0fb068d1e8e4718ef88f3b04dc1b743bf8c961aba00dc26f00360efa379c7010f391bbe27a850f1e191b962128a288d87232c6e142a385460c5a35cc5610abe3cf235bcff50f464062258c0b702e112be2388335048d12b6b2a9170895728748768a7085db13f4787418791c2241a016d44f0bf240b200dce2d0de6006a011d1a3093d006e00d82ed08ce061c341802d095e12ac5748023120621ac12380d7095a161c2c585cd0eee263ca678a7e895b0bb40c3801b0d262ba2014c05b102d008e23381870d0638944b68f69117621ac86d818512f612ac25886b30c76454a00dc2ed030e1a0c01686b9003625b4243841314520374256401b8ab60bb4233801b0052206c35b80230dde1b0c08886dc8047206ca20855b003600a401682ed08ce1adc011811110363da453486dd81c63d0a011c81b2476116c01146b790360bb42338683095622ec43582470d6e400a22dc81b2881008e7b486e5004645845438489093e108c1be8a4508b625e235cc2ed08ce1a0c7128903121a21ac4608dc71cae1ae440d91af0d87206c3778a63083a29c41938a0c8d730bb40c384ad9462263a176c02d05da27e43618903121a251c46084ad0dba281423488f92ab23da44f187ab13d206a474a898908ee1ae44f946dd9462206c36e89f3003600a44b0810b0f0a275c06f8f428f0b206c377c47f0eea58ba36ec6ef1b9e4162256c67d0d021b7450286ef0ee6416440d847f10150bb64ab802d0f0a27a44e38a051036265445f88e313a212b4258863b05da18ccb9381b521b227324e8c97b0d65271e25584690d023da445d8947138d1e1625684b10f09255e01684ab10ee43ac4a388b91202255c36189f9132a206c5028681138f23e4aac89e30f56194c82d46c39c4a4fdc33e86dd0b421b0c3408a04932b1b9401191ab247627a44ee91611ed2118c23289e313ae0df41bc896113a2116e05a845a92af43ac48088b910ee21ac01684af09561a0c0c38467048e38947b480d712da206c753900328822af435bc56112ae1ada4b6c4ad09622bd4565878583be1e12379c81b095a008c25780292476167c5188113028d1ade255900308ce371c72b85610aca408481f877512d900b6016881b1c9e443c34a802d8de612b4016801b095e00a435b8187138e167c6e28a312d8644fc2da898f15b62ba4085808d01ba3b2a35bc9950de612b4016801b095e12ac014859f1b8a28c4b61913f0b42258435b8da31e1528c62e18dc493ff4fcc4814989895612c4349860a8dd7063410846dd8d0619fc4f943bf956a206c1df8ab500521b7434e848128b2466c37546dd877e1b722e7c47f0eea201a1dfc5cf077e554a44ec47f27f5173e4c489ff0b9e119c00d802d0052008c55a86ef15c61a1c122886b1176127c44e8ab4931328ec55a43bf956a438455a83bf10361b7244ec48b064e28c2404c81b1b9d0efe55a83bf0ddf173434c86c2877f2ad440d961b077e2ad434a89ff0b9e006c016802900462b8c40d880b10121dd42fc8a790222) (ReplayFast.packedGroup 6 0x1b04233801900563aec4e18ad7030a06cc1dd87d124062b1c50c8a330376262470088bb0cc257c256bc4070dbe1bc477887ab0f7e0ef44e1802100561f449018ac703de2624a0888bd106a1fb426c864d15ad3aee10c91d10d821b7c00c802b0de21744203846704f609d43e8917d2406286424f927d11761eac4358ebb07a145f61dd83bd1de1430e10c91d1150b1b7c00c802b0de217463df81b31de108668e886c10ba2101c10c8429085a2a1486187ab0cab119c93e8654950b1214a6a8a188cab2944a518379153d086636f86f10f7e195434589e91de20864a08851b2419174636f86f123da1efc8e886c1150a174490994ea8ba31b048e891ed150a1b7c37887bf003209d4013868b0bb627a477881852b4a21cc4a88e870eb645f48cb834b079a11442bf84cd0ba2042a8bec37f070645f441291e0a5431a242338275093e49f485d8a2911760cd4a7c9196a3df10742098aa2950b1b7c37887bf156e1074542865508ce127c45d886b1de2061470d868723dd2a16a518a84a43721ac90d51ef8d1a2b928f6d1d11322112c23b94791d09474640f91538dce1bc4408949b102d2a1624584870912283c87c8a84a29f11dc50050c595ca1a1c233827904ea091c06b8346a077109c8624f8f8f5622ec81d83ce9d0b57743ab4a0184f609d420749f5a1760cd4514499184f609d4a3b46c1932227d436089ef903e4fa24c8ca010c06264423489ef289227224f7c6c113cb207c08949cf8baa4aca360ca010c06264421284690dce1b7c378827b13f61a0436089f5289238944e48903121a08ec24e8947118223e424f89df09123e3c4ec89d323de0e0c4ae46c19402180c4fd8991084a11a413b827b0d82279474084970fa22724202848b036a4a3a360ca010c0626444fd86c113be192c34089a11de622ec4e489470476480c23b89d311fe29ac4f746c18d0223e494f89511392230474089a113c9180e8e88acd23a2176c32989cf229e27942098a010dbe1bc44e491530f7e277c8f6838b253e3a144fd868b1de2180c33d818528321a144f7856d0d81454e8e889cf229e2794500827b04ea06a41e783c90f5611448a989fb0bb6280495086851e7e27ba8e8d14f13ca104c4e786e70de21f544fa87c31fdd273e500914f13ca11a437386df0de247444fa87d50f863da445c90eb22e2272490189cf0f7e277c8f69044939f10b423b89cf06fe274a8e8d14f13ca104c500848708d247440da81d913924a9c3308e00a54f2804234914f13ca121c20991d1036a07644e4928f13f60864950ca0108d23da445d8ef1128e5172947c6a11c014746500914f23a227ec340928f13ca09ec13a91530f5606a41e884510ca61b9c36f94110c122ba4115515388d2454cb8851d1940219548e8914f251e10b44e7837f06f2274c4ec881f2a2d4a3e8a789e5140211a44ef88f922a725444608f68a29f09dc13c914f0856273c1bc915313b1453e947914f13e94a7e34089c188d210744e088f8a51f4a3c87c89c8a51f2804947842913be47b494989fb080e11a4538865b1176251c3fd91d18d0a4742949c6812e224a4689d8e24a51f22240da86a309162804234928f13be1074700528f84f609d40d483c9089611dc4e983752bba2762943d13f1e5a3cf293fc2751f6a0cccb138ff10f123fa2796c33506663cb2762c3311d8929e636f86f114f149f69cc849ea4eb19143e187eca40708ec901527388ce492a92cc991139227944fa842d15a2277a53ad34d14e93a0624a827704f607ac74047b18d321ec2925c6a10d06127c51488b9117e035c87588e304ba1ac408a85a102d928662458487143148ce24f88bb128e48cc4ef948b13f548ce24f88bb10d61a2425790baa4531a84325921f8d021aba578caeb155a522c578521bab4a484e0c28ef0a01f191480751ef84ee09e424c91eea413118c2328a5e9553268c6e189d8936f27bc4db8dc31551207640e8e66a407127489152019036207c53d948b14e947fe314865e95df1a7457751d9893e50843f751b3a3662a8c20d89aa86370c6c8ec51f78f5a28522dcc6590b7147c62e2929e8ba317449194e29866638a28f7c13306d5418628093309e9341841988f48a3db1eb450051e795621eb457b51e193161eb44b851d78efa11fc1e651d18d1a27ba412c0b51049471ea7c95fa9997121c2448a848a371b7c00c8ccb0a364e1c6ec84cca01f1a8c0de900e8b7316e435f51bb88da58aa8d9c409082226928d8c2390902448a553caa70f5a2b5a8d3cfd91ec5466e24b9122a32f297c3d68a7aa30f26943d689c2a2fb28fc3d68a50a2af12dc13b827922a7124c1b6514f84f63aba89fc33506623f02898c9c308362ada444c27704f62222895c4092ce91d663b188170896115440586710eb1443e73f885aa21b1f3440850ff8926455287bc0af051a0c32879c7bb25fd431615990c4a1db022c5c350d181162d2a867c01d0026042a866c1c7081a1f0c24790fe9c03380412d50c785f655b2852c01d00264292861c1a91de1430634380dd145142fe7f78fe50fba3f9a3b4c3250ed142ce31e85a90d6542c60de864117ed42be09a8264a15b045499e50a59e3204b4132508d8c821aba842d0f12b2a38aa841c7cd0f8e1bd283dc6411c1126663508998a0bb120434e81ad2991416e18e80ef027a51d282cc54f2bd1)) (q (ReplayFast.packedGroup 6 0x1302554c65321e527ce23189f2897b010c25e4aa38a0246922dcc68b0b712a660318ffc8eb3206c3ac498180922602548c54115212a5617f9110951f13d4844470d8d32394a1d5c70d24490a261d58288950b115460046bb8e221aea53dc1011d9529967be8e1294bf1fcc67d4a518812595a523d5dd1e1528fe968944a94470a94637417f834a05fa14ac479052918ae229862a9433118ca784a15892e3c32504c70b2b810e8e20b83a2913f105c44f4a01807a3dca443c2eb110d27a62479562936f10b46eb41b78b6e29ac0db823f047a138c39f802f0992473a4d5d1950ed2420a4d2c54f0b6e166a4cec5db0ca256ba4b8c1b52b5d25be11c8a6a92cf206ca2c470f90365a7a1e6c68112e233fc4b3896f169a1c3c3418c2d079a2f2c0d193a1070633421e6cc7b289211941e649718d021a0c616823914d61c3a4b7c68112ce31ec3878683185a198407e94ad0bfe2f2c673848b08c6106c70089f3037633fca468cee92cf1a043418c2d04722944387867d12ce2d345628dd1035a066c22593fc92cf1a043418c2d0e1e0df41c18cdf19a2195618e91bc879b4394668402380461aba1cfc47f0ca90d6607f91b6868b112c6fa41ef877607bc13c8275068a0f341a590e708c211fc23e809f01ae1b0410c839f06fa12241bc896701fe2674203835914a220948984359846a035c13b82750fe63a0c434887312a243f41d083a706b1259e360898b0d121074514439f8d822a7c34496071d050d161dd81ef068a112c242827904ea0d1c06b875b04ee006401087750eee0e7c4b38a9f151e25bc23486850ffa0e144a88a3d1182127c203830d2c4e1d3c20e80bf13222a0a4b3c2770032008413a837d06f2262c4be896708d21a143fe89e912a2230424f8407061a02fc20e899112e10e7e13c8275119626dc36084b722ee101c54f837914a220944d243458eb600c413c827b04ea594c3bb8a01119626dc36082190d0e0d1454f8a9922ee53e474380d71206253c1a3883708ee027c554929f1c4a283ca6a8a94868b09ec13c875b0062594c13a88cb0d82119c13b848906f226ac1cf8a5108ee0d1404f962b138602d4a55878b062128063ad827b04f200c4b29877714020df44d5898b08fa0e7a500c27b04f200c4b298a8f1402117c23e89d8873f12243ba86c108ce08d43ad827704ea1fcc74390bb128a253c2038837229e569404f839f074a0d66456835506b2414a4dbc27504f2232c10c86c100320084015802715ca2a3c57191771d0e12241bc8ecf01ae253c5238407106e444c41289b694032a7c4b780dd22ed27a61be83791316259c23486850e9e1ff4b138951080e48ba4d5c75b0062448a4d2c4251385267600c80210056009c51484b70d062b8a4aac42d1321232e23e88ca83df07bc51c8379133907be4aa827703de3f2c7f5835d133b0eec52b41ef84f207bc532915712d226742499444933b07bc53284272412255452b8489093e22ec4a38a5f092e480440b41ef934a267413b802100560f541dd8a570eae5a6c50481ef03763e441ae8f9c934b10ac2168a652412297c7b488bb128e22e41c5848704ee0eec52b92011c9a394478a8fdc92ab101c209842514ca26748ab882512d1222601e8da723991afe7ec8f508d1b01b49319041249240c225bc68714510ec6204838b0761042608484812362195424d84b68cab1dd41e641098776042231ac49b08bd0eee13b827907750d3e23f8a228213052400c802702120d3c25b45d18032009c084c10923ae54e21a7c27904ea11fc3ba834e8b972ac45168ac115a22baa28dc46d1b8d1146233868704890ef610c8af68777126c1b6426b8c7a382204fcab70d82027c8f78aa3090e4a8204fc6c104322ac455b826b0776125422883bd230e10ac51f8e8104ee09d4556863f2a3a5a1404f43bd8d8208645588ab7077609d43258e8107791146360821915622adc1dd849504ee09ec13a8df107f626940f5864b077b2ab49018e09090653e448143bb8d8208645588ab704d61a0c8fb848b0776101c3f3839111110eee10c8ab10d822adc13591f709164a82135c68312aa119c13594eb2e2225144a7895121d6238c4608e251ed22ab45518e81142a122c350922904ba436403381751f7d08668e8864f0432474436083bb077a1144861827704f6172c500851b04ea17445328a1f0d1a2aea2e8c467090e57e47c7927c8b97172c21284131355172e13b827b1402146e22587d107f9114610c91d10dbe006401586f10ba20ef41dd914f0d810ef61dd821923a21b0413d8275138618d42128a85077a0f2c1e4868b0c0206142288467093e22ec43590c50486035c8b344518c6a119c53d849f09b622ec572886b0486036c4c585cb103e1afa1ded1d104322a1423b8a7b08a208644e1842523a218d436084db14d62b921ddc21923a21b7c00c802b0de217448e883bb0f821a2c2ed930d241a146c8e089e8877708648e886df003200ac37885d10d8247441de8655090a0eec8be8e4b224519562038467093e49f445d87ab24350ef61dd821923a21b0436f801900561bc431a83bd0ba118d6245848714663a0456343bd880e119c24f88bb10d6176c31a81b5077a109c0f58a331c02198432a82450f56484a1dec5db0c6a1a2c13c8021005607bc11d9203093a19ec1da83bd0fed0eee203821923a2) (ReplayFast.packedGroup 6 0x41141e78f6f160e0194114924d20210b467c4800d1fb60aac16883f71dd60c0c02680c087ef18ec04482e702ba14341058b4516160c0411942d19f12010427485390a3e3bac80882e702ba0aba155c04102920aac27485390a3e3bac80882e7055f36bc82042ab855640ac1578eeb060604dc70c42af82921684020808905ce1434105817301324a3441e903d22da16ba155c1490b4214d49428eeb02e60b9c029928d178a40f48088703066628ea14ec20f041240ac2fb8f8882ab05547f742839fde1fa481585f502ab1f9482240e7842e3e2201ec5e526f10036725800d202200f477580e7200230cc81a81551ec241041ae8283029205844e88f408507039c800803d1dd6003480890410506407c7258c33206a0134290807904fa0a942918cdf0a1640aa0aac03d1dd600348088e4b01ce400461990350506407c29082d106b639c40c08155111a3d0444d928d070e0ccc81e4283807a3bac00690111c96039c8008c33206a1bfc1688dab208240f41998753053a3d84738888b123e45b494a875f0b5e0a0c34280411e21039e07382af203d039e82080e71ec200f4775800d20220b4439782ab14c23d04023816120c640d429684a085570aac0738f61001a404401e8eeb05a2392c274850109fe40d481587352672250c3108f9f26f201b46f2832906660cc481e8f410b064952155c0e71ec21c24022803d1dd6003480882d11c960524157901f02b63d0402382ab0b5e0fdc81e8329242a156c2c1857320821cbc675906109fe40d4815938d26710aae43e890f20820abc80f80e71ec200f4775800d20220b44397835d19d6498c15584ff00da0f548158fa91f3d0abe0738f61053b00342c9901081cf01140069011007a3bac03c82d104fa0a9403480e71e82011c157814902aa407c293904124c6222c8b685af207a1e2c81a8523053a40aa157c045055e407c6f6903500d20b448208de5066615f681e8789208d0abe01e8eeb01ce3d04023806905a2059c820872f24c6222c8b685af07ee40f4194857d021a03246dc40e780d20b4475493d6807b00348088037007a40041578503203e164c0738f60855f00f48008037001a404407382af1ec1039e0a880e689f32524820403d80c60b4401e90350e523a0401b888b121e45b47268dbd0b5e13a47a0928d207900f601b8063001a4044168851f007a13e47b0835b15aa20f441d916d121e16bc156903d0d924a349968f4089f3003480882af8b26407c6689040807b0034808851f0e6a018c168803d1ec2164c80f904102ba1434931902b112217dc4a188411f1233247cf403d855e40ac286803d203d0abe0a8800d2022147c39a80370bee250c7c48f9f03fa0a166fe904081cf0d6c16880e70b5e40f414290350f16410480f82878a0629fa142c2d10e5214246d4890f1c99039e0318ea8807b003480885931ec20b449c18f4120821cbc98f400d85a201c427c8dd7001a3bac27b84f109f6407c800902b27063d048209263111645b42fa937d208900366eb84f900e20b440069001008a13ac80f8e81111645b4729400d9bae13a427c873100e20b440268e610ab60a140a4803d203e13cc81585f50bee41147c48041050e21f4440890f10923a241578f6102c201cc7a0833101ce00348c281fb01860c2c20b8fee850b13e46eb84e9009a0b44142901f09e640ac99992450bea17dc7cf8fef208a3e24020817503fe4612142c4f900e20b446d59383207a3d041428ea990fa243c740d263208116b60ae85ac9ca716bc728c78b207913e66eb90350e620b4413e82a509d213f427a84ef09f23bac80f9001205600f4728804d0a4636f4039887d1ec2243c7444e51a06a09f41528f411ca213a427e84ef09f23bac800902b007a011c2bc8523219e49dc34b847d0bee4372726c6ff1c99394637f873105a248b2726c9110e8938a67388f609c273e347604df18c0241126ebc2d11afb4134820403d8e620b440b381651e823d84198803d1d123cbc7d3888b0ab640048b68e61121240d267dc885119a4eca250c2d11afa128403a80c1017e0c2c10b8cfb1fdd128680882d109420c2c922902b1b4f18dc3088cf289433e7c16884a09afb0b44152807920d202fc1858fef1afa3e7c20083d916f24104152835d19d6350c80f859306dd33ae168904d2022334477580790e5e05240aa815b1ec23d040238cdf2002418c81a852d20d202fc1858fef1afa3e7c992888b228a45b46754d7d842e33ee9368f8899bf01e413e82a51c9630cc2909035018202fc37f8949061e086c0368f9e99a3057453fca7f18df47cc54c491b8e4609dc0ae850f1b5e246c3a2901100c224647cf88411faa02647c481fb0416415c313902a985b0b3c17d83431fb649546ef8f60918b1f947f744b58abe1c8c28086fd096a1d4c96e88c4950f1fa47f74957950e255c7a08fd51f1124ee2ee8f3e8aff08e42ed857f1d551cee34087ad127623e232cc4810e7515d634587510cb23aa22b6c4cd0aea15b48f24c0187824c725e5c0390012496c41e809695ef00e428392d295cb141c9df4017802e004c0fa4ae380964d0256bc23d1b8a35f2563cdc3227a41ea560d0730b192aee20e80228403119c45c88bb21d621ac86c820104891e8e3d188be956f18ec3034a5188c62942523c493148d2ac634991f0955b38a401844c18d36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ec03284cf006e04847cf8611040a41da090c00d1fb6000c01990350bee40ac8c98fef024237c20aac00d1fb5048638380371bee0e9c17593b481cb3e7c7ea8f6080b3155c2fe4033800618048228033007b1f8c81540338bee000e0729011007a04847e3805900063d840199035030214dc2fa9045053a407c27a8154853b2bd418288c482ab00cc81a81211f8e016401e80031ec201cc0c08537050a17d482286fb01ca404439381550e890a1616782f30a4505560908fc70e3a00f40c0853700063d8403980591f12244c488885702aa0a8406180c125ee0e740fd81611f3e3d040ba8281807606420aac03d02423f1c07281552021052e815814b150d06060199035007a40ac0908fc70302052e063814a83030a0481a415585f63d9c7ed40e5807a04840728fc682971f8c822403d80063d8401990351f12392c77580350296055480881810a2240ac2f7803c8303164c7758fdb00c640d417a901f02ba025441d890f214641020aaceeb02963f6c01990351f1200d427e81550b5a407a0aac033206a13f40a58fdb1f1200d40908fc700063d84820872900c601641ae894921321be47a0903d0b020d0c7cd414b806640d417a8f89006a04847e38155207a1be482087230296404427e86d700ca1d140ae81571232407c7a08841277a4b8c815414b806640d4820872302aa40f437c82f502423f1c0018f611f1206042c98745203e2464420814a82ab4104019903505ea3e2401a81211f8e392c391815510822464142901f0a1e05746d7874520221bec9d7904505f23fbc3f485f520550a1602c852f20561f8c3f490451fde0be46004155806640d417a81211f8e01647c4814b203e36d46f4852f202213a4815806525c5052e17a80350a1e05746d78cc9013240447cf8209272a3fba090c0031ec200cc81a8f890082003437f82e91fb604847758285207a052c489916d1b7a24248da8f4106523fbc02985811f36407c48d904082973bac81a82e902960554808414b9dd640d4174814a850b3bac81a82e9008216bc8b6891302aa40440a5c18102950a0e39190408303143c2c9901e82ab13f45224121a06a048443e916d124e244c0aa903d206a410439187530f0105560068fdb05d21bfc72587151b56407c76090110e7a2ba2090c2e91b7a24242d78f41065240f42c09254800700cc81a80031f8e1bfc174812102aa3bac29085332022407c54792651d81055609084e900063f1c019903505d23e240208ad5108224640a5d0410e464f02090c0031f8e00cc81a8f89008204841af9040824304847758151029640f494681811e81052e17485af06663882090c00d1fb60ba4725804d03023d049468121207a40442d783331102449444d9045070e05247cc88c4824301340068fdb05d24a3481e85af066621f444091d311362a3c1c3901f029224dc7cc871902a9000e01990351f121c740018001007600d47a08eeb02423f6c738889111ae03948088a8f203e14cc49b4121822a0bec7368761202240f48208e6f029624bc274907080070454019903500063bac09082fb1cda40440359041029613a49738e0311aa3d0496187611cde40f20a5c2fb22de3dec73594668243000c775871d006640d47ed8e711116224442388d701ca4044547901f0a6636ac8b78937207a156c7a0814d01963fda072c033206a1c7402c852122de0a0c03c830525b60a7c15090510bf6368c1dc93f880071c7402c8033206a3e24725815105ea039410481fd04163fbc7cf902b00063f6c73888911082435c791901f09d215b2001c3ed05f24e5404082c5059640441a9872109fa000a072c2f51c96052c7ed80e5024240449d7851d05f20a06543902a8243039427482f5279a20ec8e9805f25cd039617a93cd1076474c0a58fdb02a2392c8b780e520221b5c547903d0aee407a072ca6b1cb900ce7c48e4b050a3d84155901118663bac01a815100663f6c00682db1f8e016427980831f3e07f40ba82a919923fbc41e830710ae4bacb0540339c9630cc7758151006a017c0428bc509e6014c7e38f4105ce0cc4065803302420d4c73483011fde0a7474c887f279900ce0658035109e2144423916d107e0394140818d00650aae1428f611f120aac80f93830a623d0401d85351fb61284730916f1dd63f1c16883cf205512869c18f41019605342ad8577094240f229ad3831e82032c0a68531001a3f1c6f4916f207a156c250cff7108a249c737904085570a142d08fa2850b3e24155807b00e601fc03e8f9f1dd640447ed800d1f8e00d40ba81fd00ba004c16d82851fde0c1cb05839d208206444479262850b00d44a9901f053a4e0c7a0815705090aae1558fc7094240ac29a916f0bca392c79f4523a1723fba250ce4b05563f1c27984a1202113ce02c851f22ca29ac9bd44a185563f1c2508eeb1c964e047ed82db1f12082c01a806309f649ba250ce4b27023f6c02c83091cc630cc29c8e610d76540c57a901108ee407c27984a125b617ec6d193f88943392c61990111fde0fde16c8d7c85573e240068fdb0556407c9c185930a623d0480882d120560f3c7758303009a2bd21e7c2e7041613ec7488e5085a30cc402092851dd60b9c0ab80651d860c047f7829d11cd0aae7c4800d1fb60aac168902b250a3bac0ae8ec306023fbc14e85f51f123fbc1d28eeb04fa) (q (ReplayFast.packedGroup 6 0x221442093cd1ec200cc8088593203e02042818886806713c483e400782c63f1c02f806f006e001c7758003200200cc7c4804302a23d842c9901109e2019479c8e5082c7017c0038eeb1c96055c0a88f411ec2014403e907882a70bac33b405f806e001c7758003200200cc7c4804302a63d8402f8163119e210c9e6809305ce13c42838fc720223a84815416380de39440038eeb02a63d8402f806f006e00cc7c48737000640047258701276240ac29d9253208a12f49a98f6f0aca13c47e38f4120220144042907882a701bc01b80071dd6000c80080331f12010c725807d0b26410480884f100ca054c81e8f390de63f1c7a0805120f1054e3c5806f806e001c7758003200200cc7c480431c96407c281808100de3fbc4438fc705e2054c03e8e1920f241040b180511b5e05cc8088b010a5208ca0a9d01f000e02040378fef1dd60bc40198f890006400428188871f8e00dc7258f6102e2017c5a28b01046608a42948ebf202201444728f408103407c0ae8eea80df001c77591931f3e018400190010a0600dc0198f890086024c41e914526a641140378f411e4a4ecc7e3406f80064cbc8004037800e3bac0198f89041207f47f791931f3d001e001900100663e2402187371c964b2c7e380371e82001c7b0806f1ec23d0480f814f000640042b080cb0e120cc4536816f1112212417288c91fde3a3c92284ff205501be29f878b207a0cdc00190010aca010c536884b110a494c1449044800f00dc7a080032002392c9658fc70e1201dc54587372ada00cc7c49041000e407c3c5903d0aca4b0449188cd0979001e19880032002056c0039011267214b4aff92ae806f000c8008e4b25963f1c384807715161cdcab6849307aa00cc7c4804702a600dc1b38161198a41a49a580bd202213a42a081d120563e7c037808082a714fc75c4037808e01dc54587372ada124c019901f006e1bda040c611178500de02380032002392c9658fc70e6e55b403b80331f12464c7f793cf202213ac172926c80671cdc13b80330c1e00dc7758a9100ee55b4024933920562a2c2498611042e260473d8c5b21e100de01b901f0006400472580890072140c0408f9f00c2054c7e3878700aa4eac7f7807d208a080c1c68705012620f48a284b90abe158481e8b991e81054e1738037203e02047cf82051fde018400190010a0600e439b8e4b1ffe3d0402781531ec238649af836720820fa40ae8daf04923acc80883291d26489a0a9c0032002140c01c8153012a20f48a28bc10af9081600190010a06080c175885e810300dc80f873704ee000c8008e4b02f2464c04093691fde01541a982f11f8e0814808924d2056083c14e8f611faa1cac7a0429d80064004281803900be054c7ff80971e8220ec027884d256a00ba102ce4b010201547e391931fde0bc40019001006e407c2818039011209dc0328957071a02540e6d25b1079015e41e916d00ad00ce01b803280af000c800878b207a0b9c41740378f1e411a019c003200200cc3c38fc700ae38645458e6900ee404477584f105ce00da02bc003200200cc3c38fc70e1201148c98f9f00ae3bac54a84e90a5a4044037906d09a1015e80f8003200200cc3c38fc70e1201148c98f9f0e6e392c030850300ae3d849af836707d20b9c500815d012a3acc7a0883d0652033402782490e49015e0019001203e140c044811502a6015c0b882e7169200dc26c901080af0b9c80f8153022a000c800850301120a72019c00320023fbc0198eeb00ae0734102901f071a140c178829d82e22d12102c1cd1ec200cc7758fef0006400472582f1040a404404280550b1e3f1c14e85070bd240aa14ec78b207a017c0018a3120010816001900109e200e456a883b23a64a2482041cd80ae00cc7758fef00064004725807d1c32015482082f11f8e058c80f85930f16404481e84f100ca1cb441791d509a9058e00190010a060574758405780663bac7f782770006400472584e900ae40442948525010a4a8c815901f00aa0f54178820f1f8e058c530815d1e823f3c7ea883b1f3e21740308bcb0399058e00190010e123bac1078f6100be4d9202bc0331dd601942748fef0006400472582f100ae01f402a90411f8e1cb438484d50d9e2804469901f1e8245148b681631579015e7f780331dd60bc4274803700663bac03284e91fde000c800853b2056134446988d9228a210c73e8df7208a4eac7e340379dd60194001900100720e349548094806709dc03b804915160d4c019860d02f22604274852d005e0524094901101923d8403588c709a100ce03b8a8b06a61cdcab684931c964b2c7e380491fde09dc00190011f3e4c4c1ff8395005e032401984e90a7e14b480f901100de00dc7b080cd1e820b94530403789a223544288aca8067012413b80770e6e55b41ca802f1516392c9658fc7152240ac00190012696030c09490ff00664044aff93388067133c276863719e635ac13f8d24800700dc7758033206a000c9428fda8007015c0018033206a17dc81580371dd614e4102860d0c2218dc7cf800d1f8e1e1c7f782d9144508160199035006e3bac0c0c309024300347e34057806e3bac7258c33006640d201bc003006640d42fb80371f8e1e1c8158fef0c021f9c82240378006015c0199035006e40445e28154806f0b9c00185f72056) (ReplayFast.packedGroup 6 0x40ac2848eeb0946392c1368045007a08741118f9f1f1205d48da83a510fa220c4878859264a063c7ed82411cba164c2c78f61271a00cc0338f411046011c0b3857b0192042a01ec00d09d2000c8008007206a140480f84ef202214247758079141a3d04019c007206a000c800800d0a02407c277901120821bf40194037800e40d40019001001a14247758501203e13bc808904100f2141481584e90dfa089c5068f4127c63f1c019d32d0662220444d8e5f00dd00360019001001a3bac01c8097000e40d401b89111232474c4208ad51ec200cc2c9904120221c8c75a4033812e00347758003200200e401b891910822b547b08913228a00cc7ed8277000e40d437e901f02ba06e404a80991e824104030891b1f3e3fbc7ea805e806f025c0039035000600dc8004033800640040068eeb000e40d437e806309f100360198007206a00f47ed800d1f8e00fc80f853d029500fe01f903d007a3f6c0068fc7009609d400390350e52025c00190011d7a015c6f68f4120223d840b080cd1b5a0d0c03c9255244e160c14a403f800e40d401e8fdb0e52025c019800320021bf43a28913122245147b390110a4e407c7d7800109f100f600390350506000c8008097000e40d48338007206a000c800803f008601147a08f891f8e0bec9d58761208a40f401e88c4812f026c04b8eea8137001c17a9034812f001c81a8097013640f40638fdb00ee41041678007206a392c3b08717009633647a082a120ea0d0419e82f30e7a3fbc80883b307d2380c95583691ec1031e00382dd2069026e003903505ea0ba41798eeb1f8e3fbc01ec0c7208a410400390350066026c80f853d0079026e0039035000612d4800405f84123e22019c0331dd6000c8008007206a415402f406f8b263d82034c007050640d202fc913000640040198eeb000e40d417a80368067000c8008007206a01bc0198913006f4b5c82040338006400402f80371fb601dc01992bf1f12010c0038a6f206900ce02f80371fb6001c81a82fb1f8e0bfc7f787e5208a00cc2fc8f8880bf001c81a80371fb640ac02f82ff150d017e815805f00de001c81a80691b4e4b6c543406f800e40d4037809785d23f1a037c0371fb601dc00390350006012c17982851fde031c54a860880d300dc7ed8077000e40d4034806f01030ba4142804b1f8d01be01b8fdb1cba01a43138081254639a40378fc700963dec571943f132a0a6a037c069006e3f6c03b8081257e3e2473492a31cba189c0378f41008e29a47f7931319c5020601b8fdb05f63f1c0378f412082001c81a800320021c8c96b906312223d84493835f0da101be00390351d2e4102034d02b00d200dc7ed82ff1fde001c3f4903480d340ac02f80371fb6397403b92a32bfe030a02fc007206a000c800804700963d047628fc6806f001c81a82dd000e40d400190010dfa00dc8088e652081015e00390350006400437e8e12806f00347e3804b000e40d439480032002017c7b08057006e2bd47a08ebd203d017e0019001000e40d437e806909f1015e03c800d1f8e015c81e804b000e40d4394800320021bf4820894925ae0004036891312224cc47cf9145121e156c6168f411d7a407c0b2926701ce02fa02bc00d1f8e012c13a8007206a1ca400190010dfa1d144898911228a243c30a8f411afa404401b83051fde39c47b58f611f3e05847ea93331f12230c8154037800e40d4001900120a236840b0901f1bda3d82019c007206a000c8008cfb2369001e0038fdb024200dc775805f2612404401980071fb6000c80080570f0e031c0378f8880af015c7f7406f8136411202bc0371dd6017c98490110066001c1fb8fda8067017c01b8eeb000640042748057205613fc276901f202200cc7e385c320a1017e01b8eeb000e06047ed405789d200cc7e3871100ae4c0c8084057800e3f6c02b8fef00663f1c2748003200213ac80f82d9000e00dc775804b15ea0d947ed8fef24ae3e7c1ec840106de335202bc0071fb6048401b8eeb248a0524274830b044e001c7ed800320021c44025925726c2030c7cf901100e613ac8208f61203e24ac7284037800e3f6c0019001006e3fbc02b84f10a0e4044815800d1f8e1c4489c4057800e3f6c16d904100ae00dc7f780071fb6018c0198fc70f0e3e2463792e280af001c7ed812100be3e7c01b8fef000e3f6c0318003200200e43c38f8903fa0b6c04b883b121e015a02fc0071fb6015c815924d2022001c92f8fda806f001c7ed80630006400401c82df00de017c448884111ae3b2404b902b04063e7c926803680df000c8008039000e3f6c27885070a064044815901f249a164c7cf82a91ec1017e0038fdb00af2a648204037a3f64042019c155000f000c8008007059e0c0c17e83011dd63f1c7f78039006613c42838503202240ac80f924d0b263e7c7b0820300ae4f32019c0331f12000c800800705fa3f1c38483031dd600e41808fef059e09dc01b901100ca28047a0806f107a45b402f8081055d01be001900100722b547d580e480bf000c800800705fa3f1c1818eeb00720c047f790ef1ca100de0019001000e0bf47e381cd00663e240019001000e0c0c775803906023fbc17e8fc7059e09dc56a8fab1ec23e7c2c98fd5203e29847a040338006400400383031dd600e41808fef05fa3f1c167820902a6))) (q (ReplayFast.packedGroup 6 0xa56234924f2ab1018603f916480ab01540304289832607ba143ca6b1cc10a160a591a082fb153c34d80e7047205f433d42838b861dd43cb427ba1da35b2128c02b036603bc128427988fa481a13bc2d91df509d6099836e806b0584ac84019803200d2136c01915ad092600c89aa836f00640db421980323f52107c0192149082e00c910e814b0064052420980323ee2102c0192105006e00c801a8407006484241fd803227720f7c0191399079e00c873e839b00642c241b9803223aa0d3c019101d063e00c91da830300647b6416580323d2a0b1c0192d25055600c903282a70064794414b8032079a09cc0191e31048600c8a1482330064776410b803229ea084c0191d59039e00c8ea681cb006409c40cb803239fa064c0192a89031e00c8e448177006471540b98032299204fc0191c59026e00c8e10813300640d34097803237aa04ac0191b9d021600c87b2810300646e6406f80323712034c01918b5011600c890a808700646744039803220a2017c0190de900ae00c802e804f2f441ba8bde80432ac433a893e803300641bf81ee80330064b4d8038803300e42e1802700de011403480190f32589c13c82750072232c37686df1036008421984791ba252d2010c81b007209d413b83110172589c203827911961b9c010827b084e125c53c802b080a1f4432f84e70086184c7458aa7205100ae010802b291a07c200cc02700de011413b8021005609ec00c830b03de49fc73b91b3092e0fec1fe87d103e10066013806f008a09e413a80391196052437686df04ee0064186817301fa1d3c26680810f2e205c3bf8497078610ca040c27704ea1e240f7808106663eec7db8ed71f66157c380837a810309dc13a8fc11fae3b9c80c8ffb050e40e2034c0390d22273a01cc06907761d5a013c06f008a1b9c36f86f10102206c01c87bf049e52a491f915b0896009c412842b0faa2062013c3bb0032009cb2594bf0219020687086df0de200e43df923f22a5011602280990d81011604c8467008a02040428275012a07bc1948aad06ea120c8cd83bb23de48cc54f4095812a02140f783290776016c53a409584ea3f240f78331066645dc1de89c30d061b92040c081010b0864410809481030214022806f04ee09d404d830f104a025c04080bb131626144b1929f013e26448a7844b1d09025e05d827502120e7c2e889691e5a025404b87891e7902ee301810912b9026e0fd801904ea009c203842b085a026c30189c913f6277c92c8109073e1a84231895d13a6127c05a8aad117243ac12e811502e205a42ed86950ade044204dc42d0856101c37686e70dbe1bc413a809b0b9602ec1cf93bb155a136c5358ade8177119c1de91e724f9026e233842d080e1b7c00c86f10d06127c45d88bf10d6251c47190db1c4a061404c809f0f7e2bc488d85db0ca628cc30492cd251e13340da80bb0455026640d8094812f042413a80d701c644fc3b9878d295625f204ac39f003209d40138fc903de0cc41998f43207e1dcc08840858dce1bc456690f90faa4a2a022c06f00d201141dd8cca808b02141dd8044810b122400c802b240643e41dd89d914ae268c212808508f606cc541818d10363e2a042c483084e49fa041c05b022502061c181ee80df01a451c8375077628f2034c32903dd018e22b881680c31ae4799405f81fa1a6c09a8fc480af16dc07e932880ab1adc35c89b2808b12242458a0e808728b44de8aeb2e2a12aa01fc5a90bd500f640f946a807311e44aa4037851e3dda01ac1a722bd00ce15a9672801b132c77f4009801200cc80e80350c0217e40064035860e3f8c17e8fd106123b841678e3d1f0600dc01a820909e601fc0418f591f2e04649e640379f063fd40218009059e0c2417e830700663b847e88fe3203a0034294924d1f2e0aa47ac807f22ca406c307924680134c24770871126c2405400487871f06082c01b808500fe020c7e8883302e208ac16d8b00806f00243c3871126c238f4279800d0c11002638893091dc24d8480a8e3d1fc60bc4107803709e63fd400685070072407457b800900c63e547e880551f0500de03f8083106605c41188b0080670c2417e83071dc23f447f18033249a3e5c01b8ff500720aa47ac807f231a1f6c0014037a49a3e5c71e85f709e63e0c03f803505523d62019c3091dc20bf47e88063060e3f8c1678e3d202a083c5728ff509e601fc0418f59106605c47cb823106b60f645829615161100367fa901500660c2417e83071dc23f447f185070072003476440339c7a4c249d580331fa2021483c805102e65cec01b9143078208ac21b4037a02a3b847c1820b1fc608cc8e44033a02a3fd49848ee10a0e4eac7c1806305b64b8c006c83b121e2a6480d400780ce032c41540038066001c81a8003200200342848eeb09de404403c8505205613a40404033800e40d40019001001a14247758501203e13bc808904109d201a403c80331f8e00dc445888d123e4b0c823878d207a1d4c9608f411d720bec9418fda806f001c81a8003200200342848eeb09de40440198fc7009601e4282902b09d200dc3138f9f0d1a3f6c39e8f7b05f6431c73480c3132a50fc8354037800e40d40019001001a140480f84ef202213a472e8fdb0b2638a2019c0371fde003427480032002001c81a8501203e13bc80880690a0a) (q (ReplayFast.packedGroup 6 0x112c409407f8312047c4fe8681140622e429c811f031227f433f89f10d02280c21d869f00fe139424589e72a8e584c4f0411f80fe149c08f90e1030e0c2c0b0869f0952129490f83e91202240c47689472d561f6cb88430b8346061c0b08189130e2b840c4869706160ef43ae915b14ed0ef625184a7077a598a185c18901ae037c129847d14ed061e4c68ae70346062457c867f0d3e169c25184a7030e1ab448188df0ace037c53e847d0495061e0c48af90cfe1a7c2d384a3094e035c0c3411f8a4e01fc0c481a31bf243848ad824f2952113422580f501d214f408f816115ce19fc57c416183121a043428ae0823f035c0c484a30952129c08f8af915c228bc53b87f3046e1a8c3ae88b311ba15aa08fc69f0ac20c2c34f860f09ca2b242b7827f0452058408f427f83a2076c0f7411f94fa2ae40b380b520d6047c13f8a528adf101c1f445618ac228d229ecde30a7a04e4131456d8a7a09922b0c0d701ea03a407d8551027242ba2a8c4a3094e282c1e08a2686171fcc185452780fe52b4293453f9f8a14f609681270055149e03f85270a7a1a7c29f85510abf08dc25384a90d021fcc7a745518a7e14f434f8239131a1394564855f1e7e177c2a8455f92760df455091950f9e0254add4551820615441be8aa08aa30424a5f453fa9de14fc1e383831415150609c91a08a7f0f1c4b244e589521294272453d8312261c0c494ef070629da293d0e100fd145609c926a80ff01fc4c98189137e145434089c50cfe3b444dc4515831226fc25284a90a2a1f042934515831226fc25284a90a2a149eb5588f1120a1a7c3574515831226fc34f8515138a1f0c4d68189137e0fa4203841d134e0e3c90c45158c1e4f544d68515251607ca28ac7f3031226fc34f84a9094a149c30d81c70a29149e25484a711de22bc11b8515a4d6265a220c12d29a50c2e25484a7046e3d3a03fc30b037a01fc4e581bf13ce1254aab443b88c611944f0952f13a90fa625484a70d5e1104480843d087622ca03fc30b037e06f41f4869f0a7a01fc2938a350902145433f8e59144d01fe73b81b51572285c552807f269d14f625184a9094e1fcc34084691e9e11047198e3f03fe17dc702407f8902513c03f80ba8a771a0494888f881cf039c79f451588c6106c220c4a9094e008c22084431e9d061e35781870acd01fe03f84a3094a3fcc2fb900689831d742b5430b87d21294254869f0c3623c448286b30b421abc340867f0a7608e418588f311b6128c29e8a3515ce017c4c6851515b2153c79f92970982039e2ef80e68a7b3b442928a268a770c2c34f84a50952186c4788905243e280c29cc32713950fa60c489fd07d20c2c51743e983121274101848115f211f453b925124d601ec0da83e9158607841c1898703de049c29ac081245514ce0c281ad033608440da81188a631254101452f8116261a296c185158914a6b4d895e8a4f06d49354525a4d644cca27821924a112e625484a50971148e25184a722d514862a8802e89db56943448f64897b196c25e41898b92062440f81130b7e289c27686c68a3b15fca5444f989f229aa280c54f22f2176c11f823d0a02077427194108a03026401584c90c0913e611e823f0946129474e8e8d09c613ce264802a81231b54007800b000a1b340c88857106220f449a80910f5e108c3f844ed8c76062432d864f13720c2c56e44e5838e45c48ce861a89ab026c13243c7acca0f1a25ec81f0b6506262df920d0d1e06221ddc489091628420c4c65b007a062434584bd1362264c1dd89cf12b512f6327881f007a18ec25e89f70616044c4e544bd8312193c345881f247618ec25e830b09aa2b644e783bb1319135640f8113103e48ec0c48a21077625942ea84251422122425b90bb0ac6119c2ad84a3142257b42448375096e42ec93e909b2152285c50580d70eb61eac763916f0bee4ab225ec4670ab606242528acf152e2bcc1dd8489084a57b44c18375096e42ec93e8aaf0baa29cc06b875b0ac626a43d590b704b24dec3cd44b9855e4e9a1ddc5a507750fa625484a50f8626841f4861e896b207c40e945909431c4c3b18405840a20421fec04d00f202fa185c6a30616467450e43f7893a006a1f4c8f5117d0f6626294e286f707ac1bd43cf88720e8a1e1c38f08523aba150c4bf05421eac84b8eff0eb645ec8d643c191fe1d741dec94d11c215aa1ddc4a3094e54d43438f02877308dc25484a70cda21ec12d43b3835e3bc21d3c425073d0e96078810300f200aa1cfc46914e10e363e8924086f71f448c74369840a181c38c94e286cf02dc115436588d21fcc11b84a9094e22cc45c894514e21f9caac43418bb6128c25284d928223a7484f867b03ba074c2628557005505ae05b816a867b02dc117433789b227da198c4692ab21f6c538430b895212940de861a860b1ce45744303851e1d3418b42fd81162e5217dc31d089a0e541a4912100a200aa175c6970102182a16fcd911b390b7621189c685a3153c240870d20ba08e434a867b12761da42ef802f02121fe4ac584e500550b163ba8966855f129c25488ae8557124c98742a988c60634121d5b10485008625f865d0d26068c70a80211e56177c2ee809501e202943a3854a85431a4ca7590fd030a253cabb8f2a853f120434e94e6853b11f407d912085373f7c7f384ef1fc1) (ReplayFast.packedGroup 6 0x1a8c57683bb093e49f485d88bb0f561eb43ad886b156656940458185130e13cc5708a1f14ee4504a1f8a4d06f22a6a0b0c01d0d12129c25487f3046a22cc4a288b9031211d41b28a7106620eec25c8aec80ff1a4c2804059819e00aa00ec059031227f403f801d15da19144df838d15f2130c57081612952456c06b824c8987062402c89fd00fe00745768645137e190c0108ad2871b062402c89fd00fe007457686450af900760c4805913fa1a5c11c807f0c76176c33d801d034648fc75587190a5e0e3491284c32ee615c2261c18900b227f400e923f1d561c64297838d244a176c03f863b24810e360c4805913fa438400ec0590312176c03f863b137e1934569838d00b206244df8ac3082e01fc3268ad313fa1a5c00e843b27ba1eac2a0944f15f100760c48059137e15445178ac3082e06ec03f864d15a627f411c86970bb619ec31d84a3094a06bc219801d0102137c7f0401d803a15648af918f1f62130c102455180b2062403f89bf0c9a2b4c4fe851d84721a5c2ed867b24d6147400a80d30b0515060b082948a5f062402c89fd00fe18ec2c7852e898311f419bc0fb04a5028e0578de7014600aa182c09b04c5016618284c100fe18ec323863f13d627dc19b85bb0bb618cc0e981dd00b21504338855729c6131401545418b76560202cc5db0c6607740ef9727042e0064aa4823f00b11306182807f0c96264a1dcc0f1020600aa182c3b900fe130418290e10c7e2bca182c4c10c76150475584c5060a07740e9802b0bb61a5c11c867b019e52a22a0c4c10c8e3aac91f871903462b64577857710cd0c1675581a3247e1c6411c925d28220c14115451d8d2e07a404d808107b113063258e770d2e08e431d89c5134e513c89986470c7e26c44dd85db0b0a19ec4cb80cf0af6118c350848b0102380426f81b528210ee603f84a3094e1a041dc86971cee192c4d3851d0c8e18fc47c922b21ba26c44dd894d01ae11f49ee88e1133e13044dc451d9cee1a043f9863b0952129c4d386470c7e23e44d889bb128a16144cb823721150ef63d68294877301fc1de87ab07721a0425184a70c7e456c12794a908c2035c3fd894d12a22384460856b1ed21d74533948d14e50ef61dc86810c7e456ca54923f01ae29cc3ae83bc8773093c23081a30d021fcc31d84a9094e147411b86a109160ee445981b511725d4c116451da952035c127844b22b61a042a094d50a3a15422a0c24f089652a42d7966501e218fc2a08a2a8b5f18fc56e4345868a093a010c5c5004116b620482948b1f068416b947303de077404e822a8b0b176c0cd81ad0b063d3404d95990055160e2ed8697047209947e292d90135160623e940688771a5c2ed843a861708e48bc94b90aae0202126c3bd0eba29da0f5c653205901fe185807f031207ac1268af909422bb22bed0e1137d1586577869d2b9619621ddc189080e104c20e842515862acc78089be849b0c2c12683bb00fe07ac2b084a1903651642508e668af7107421289a68aef15fc0d18aee8ae71df489045618cfe08e429cca6b15cd0eee126807f061607ac1dd8539146a1a841f4853d882652345644539893a2b3493589c5084a0fa433585390c52206229cc529146a129480384d9243910ee328860687770934185843b07760fa435085250a790eee20384130846109429c899b135a1f4424b856120764db44cb83bb072114e61b9830a8877093421d83e90d420c2c29c853c8acf587c1dd453d858a206c91d8a0b06ea284229cc525061510ee209841d154a206c8d5424d80fe0c2c0f58af309021a742928a2b0d4209341f4867f1cb22b72126c41d084a2abc88189ba83d707ac0c48aed087628ac12683c1ad36260a126c18915da14f473b8aae83d714e421d853903d60934b4d86810946129c93592510ace035c066809b020604044bf83c112d5159e915849d2b2a49442ed8f4d0101093611c89650d2e176c33d896f0b86155ca5c80810d2e1a041ef824d01ae15422b0c49d0fa24a720f5c539047214f42b08407082610942b387d1092e07ac9b68a1721f2269a0f5c1eb03be265a2b3ce77154915863408561117622f445f8947106a238cb3186b30eb616842d3856f0ace016c3e087910e821fba2b7ca6b1555159e408928b00b6285a2b0c4691ed2127c24288190fa2157e0148aa48a7b1a0436a86d30d9a1eb4801841d11f20a543e2894b129e23dc41a88e3122e1fc435983850b521d1229cc2390a720624234853d145e122c2af898701162acc20e911711f1157e34b81891cee39e45598a7720061f041ba9195153514f60c485db0a7a261c93581e903c649440f78f4d0a6914f624e818901162acc80187c1103114e653581608a5312a425382370d423d3a293c1851c4513ce53581b7047e08f471a813109e50c2e0c489fd0616272c03f89f70876280c0c0c81b102e112c3ac910d030110ee350855e861714a4928814506fa276a08fc4691ed101fe08f818913fa1a7c21d84e513ce01fc24b848b095212945fb86af07d206d4480840711da5aac3e0830a8877047c4e5811f00fe06244fe849d0d3e12a425283e90d5e101c48088ed2d56186c3e081b507b6279c185d36d0615061e47889050d6501fe0c4811f13fa1294254807f11da061cb55430b883a27820c3c7c1023e06244fe8681140619fc4f88e591036)))) (q (q (ReplayFast.packedGroup 6 0x21a44a284af1d0d007600e82c51725007600e8b7329322c3c234848b084a29c445d81af20de251c5c586850ff61ff43d5875b103e16e48a08b85169219343a1953d23b10076234841d14e222ec4a387ad11f2470c342875b1716041c6ec400f863a559a005c81b113900160029251003a0324005863f001e00140a2837d152d0076002849d29aa001411d8a6b001618ec1bd80c90c8e192c00e89ad136226e4209848709b243044ad81350b7a1672005c0c901221a7c002849d10321f0400e86830016400c0498029155d024e00e80c90d06001424e88190f82002c80187d101261acc48688c11312157a049c01d01921a0c002849d10321f0400590030b42024c0a78029140a04d44b94093800a127440c801d01921a0c3e0800b200608ec014856e8017007423380c901221a7c0058005093a20643e0823b15e614f43e387d10f9a2b247b48487117622fc8ec886b11c61d0435985390b42007472b8a7d013e1e52048c00b000a127440c87c1003a03243418235095212942538f4f0d5e1fcc221843d1202008c476853d0a8101fe102928a801f0f04002400b864e001604880c902c2001431f8a2a800b058404880c9003a00143258989132e584450d40058122007406488bb10d6436c45c88a502c218ec2338683046a003c005800509521294253864b0c8e176c4cb8a2100fe584492084d9144e286c3e094111b8e121c20981b512ca0f8c47d85bd016e111c0c888b310ae1a9c41e80931e2d058600e809108ce032434181891456058451a822f117622fc435894711c612343fe86b301ae1d6c2d0939f24e2289a117c091003a06245158989291a286a0c4c01d0122119c0648683046a12a425284a70d3e38247a783e912022434221840711da230430d96ab036a1f041ed8a1b092e4db4b098a1682c30244064869503120584329807f0682289c2d18a2082c302440648189094a265c0b08a270b46288440d84d920250626048801d08ce0324359890d1182262450d9611132e10942b3849e830319442d882a082c3024425184a514d613e4279865112ca288471c8e35011a0ff46d2414f803a032434185a70a45024600e80c90d06053c294843d0d421abc481886b048a0614123844317ee06d448388db124a1fcc04884a3094a0fa420381ff029a27144c6833d15b2058404480b50a2e0bcc5294161803a0324341814f0a521fcc048843d0d421abc481886b048a06142218bf7036a0fa40ff89c5080e091c492814d131a0cf456c80d7022a241c46d84a3094a08bc0b686530b422bcc28087df0a25053e31d809101921a840a787f30886058457985db0c96191c4e28ad92c222b240c0897104b5060600e90eb117226220b0c63f0191053e064863f003a08d425384a901921a0c35088b1129e05840a787ab21fa19b4460809115e6119c245853d093d058600e823501921a8434184a7095219b44398091030a058470d8ab90352192c4e2414f803a119c31d8609003a08d425384a901921a0c35088b1129e02440a7875b1d0e060457384bf259a2b642ed863d15e5060600e8235094e12a406486830d4222c44a7875b1d0e19b443988c10122395c53e80c713122b220a7c01d01921a0c35084a7095208d43368873048e035c31d86090fee0abc48186b10b4222c44a7809122fe053c7438ae70b462b643ca851f0b2d053e00e80c90d061a8425384a9046a19b44398247055e240c35880910ac62b9c00e80c90d061a841b240918302007406486830122053c2948189094612947218e3712ea38ea0a7c0c90c9618fc4dd409181921a8400e86830122119c24584e5093e28a41f488b9117e191c87588e3159e0974358814f1306154605b924a89cb104c20e8abf2a8e2aba048c1fb0fea0324350801d0d0612a4252863f09ca38942948901120624144868443087a23b4435883511822494b558245048e154424f96130fb6108c3ef8aa5029a290c04887bb12ee02d46df4551819218fc00e86830a52110c21e8e25121a2304481886b048a1294254890111da5aac5fb8247124a551cb098550867b197419e455181ae1f040da8115087a110c0fd800f000a12940c8849f10ae101c21187df029a20f42008a4115f625cc05a82b91b6e36c4865816c8a03032434f85008a835aac579452f8d2a010c4024501803a032434184a9094a4204b5544ed826a26920b0c01d046a12a425384ec819306240b08af90d2a032425c44c388ce071c3518e008973206cb3d88168777125c3e48818819306240b08af90f762acc0c480c915da058457c881b064e2044a208a2f0f8244ac56143318bc21ea2064c18902c22be440d83311021018e40b80630896032433d875510150cc60c487d115861f041dd81b506622acc47d88a9117a262400e4331877618a4316818902c22be434a953129ea0cc41028a2f0eaa0f121ddc18924d628bc198c1890f821f4456183bb0662261c0c487d11586058457c848707761a542ed87cd003a128c2798ae109b629dc23f84b9008608143bd880c897315543b590d4866300742338a71117222942438189011643045598ae113d226fc126c65300fd05860c4824d130e05841988ae12a360df454d438d8992039c08c905925150cc60b0801d03120cc454d93a9143e29da198c189049a0df44c3424dad3605860c4801d08ea128c517848b02c2) (q (ReplayFast.packedGroup 6 0x366c0ad8777198258940e643d78926518a117c3d7294608ba2d7c413238d0f5e00e83d7045e162e40f85bf247a1e64983920f0aeb1d3c03043d7870a0df466d422f803a162c1eb822f070630dc64385af1a6108be2c583d70b6200741c2822f18ce33f465f808b27de122c6bb8d8908121a2451490c10aea42ea117c38508d2126c99e9195005244bc08a87c1054a16cc24586a1045d16ce63b8ca127de294465545b1803a0df46228d59192a16be34484a487af162c00e83d70b5e126c1c18c871a6200a494f8d16888f11f422345af88fa0f5c223c23907e70c7424d845f225e20641f987a52bbd0f5e00e8383088e162c003801d06fa0e146ac8c9519b61a0435090e51aa6169c3588903121a251c4609711073e1eac20383d7034224822c5c007003a162c2d793a9070634c48ca87c1093200a4af294711a2e0a945288d1e8b5f0e0c223837d070a31146ac8cdb093a1a2440c80290f8234f41eb9003129e191c41b8d4d2b5216ec3a78fc31aa5162e8a6858a878312642b783c08b17001c00e838306fa456c685458588da091a253c10f094e3d0a2c1c81f27d515f627e8511200d15ee94f8d7081471d3405194fa8aeb56f46cc4571893a0cec2b7c47d2d1515ae304838d9e7e177c24e838c8acf126c014455f8d021ac42acd13b11fd15064358a06894f129c06f80dd186d129e69580db18c102b635088391331001e00380ad003a0df4a518d5a800f001c05694a3094e0072003c0ad2946001a294c183005513e624584f8800f02b42e48528800b00140034011800a004229ec005104d14a629480ac8a730df46a9452993ca11a429c8d53192a1a142128a711176251c29496628a730df400e45298eb616fc40f87968a47122c2448c9489cb11f4142405580aa1ada1f4c49703fb207c40b40ad803a07f405683e927520e0c69843e9815a00741be8d5881731a2474f40ad83fa00741f484e5017207f400e8383015a148a0dcc31d093208ec8ca953f08be44bc3d283f30fa902b624c801d0d02051470e951b275206d41c295e522ba538466682a5056a0acc22781f51a3e28fc00b817908220a5450c82530f56345cac681b9272a02b2291c01d093a206401487c106fa103c69e451f88fa127410140e581ca1fe2272c1fd09ca0072280c107237d13961c1837d1a664ea46ad443d820614d205cc01d03fa02e41f4c37d229a2f9205cc0b9003a07f421e83e927520074af6849d00520df469e44a9891246ea1f4c23b07d226841be8c57188a442c8ca87c109510fa624e868107d110f68a6850087d322ec4a38029087902e60fe8c69181e08ec00e849d24d60e0c69984e5232a0fa489786c322c60acc6bc86e1017112fe25f865f0fed12a6627840f8c96107c39d43e98b4e546c6cd41fd803a07f46cf8c0d197e022c6bb848b12c222e445d90eb128e23e4330868504ba54ac6cc41fd803a103c0fe83e90951145e20892de87d3126c1f48029253e2fc21f4c68107d24cf408a864b29890fa61c1849b00520fa2254c49b177246543e084a889f3121c65544a98d0200a4650864b200507f600e840f1982122c3508c0f070634cc18e943d022a097487588b912c212a46bc849f08ee101c20881fd1b15128e7058d8a881f139427c801d094e1a0428b846906fa103c251848b127a46ec4fc8dc71a7a035c6a98ddb0051145e00e85018706111a27cc01d06fa3252272c01d06fa356a254c46708c631a473b8d78894f0df45f244a593f2056e0a6815b2dbd128e1be8c44888f0df46854443928e10f647c8c4e881f1a049148903128e39dc1eb43fd8c963bca1f4cd331a2e0f6e34089ff24510f5e47c8d3c87830ea48d081cf01c90a1634893d921ba013c066c495050a03348784389813e0bea1a0c87710f220b4454965c803b0d0400e40d18d3244742a7877d0cf6462c337401d803a2cdc1938b9101a22e4a1bdc47705160e3c2074341803a279459b4161884a008a068c01d166e1274340802910322dcc3e087ad083a2c5c14a8b7d21f23dc2049c775047644742a785b52316034200ec01d1036058200ec09306821a845c8837b003a2c8a1bdc48b172611d41a086a117221984049881f102e16fc408849716fa4c8c209927d217628a43d6875b01ae2dcc3c8954f06cb1ccc2ba43419726024c1a08b91003a2c8c23a809329462d9c248836510ee43ac435894711723a0c743849f01ae1d6c1bc91071692553c5b94365a9462d9c248881f04ba04542df930724790d065c98161253e016c5b9422f84ba43ac157416182c206461a988171022125c821835f06ba3d8c6ea8fdc82c348ec5b3409381262e4c5ac881b02c1024e5ac822f01262e440c88b5881272d64232848b01260abe45c8901128a127c0c4d21f0fce5c42049cb5909161a040c48b6706fe2d24157832d253e2dcc3f98465012608dc87588ad21b209741c4811529762df40dd8413161e0a542168ea2855f1a0424596631d9e251420990eb16fa555412e418986ea2d620b0d23b0311024e0b0881b2c36058440d8b2316b23964049416196462d645c98161045f1a845c88191a94606261ba8b6682c31a24245837516ce1fcc238823701220dfc8758b4904ba096c08a943d29760c645be88ad07ae27d20a7c69d0efa44742a78107274218042c540c99d0656f474340939716043c36e40918d12) (ReplayFast.packedGroup 6 0x14442828f0e85ef1a5455442df840a4652042c5cf0eb2443404242cb80b6585a163c1a92bc50a6e243848916c1094623b919e801300240f5c47700b600a4886948d0c5a204422987c7034e0a5c3de83d125fa0f2a0ecd0c11a950416b0a8b4080bb1a0c2524037899204142c64009801219443534009806e0764004805d04a21a4c3bb85b514d6515c72085f5223a07aa128c03700ba00240ec86b903d7523413482510d42122c357890d118217dc7238989163901763c281d900ba153c3bb85b52b760a6c6dd405d806e0764004805d058e1acc48688c11206251c4358fbd065252340f5878d0f1e0b7c99e91950936553408a8593028604f43e6912f040a5b7c165828f0696035c9029623091a132c3458c1c83d707ac30d42df9f7a1e343c782df0ca607b41be86bb08c623e4afc8d4885bf409c81290230ea60df439186f90f061aec494891f29161d7a163d0150ca6523431342998a9e16d42cb405d8d4a169c2d482df1ad24a7c65840098f0a523431d803703b20024134805d0b42094434696df036a0454a08933d22963f64b84425196762cbc3088b3080bb002401b829b2ae601743e387cd05310176134948d0006191c3ec87e104a22e22004d48d0c7600dc0ec80090b4216d47de82c700ba0c7491d9195093645643c787c70f9a0dc49c994272822069c08a813d2dbe178400c84cb015e182434587ab193a32dc2d68ca680bb5234360805d0c5a10c4b28405d806e0764a4680090b6a3ef41a380d70b4218ec3c6878f0c0a20643e387cd034e0d2c314916f051e04542c98dd508620bdcb6f868b00ba31d21a3c64722020d1a314c91d069645bcb48828f20a23c72302c44b08aa12141a680d70c8e0d1e6af8a2906fa0b8a163c61b086607b43c6878f1fd23fac7f3838506fa1be43688723122900260ec829b0012153c3bb8dbb22fd002614d80371f7a002214dd48d063a465424d87c70f9a4e4c14cc1a7013e1b0a004c037291a0a640ec86c10c0a406c00487c70f9a069c04f86c320320b1c2188fd11fc631cc20c840922325b7a004d48d0c76176c8c78819000618c414d844b08aa485c00483468c0b0df49c84009801219c214dc1dd0bb6166c98385570bc20064302804d00a6412214cc4330531076694587cd0f8e069c01b92510276050411d8a6b291a4ea49ed807f02260a6c31486530132076436184310d8d18a6336862924d50a6e94587cd0f8e069c01b92510276050411d8a6b291a4ea49ed807f022618ec0ec86c30d9e10c436685f283b304ec9d4878f0b2650440ec809b086607b414d964d19ad1b3e31d86c308620a64366c0990d8f08cc17b962306950a6614c81ed1fc51b0e3a687948d83191c1be8d388d7734eca9a8c3c8d7311fc40d8759228e204440b889d0b9e40b4312820508aa563438d9217068d1ade40d861a8d5b10cc0f68ff08b97195c2e546a78b76560433a84d921a649043e387cd040a027ca0a468d8d421ac481b89008d171a2c34684ef1ce91a3680485091dbd1a2e7f98ff909fa3b7233bc23d2a8519c63ee901685373a6c026829a806f11f401b85db0d2e389ca7786530346183412980ef0bc256ba337c42d1f4918d618e86348bef2db459885558916391a083c10727410b6e209829484f3122c5fb4251852a2de2085cf0705b641fa02ec78f2b4d00de11c85db0d2e19ec713847d0c1e52342aa80371cee482c86e82790c3607b421982511fd601742718fe10e5a135c46a92c30f021d4c7f487710f120d0c102810b0bee4a6a336c43303da3f92327c5bb241d18f63508dca820f08e434d81070a9e278a313c1ed08663f8a2fbc6510bee0a6c66b461ba35607b431345cb8b7613642e541ed8826186a0f2c1ed03ca00aa316c811221a1f1c04f81a70e9a1e4a313d1ab2d11188602d8029291a20447f8910d08aa1f1c21a809f0c3f0a2c873461b884a10745f5407f8ece1dc403f4615ac620842309cb1312c22dda306c60d1d5518463d685ac8877538c911843a8c1b50ac91f46038fa61f2c49942eda16a2a8c176909c8c031a0433f85fd86fa355a2f7c5a72dbd17ae31d80228bd3118cb2145e5921a230472345e183ba17822dcc0ef0b7110560ee863300f208aa153c415054d00de18e849b232a52343e387cd2726027c01b81a68bc3074c01545d183a6064c11640a58cae00ac052949c8b9748c40ee93968b8b050405d45b196be0de45a04539819636ca253c0070d1e129c00e800706fa451c6ac44a7894e14e42d880070b671dcc34c85b51b92515c0299227297d16c625380070ee61a642da9457000e129c3b986590b3f1804a274539800e2024253c4a7000e167c8a3801d000e0c9c29c459fa1c2001a29cc59f0b4e14e22cfc5b10b660df46a98c9501ba27e2253c007003a171440d84a70b8a001c240869d103620443ac816382c61ce4899935926ba033c2cf45c5800e1dd423f801d0b8a44847a383f28b8b0b14193881b102e125c0f98fa10b8a301c65c81bb1b05171629185b10b4e16cc1be90c1084a2f922dcc101005516ce62280ad184116c6341867f18c108be3bd876b005d0666213828b071e066426e40d181ae03420ccc9d7286655d418f81990055073691a8f7e800f08bc00e837d1ab6528c117801d1b3e0e1467f837d1ab60e0c699800727de362c2438413088e31a434190c11452))) (q (q (ReplayFast.packedGroup 6 0x4dc35b4707808e0442239c67f11c622dca34433988e61d743f98e5701c621a443787ff115a225419c47058b46169c5aa46eb8b46169c5c446d59d3e3452353cd3b1d3e310a334c67f0cd118063258bbc8ad3037c2b4435f8ee24b92042c08506be0d747ba43d986b63d6a1dbc7bd036257821c0d01b06ba3f4219bc0ab02d90c2e1db8c7c8237192c3238be080871b042ab86950472576c27084e30086046a130c41f0dd506be0d780dd01be30ba0d7ccf1163505de34a83d8810b421c1ad8f78805f11942348d2e803309840178369035e00641e580850b4252340bb867d0cc25c5c34084a50c022e3c6c3830b0a2e0dd423083371a5d05de0bb864b084a0e043508ef3004611a46c343818b4232f46548cb1052a16a43d587ad166a1a5c2ed830b0c16327c8b78479070200a20d7c019079609845f18489005e2edc3508c0b08d21444a46929f17f22fbc2098295035e1a5c2ed80230f562ada0ffc1ff12f118863508160803300641e582610c623ef404285a1291a00bc36a8425093e22fc471862118ca48a460f4621884a127c8dd86210d4208040114621997a327c767805b0eb61e5a00cc26117c612241e58c0b0c623ef404285a1291a00bc5fc8bb708264a7c350837d1d9e2fbc0118b0d0c42191c00c8bfe833311f40cc44c3891e130a154c41b05510806341820084c3156c13043e78d4e0f9a30dc47d0c351c0e3b890648d871dc43614405903610121c6c23b07191c0623b94428507206c14146f98012129a01ac07300691bde18e8df28deb124c81d46f386124c22378c41d14bd1bb6233927c8dcf122c7004217842e2a7220bc41724e9010602091848dcb119c0b046d58912121c6a243698912122c6494261810a168c130802f06d20f2c212864b0cfe523488086d50d423bcc3148d808dab523433f8c91196e329c1ba829519061eb40f58c9c81a713640694261810a168c017826117c22ed41e58c0506ea4a7c5e981eb17d9098604285a10b4e00bc130801989b2523400c46298d0218a2366c6810d991b4e24581608d9b11a4011464f88ca0582318c46908ce3192314c46902c3192c0b045618d06119c01143a790ca22ea1b1c41106c5006632793c92b02434c095801886d30214017817789b21684069d48d0c9e4f24ac090d301a6006633a84d9133a194403d801906d218c208dc0810ac1021604286a10796046c25286b1120243ac0bb8e0b091618a4a468d4882ef1a8425286b1121a2304481894717c62fa4234855f0ff62f343d5839f080e11a494f8f6908462f745ef904b177d046e3078085079605dc08d848b074e1a047de837d06ea13441648d2f08c603ec2ff8d748237144408d8c0a82ef19fc1d3411b89161a84358890121d6096c48688c11206251cb6f811b046e1fcc23487fb073e0d5c45a879f074205da1d3c08507961b34a4686a10d6224048758e0b121a23041ba96df0da60e9c69146d38da60022366c0852dbe02b4a4686d304c1021601786cd176e324c24480850c5232f2042c375010a3212366c02f0d9a2ebc36a8c9908d2134424386dda91a323a36acbaf0c961094359881b010a24348d58c7d1182323c23295f88d9b00bc1e586d509121b7436686df8c52322a36ec48900120de43148c7b09a2118c2338ca5184a0a2c07d834b11961dc43b38455040a206236ac375175a2ef433f948d176607ac20983bd17610f2e3ac881b102244343e38205012e0f2a369c1150b860d7c369454188ee53e436a85408d6f16f49e440859036021435b46d796d60e0c68746d5851610d2367c49d026a1b3a369cf790b3a0d6c8a590868cd3157c47f875d0cd24f82367c5c3140a2062017d69b291a00bc08946cd88ca134235acbcd173a287c5f4462988d2134632584250d690f2e13c86b686c7119cafc427988f61ee4403426180122c141ba8b02805f016c01782610c5213642dd859c84c310cc01780090b76136494590d3040a1d2c3ca8a09169d012e0ab8eda805f016c017800903da10ccb70804b022a55fc1b18edb1e62055c2f997190cfe5312025c02f086607b4004804b169e0b3c1e58f9300ce183c7f5835f0da224c4497889311ae498c7e5914b24d225647f095691d361342025d6e1086607b40da95b923960f2c76d81510be65c6433f8278805f49ac02d8433005e1e3c0f4800927b6012a017c6cf04c207a4004881927b648743e687c70d9a434c017874d169d1b3e02d843303d2002424e93db103228143c7804a8d9b10cc025c04b169d1b1e0fb802280970c3c18a804b017d1b0611c966087130c741c444cb899619ea2a0c9470a811aee5b5948b16bd1ae6597948b16751a9e73492f307da18da2a0d4170a811a363cc87970b3a1c2c26c84e10ea11a2e2f09680872f1d340174389857e0e243eb845e87130e5c16083888ce3077c4ce466d813208ca314d5b91339189e34a917888b31c2cb02418388b2060c6d1461ba41616e2308c5db152602fc03a80792821181e64c948b1919137e62488f91879021e26f808688a7114c1fd8397034d18169468ff48bef2ad4303428f851e0c42282d60d0699042e08582f10a090b8680b8fe305c23f42060c31d2b56030402595708b9f0a2c9e591128a231a0433f8c0a8a0b0b6477e44cb8f4e117a252c6810cfe355a229c74d2c9910163ac8404879707b42198f52868f) (ReplayFast.packedGroup 6 0xaf434f86410d5e240448190eb128e287429842bd98421a8436942b78cfe07fc15b907b12061c74435849700521c2215bc1ff0c46287c643419b857a30ba042c7850109048e24383cf1ed1021600c867f010a048c34f86410d5e240448690eb118228740cd80830052309424b84672ac232ba0cdc67f0d3e1904357890121d6287448688c103364ea415b8c490dca314a15bc67f0d3e1904357890310d63a7c36484891a81066e3858c248247001c6348623287e020c6ad84a91af10216042867f0d3e19043578903128e598c3ad890121d628740cd80830052016c22a84970c3e048a0cdc67f0d3e1904357890d1182268448090eb143a240c4a3886b0336126ca1f93a9225e1ae41e882b3070a14ec638419b8cfe1a7c32086af120243ac50e8903128e110c94587c1056e066c26f42b78cfe1a7c32086af1206251cb31875b120a20d44359535056e1aec21296b50b865aca15bc469056d110e303819b891218a2042c007287e170c042808300b606442b6408588d219fc212819b251604d413292110e221224042849f1d9e158c45d8a2908851c4662295ed1a79066e21284690a46127c45d88bf10d6238c914819a89bb11dc26e46e589122582364c67f0d3e1b92311ccc103fe31a22b6cc9503fe3112298cc1511fe30920d8c6010361092e9359251002e01a4125426d8936442418e8477287a509c094826d00de4d247c043d198363a7c64d41b188ee137418f8497071e08eca8781b107a21ef429841b1836206740a5856c8c0311dc24b838f0476543c14b853181964a2a265c4970051112632c877b0ed604821dac3230c010dae320802285f722941d142b78d3e0a762448160840f342c6ad8a1f1889028634b80fb08fa028209fc2b7063a125423e823922420d24077838908be0dac09f82fa840311f429841c5826647aa0cdcc211d3e3282050ce2704a6066c05080811b4650da050c131014205b2061c131089100be24890b08033030c017801900122f541c18b0c8033006424d80c3005e26d4b0f914727da2fe46058bb70dbe104c23486a1253e1b9c1cf82af17de06d40e081c5117643ac435825d022a00448aa836f053a2e9208fcb7b07063472017c11f040e0024100823900321c5c212864b005e1a74240944f22664d7419180cf0936132c33d83b51fca188c8ca402f81861c5c36f8425040e00240178019232a1f04364420780324fb410391470031081e06187170402006436f8425232a1f043e387cd040e00bc36446df890e122c65446c98c96127c26891d9117216843a090eb0f2a1d6c7678d871c1632f228bc48b0a2d0b7e1918df284030b7c0618201164200241c18c348403030c16f801903fe45340048b35070632120ffc4670d061a8424582010d5e008c0ff8bf6870f121c31442df80324fb400c91470032030c0a482df070e168439143878032587c3d180c3070e307c4c48ca8870f030c318842514e10b7e8ca87cd0f8e587c24d835306520c7404f9393059e0b7c21981ed1fd63fa41c38899112e247c49392950d924b1a36acc1f1d3e327a368c6d518691ade34a94f52d3d0f9620883e48d1b11942318b508c570a4418b411fa29a0062061c019229a030c08f862b00122bfc327c383175918ae061811f0032587c5d98413090e48ec40d8bbd0e423b3c3ae8bac889302840b843cba32a11241b7411f8032126c35080c32c3e48ec40d83cb0012047c2d38b1300524a7c58343cb803248ec40d961f09361a840618721023e168c1e5862b0eba122c767802903d9047e33f86b1121a230408f855f08ca3da45fe411f97b6047c5e8462b8d6e2f4a1e5c6b71809030e061800900320f2c31585a72c3e48ec40d83831902121c36f462b8796030c004801916561194b0f923b1662206c7b4910505750f2e06180090cfe1a841e585a70d62240448690eb11821a848d480190936587c245896107060ff60148d108797030c00c80090cfe587c1fe86a109160f2a312cc8b11f231fa300c49323f10f2e3278b52841b287c59d40c38032083438b80c3093646543e08ef90b4604dc1b780290d6e0a946538a511939030e38b820d0186006448688c11206251c24d919524761f1c3e6881b040e180409b85c300521adc2ce843303da07dc31295f92126168c65343bf826e1c42161c493047211f418e80fb22420ade8c09515013d0ad63148c8a841b0f2c350867f00320efc24d848b0d4219fc48090eb04ba045499e802904190a762ff85fb03de0ad416184350c565762106c48b0d4207dc0b04207813e0a72100c467041a08045388869040e40da106d0db08ce08041068a70824710d46398ff081871a34061814900320d4c15b849b026e00a40f68feb0da224c47a9885302451c76212871c8c03180447f8b3e856f00648a382b68e4704dc383d45302de05c42ab8706856f1c843258425056d1c8634680c30292006418e832906a6126c8ca943d06da1f349af82cf05be07b47f5838724c2225a346c0c300321a34219471d9206243443588c120be57e460d8e5719010ade350867f056e1aba16fc31d1efa187c3b382de8d1b016c34640c3803204dc2e1817102de1adca5d94b9008e030a38dc13729751c5eb0f80188e23170ca3e470d826e51f2346c1370b861a341b783010f311a3609b85c30d191c2e7248ca48e133a7c72b8c7e8d6f)) (q (ReplayFast.packedGroup 6 0x50b421c86e68973104c261427388463392138c27104e622b2254c375188d128e245823707161bc222cc13129650d9623a900a861f0c3c40f85d510221e5c3cc877106c9110e14591130b9e3adc4eb430f903e18b42c54085889e0c8c9ae403184de30240188b1101162fcc187844318221a144e087ad11f20e0c5dd85ad129e2f645fd8837010a146c5d44443a28e0c3e604803116220df45f34031888600c422c8c110d0a4ea46088bbb138209b45f9403188862f64232845918221a143ae8a1f11fe00c45d4895111823da45fd8493038a2eec4e0839f17e6101ca0484790dea0e3c159927901960a4c3a6830e88b3451c221cbe70912110c1fe8bd90946304434284a917f651ec22c82950f5a2fca254c4a91752449c0d88bf28953160452781851e222fca251c32708872f9c5dd83fd17b20a0c608868513822fcc221845988d22fec7b488bb0a82293c5d44443892e170c40c83bb0f9e0de40d386c317910ff61ba8be687eb102426143f38b8204d40b743d180de05b21e7c47f101a54c4adf43b3a14e42f42838f20870f108c5df430b82ea0042164c7ab07650ad611c847d0c690a767138081284a00aa105c3f51ca9052ea2c876d0eb2082a016c1f91cee07e4041802d000e006414e864102960ad416483cf183d0b2683d898f12190ad662a81ff19510a7614e8c6085471a0485841f9856a001c1518019094e00b434f81f91ac20e1c6ba41f985f607e2151c2a3056b0c2c292802d000e00640f682b50d3e19041648d61189a0e9e243856085931a7c16482fb8716121c2f482fb11710ad615a8c608617001c016801903da0c2c320814b074e358464f83cf840e198c77943a78dbe27cc4b08ca911720e2c17d430b9b0632e46b881bb0d42118c37342c99c92315215dc7c30e750a8eb4d82a2829706fc0de8ca8805b052c73b814b0576149401642bf8d02598a016c2bb0296001c00c82bf094e00b404282c9171e0e0c69742c98a762dc41c18d14805b0c2c45f88e3005a12941be82c886170c2c6ba86e51aad0c2e34f853b0c52122469d42bf857602ec0a542bd8db2082a15dc14b1cee116c15142b78f6e0482151c007003209e415186812e2e27cc6ba42a3805a24048758a1d033109e66cd857b197106660cc8c9e812f1f24065809704f1052e0a5832705450ad63418d71084a46ec6e1818d0c9612244368d5310c61852151c14b2a6e001c00c82a318c2307c4f98c4c8547001c00c8683053a00b4480890321d621ac151429d83fe32e20a5c00700320a7415a814b1f7a00b448090eb143a020c60f42b5856e020c15a42b79f7a0064003829d005a240c4358e9f1aea251cb318631056a1a7c0b08489095e1a9c9d486d0856b3ef400c8007053a00b4481886b120243ac26582a3943a1b5214ecc6103fe32e414e80831ae10a76af68d9a840f123c3e18e0683f314ec6c341998a7632f20b1cd2f297a2e3a0a5cc650a76313209fc4810d3a0b143ac80a102c62042091c1ed08663e4a05dc44123d6049c05d85350102113407a81ef02964622042c49508fa08ec18e813e805b1a7c8464007810a001c292802d000e127440c87c10cfe0064b4d84a70c821a7c3578905106a218c4818947010607dc21287ef02c21d0424481231c3a57940da83f922c6084c9918433002e022415141238032129c24e86bb07061b5c29d83ce805b001c33f808527520064b4d84a70c821a7c357890d1182240445280830332048c1008d490a7634da003c0850032001c0fc86410d3a206c01684b883f3129c050c4810d3a206c25c85c3101620443d080970e661e62003c0850cfe0064003869f0c821abc4808903121a43ac452894711822874050812303f20c2c91d820700b61892103c38311fe0dfc15d8caf0e3631ea0fcc48906ea0ad2050c67f08fa190434f86af120243ac50e8903128e08e410383f30539001e00c8085014219fc3258425000e13e41d386291d9e1a840fc4007800e170c24b83bb103200a43e782b7026e529c542836f024a1674a7082bf2e6e1d2c3ca87130e2a0baa15bc67f0a461b1c3508c9506ea321a050c00701f6192ca1f85230cfe170c15b82bd0b460e9c31486a1014232ca1d3ccc11de6362a15ec64b0d661344480846921d6128c66042b7892e031c1dd88190f2a1f3c22c81a684971d6440d85390eda202a0ccc6410d3e1abc48688c112022294244819904960584314843906fa0e8c5c0424b88fa03ec125419989120de41ef862906fa184c0cc8b4c853b39dc30342078c821a7c357890121d6287448688c1114a12241bc896102c218a421c8c7b194a52841d18cae810b0a7410380850cfe006415b82bd0d3e1904357890121d628741938375228e305a15ec4650cfe0c9c15e42b78cfe30dc712890121d628741938c14853b081c0428019064e0a7483d890310d607fc33f870900b646ba14ec32703fe321c1ba91471929081e042905f0cfe006415b849d040e0e9c34f86410d5e240c4a3829d229a066a1d3c8190f8219fc634864b200600a46274207856e127440c905f0cfe081c34f907b1206243443588c11cae3a7cab083a7079e051470e836f07f20ff21e7c0291a050e9e82f867f0539081e15b849d1032417c00383a7040e07142e193230dc20efc706877f23d10e9e212848906ea127c26883a71a650ade82f867f056e) (ReplayFast.packedGroup 6 0x17fc1508e25192a194c2ed857f00b221d2150c469120624344a388c12e223da43d58e95191d062615790eb21b209740fc886b10e622ec481895103120e7a0fcc067061609120f0c1fb054207e462281e11a990a860338469188635145468f69038222ec435801083f3176c0d482c7259a350c3d582da82c30a2c29e40978236020c04b863b02c254dc31f86471ab6354424583c31a92104c02c8c4900ba119c2a88b6a80b3176c16382d70472163c34b85ff1c2a002493b867b098a01620b0cc990c7e0bdc64a40978236020c0fc80972a6e356c08d81610cfa1a0c8818c4882c3122c5fb81c70996352204bcc99192a1a7c15086af121a230404b8161191d0a8623d867f1cb2324a0fcc11b010607e435082a1091637e4624856108260f0c6a442a185ee046a0fcc2f7193105864c48373182d046e08d8bdd010632340ff8c3d03f2122c35086291da23502002c03b0009046e0418457023600640168be5175e2f8c34f86d1091619fc3578bf71206071c4a38bdf012e2fa494986cd057e23fc3d58407070e1d6c4f68bcc82371734a998575175e2fa4350848b08d237bc1578b9d21d643640da811b0d9a05842b78386823718ec150811a82c31a94366921f02c2101c481838f092e0ffc3e884be8aeb37bc2ba85cd1bde1a9464c8c170c960b2c90f86291206121c36e84be85971a7c1658c948aeb1a8424581ff0c52312222bc08308ae00b45d78b0500ba1b5222bc4570d261ddc004805b22e61b2a22bc70b0e1216842a7802900b652fc14c84570f32557c2ba8b4e8e131c2c02d87088e1f122ca9d470b805a5abc58246d18c1e1b42371c6e32be9171e52c90fd1861162625f890281a303440f385c6897f1a4c43589472b4a3a0c87e8e87030a035c3d5875b0b1219d425f40e78476039a0dfc1bf0f86187225fc693097e182a384c5b520411bc62da854f156252fc14c80610f29020eb4d80828dbf173407f94ab0cd9001e6ba800717e91b5673b8b9c8da3192c31f8be48b8f11ac945456f85160d6210ac0ab02e50586341846702c2008c209802683c3171c15040d183c217ea041c56f0106085436a856f01062d7c3688d030df218fc10a823b0d06119c704890310d6371c24680d11a751b562928c3c842b15bc0418d410d0211a43688d030df2389448688c11ed234dc87c856f010635043408b5f0da2340c37c8e25120a218c481886b0c7e2f7401684250daa4e842808185042a34e236acbdd16be30f4246926b02ae4642368c0830ade0e0c5af456f864e020c1be8b77093a122411d86d5163a1b4419d856f0daf0dd45a846d581060df45bb8681093a122411d86d106ea2d4437c869f1c4a18fc2b08903082616c45b694f903ae0a341ca81188da31a0423486d1160d1b4e340868318a51b4601681610a9e1a7caaf84a68d971a94745865f20591b26535801886d706149d043578d3e121c234868108220daa1a0c23703760d0412b835b06ae51b2336c5cd01fe1ddc56083588a43194c336446b8f9e1f2404a8520865f0e2c23588bb065e2284b1d4541a952068c2a046c784120e540f346bb8ca6296a197c7f3117222ec4568947065d1ae6a54824f01ea09fc2278395198914a605482210a511ade1d592250e261e4a2c6c1d12c4114862c6917f098e1482353c3470d4d143603e859c88bf120c22f43478a1a0d1c1d9450d89fe142c2868f128d4f2e0c78f46599cb60c4a31ace690d9616721fdcadb07f518c63bd87b70cb108463ec82108c4b39cc0d34623815208ca1e7c695079d187e05b94fe8c2b1784a6340a18f0a02822d5d4b903cd0cae2e196a0827f08a405a85aa814354dc1958613027e07ec0508d7286570c9c09f845b0656184e2e6852f8ee6206c3ac8e590a5e112c40987330f210cae0fd832b014232ec56884051b31181e51b8111013254a22eac12929c10e561ca81972311161e2e9874f0a96396c18b43fd8cee079a022c58d008a2052195c0a11b0904fe22d813f06560c9c2198bd91a3230e40c6841b1a4232240dd858686570cac8a383751a7d0cae193914708b604fca3d84331c620ff49bb84a906561dcc387432b8baa0cac1ba8d548bab0dd46a343fda28e0ff209fc4811036396409f45cf86fe0dd466e458b8b1a396c943414b9036052a29cc0b70a71161eb1f81228b0304ac098802b03ce13242c342498b021de412445818d321ed43dc82488af704dc4d24273883a09ca291c425201d0cae11a8465031a0caa27cc687237504d60b480a9026902868a380a10061101640d840480c7206c2e18811024a4c1c2ce873900c5028640d80a109f2044c64b44f9903602841ba81131911028622d933f0a46351c68680a109f2311a291c5232a6e15ea291c45b0142148a2bdc3751a31148e40d83751872348420484c31a6210162918404812f1d6440d885b0f9e025a0e5c429039515b6098802a8a8309fc114453d871e51da258c137075b16f425841699bea42bc22a81cf03aa04e40379436826b42bc09a81cf03aa01bc0b4432b8d0e038c52a886d114620dc204838b06560eb229cc65d046514c604e802a83970e3c0e540c38b7a030a0a9c49708fe20640a98695101a0adeabc82b68a2702d40b440658a26019429e8bc6832b06540d2802a8a47194c2ed86b68a0f10acb0a4331840a0cc218fc31f286d13e620984da89bf))))) (q (q (q (ReplayFast.packedGroup 6 0x61c35081a10d060ed414f83750b86018c09293070b36155c0c481d70d621abc2d1863b07ce181c0b5418988ce1a0c24586a10596297468d82db04e2171c0c486b1273e1f9c514429f8916001414f8063224e343a14fc00509160a7a1dac48b05960ed403183751a2a449c69743b589161a84002841d253e15846ab863f080a354a0d0c18707fe0b2c03181a106ea0ed20d0c005253e31220c3c3ff297e014416581a108a6018c224818709120dd48938c8a830f31f450f818688a70144a5f83ff19260dd464241a18342305a16dc2cb1202240c875886b21b2395c16d8d1a8893306463f8c9f143e32921ffd4bf0b861c1a1f3d29f1a510f4694f8d50879b06d437343c78b9a5a840b8816f013a1b1c38643b598624a7c61d43138912449a033c65300cd0bd63508aba85d7102417a42d386ea00120ebc48b0bc9063e3e082a514a1061e0318c9882770adc64a4113816a05b2028c113093a5a6c11d82cb064e20643e081d72cda1a5c0d184a721f24534928926b2b2a52a419d864921be1a7c991813b036a49540288053244a0bac30485d70cea18eca8e861d031e055447895850b2e241416983130b42061a0ebc49d10320c9c165848324a2051424e94d5093a08ec93590f9039e0f420eacf690769061e1e686aa82270f1c11d8a6b0d26127411d82cb2a360e34962893b0bbe044c2418819028352fc2da83d128ae1f3c04a411384761a4c96282cb0226494432e8187028216849458e1725e1044e935928b022608ec34992c50bbe546c24e81d703aa41641e8813b100602642b54187ad3608ec34992c50bae129c31d928b24d61f0434f81b5030e18721e8c6e12cee3bda1e1d51b01050a7e20e84da81cb039424c829e81cb599470e81cf01ca04e21dac3831a210aee31f840d05750c6e1c5831a874f06a429c4391843208f611e85df25890e1e31f833c86e7321cb688c810c7e1a7c1d342df8d3e1a0c31f8e25299a24344c78b3084e325144a790eb106e09c20fcc86b03f10b6e24586a103f20aba138c25b03f343ac3f9823704ba09c40fc4129885a0e3c1598de72b2e59e4015812905bd06ae2168479071e379c16d9597035600aa19fc233045218ec1c8433d8d421abc48182370fe611d48a8818886172d3459e8a1f168d0c161c28383184d0bde2b4894119090bd60e386e685c7014ca1542db847e0ed2165c39d0ace064208dc0190c7e046a163c693232a1f1c3e680951bba08143de84c722910af62308e5920bd0ade34f857b094d03b65db8b971cae2eb206ac3230252154c07680d484c71a0c33f8ba484a70bc417a8fe683c704cc24c826303d2078c18281e704a502ae055862a854301dc05e429385224ee44eb425386464cd2122c6810d062eaa103d171038e43ac48093f71c4a198c354820684331a4c2a7858083d705c40b7809d03cd078605485308387086411841c18b6a29ac19f8ea4836f16dc2a7869309e606dc5358677096604c40f391ce83430dd460a4191800a016e02d8190833704548d3418988ea1a844928bf70d5e44f40fc40ad8b4e02b20c0c8bb117e2194b5440c990d6251c064414f8d021a0c612411b805a2ee2043d17521b1019e2ed84d90b7a02dc2a284c50d16155c095859880b3061449f40458b6e5212008c10d019e1b02002c08700b2020c64686a11502046c0fd848b000a35043408469055e43ac86c825d00ce011469e863f1c4a45c40e18023120634dc203842310d6334c00880b50a8230f2022c06708d22a040fd96111a6e3da420981c111760a5443587ab002248fc61e400580b2020c646848b008a021c0a48a81281a30f43418467030218fc71294c517ee240c0e1886b048e0014122404580b2340c0a78c3d08e21a0c0418c8d0d422a0408d81fb091601140c48d40808b01640418c8d029e30f43418d03010e060471284b9120634dc43584971cae29543ac881b1a76035c15e87b10ee61734022418180b2046c2028d3c829f046c04380591a06020c64686a1091611940a78d41055e43ac12e94ad2952045469d80d70cd216841bf96a119a5053e870811a810f01645af83831a061be431f8083191a1a8408d848b00ba30f423e80871a821a043668bf7080e104c21181b50d2e068c69b8cd304a6125c1ca88190b72025e3e782b908a5021e02c8b5f0706340c0418c8d00ba30f437c863f0916053c69d867f17ee071c69b94410892200415b40598106046c04b80590d42122c23482af21d6436412e81b5022a060431d863f0c8e37e40d4819b03c206840f5833d016e021c203924b188907ae32384690d02046c0fd82e31512350c0fc91151ed1021e2fd81a9067a02dc2e9866f07ce021a0f0c1a908520cf41e18d4c8343046c34086a108d2122c15790eb21b209740f081a1143e341c68280b70826492a0d0cc3f185e104cb58419b82361a84234848b055e43ac86c81a9036a1be4116842d169d060604b84690d42122c15790eb21b206d412e8681046e1fd43f9811b03f61abc3668903080e104c211886b128e45440fc9711057e1eac3ad8df9187e30a40d493f1071e125ca1a825105260ffc227819b019655446214087810e0f4202cc059182e068431f8647192a32440c08c93143e07ac63e41a18d020684712921f0d66325416585a11926034c2d18c9083430a84225802880b31a0423c81a10d2e) (q (ReplayFast.packedGroup 6 0x3860d186531d5648ac02980e90c1a17841b3408788ca018c02882cb0346066433f8163041a129c127844b089e08dc350848b010e35e420e86e7004606d431d836701c108de1ba94a7192908360b181990cfe119403182cb041a122c1c18237020a19fc5bb85591c4908de33f846509161a7c0d18087046e041634f8104846f08dc1694087891623fc043894f0c76238c90f4237849e112c10386b91acd08360b18051059608340d7853b07062cea106c69f02c6066433f806308ca0144127844b089e08dc106863f083a14ec011824b8912326211bc375294e00120ccc02100a20b2c0b1827902c61194010806300a21a7c0cc8369046e0b4c175824d04964a7c12fc5fd171d092e0c481a308ca48ac13f81ef013a150411584070c76008c1ba84a4846f0dd4649419982c6008402882cb033208dc125929f07062e3a126d29f1b0d092e1c18b70846f018c106c49b295e093a0b5c63f09160bd20afc7c127a9041631f8aba810f23fc3ae89451d9e43ac2038086807f3b4411c8653247e3aacaaf84c92446154c30a402180c604140af803f046e00840b58ed1041908de24586a1120243aca9d403f82be018c082869b00a20864010803f190508661658c7f120624344a388c129160df42f48c8b18fa3204240824a841b00fc1f3416b859600fc689415f820a057c031805105962cac5a886a1091605ac94f8e4716ba22e42bb90eb094e09749fb81150b424a5a0b5c15f020a0144595848b059617945a841058706018c11c8a6b02d61a840af806300a20b2c2538105041a129c31f81a309161a8434d82390d5e1acc33185a1040e4b1410c8b771702391c24b88b9103243ac47687c104ba186408a84cf264108662a78aef05a236ea082c48b0d4208dc23282cb1202240c486821921d6251c46087f321b209748b882bf2e2229c41ba81b5022a0cb4203837f115a0e845b681050009086624582cb121a23047238ed116ed083631f921e82d7057c02882cb02d60e0c5978b3b0d02107429d87ad052a0934253416b9da2018a0b1d0e100c5057ea56806282b716dc10c40958a76129a031c063022a056c341816b012a1a84245805d04ba21dc875886b041a024472b837502be058c8a38b64841b056c04a86a100c60454245825d21d622e402e816b0596391c5a8415f812a05ac0ad86830d42018c08a848b04ba43ac45c89af080e21dc43590db030a0cfc24680d700ba0b2c048837506fe57345bb8b4d0bd202bc5c08b6b0312042204ac05102d6056c031811505960254087820d190a31fc595837d01ba146c2d38c7d1e6e21bc435859310aa22ec4818f3502be17a435984fb06a232046ff8c82841b01440ad816b012a5b848a38383041a2cd2126d48d166102560b580512dc2056c3418051012a097c12688ba84bf0254028816b16560b2c63f85e91902097c2d48c831bfe0e14636425f80a202540ad82cb18fe17a4640825f0d061ac4126890284bf587c15b424d90d6123406b95cd0192322a04ac16b02b61a0c0288095117622fc43588e321b61234a5e818501ae09c435786b10c761684b008b33049a09ac253409580a205ac0ad868300c60b2c0d785e906fe097c14f887312a2153c0a19147232a06843e787c90fa20a64273809515610a7e2d08683091a52f406b8b311652379c34991b90992291a12fc1af0d06097c48186b104e3093415b425f8bd21a0c4358947297a2cc422d9346835f0e0c597416b82b61a0c0318115059605ac350848b298a5b7c12e863b21d622e44d7840704be04dc0d78e471a2a00142d183791a26331c05b858684bf1a8408a848b04ba1a0c87588b92dbe16842338137035e391c24590eb0d420b2c157852f1a3506be24583751c8e00120b5c15b00c6014409b81af02d631f424491271916116c202837282d701440ad816b00c604dc138837504bd09c6028815b035e206c1ba8c93083a205c24284da84bf324c50f8c98835f0b2c1698c7e834323e4657418983a20e520b5c0630b6e1a4c1c8415b80c6045402882cb02d6056c0d786a10916097487588b904e22c6461a867f0bdd056e031811502b61a84245825d21d622e409b81a082d7018c08a82cb0312097c350848b04ba43ac45c816b04e311941c18a71083a2c7212fc051031206be60a83831629062603181150596056c350848b04ba43ac15e81888343391c16582d31861062645c85cd0a5e391c0c3c2af18a505ae7238c3082b7014460a8063026e0dd460b411f90361e5a031c05100c60b2c0ad8683023e0174a5f82f7091a21ac45d890306fa0e0c6428c7f18fa169c2f486b119021a7cb0f84a6823f056c3418063059605ac35094bf023e2d5c5a881d70d62168438293c90311047e03194bf021e05ac245815b0596061c1ba811f2e3206bc50f8f4310362daa08fc37f046a451c8ca836f287a0c2c3e082a505660c64528811f06722e020c4ce250039061e5b88a1f06ea2ddc8a3800482d7056c031816a82b7014403182cb297e043c0c3818909160e0c6188c350cfe169c056863d185e056c182974506de0bfc20e8f3083130e0c60a418780a2018c16582690d1a2c5458e86a10916107494f8023164e18fc3239147094e172c58f416b80a20b2c5978b2b02d62cec89384872dc20d44a5d8b3082d7101422d82df003904961c5840d04bd018e0fd94bf07fe) (ReplayFast.packedGroup 6 0x9415b405b83ae065c0618005092200a42de805b0022057c05b81fb050606440e792730826034c6b141cf8d0618fc103833d1acd065e01485bd0022030c0af805b03220014341801108ce12240cb849f117e238c71281d701a632820cbc41318e619bc64d40eb8ba603aa0c8c0c72af21e543a58120823f174c05b83ad023e05ca0a9c489020904b613f8cc08187004401485d3073a02dc0b980c30cba065c0c4853908621d3c2a487950a96452c1a19512823f045406b825d24f6161206cc46d0d060412014c011287e00a201dc6a10916047a014c12d0d42016c01d868303f603640148153000a12440c88d6f1abe11d44d786e7035e06060fc88ba82a7016c01d812d01b200a41e8929f00b61a0c01d846d0922054c1ce8d5f0d42360411b855524e60e2c92e88b9016a1f0445282a719ed054e94f81051b2900a60fd849702a6584400284910d0600a419e863f03ae35aa014c0291add054e341846d07a2124494f81052c223652096c011007604b40af81d7193904b606c803b00220e740a9925124d643e414681cf025a049c09c84310c7602643114153992209fc65b40d98f0a004201dc011287e00ea032c153002100ee0eb82bb01b2191c0e782bb0076016c0088f270c8e019464d8ca5193e06044c440658c8e092c35985a306d2019215dc283002100ee24b80290c8e073c008805b0292116c15d8f2700750aee22d80d980b61a0c32386a10d5e2434460890310d607ec23394c514e2122c2468115083a108c06b833d0a26339a01dc03b0b460da464f806584e232f201dc4670c8e1a0c11a81fb0d66240c483890d10d6251c46d88c121b6091c01d824b000a284c64f8ca509120de406c87f31d0e43f424f85650aba58443f28ca100ca1a7c2ec8f4e849724344608903128e446c1258e46839f004402d832702be494493590f9051a04b409381cf027201bc05481730b421acc481890d128e230488d89891a920de4677405b8022016c157cdc12d8909fe24482719c8e4414a45411f883a5b52075c775023d016e008805b0ba602dc0b980ff05063ef407b80eb018609c414c8135075a045413f86a10916531412e863f21d606bc634427f8022305c6108c250a76306433783791825016e008969b287e0a0c7938fbd055e09fc60e8c4118be270402d8c4a855f3ef460f8c4318ca270402d8c4c84ff004479382831f7a170ca1f81d52d36168c13f96a108b252ac08a80d700de0adc2d18647298a30941578c18856f10b40ca8700855f107447c87ad1296253c41a84730fe21d6cb59427f8c6a0abc350838104fd0abe6098379182d0a3605a896d24a249ac24e90f9025a049c0e7813925d201bc14694ab225a0c4214fc775079d09fe0028c49182e30a420c827e8533170c18e8137294e5a84249947c84ff1ac48d1839e84f307542b642718bc61a2a061c61f018601ba0dfc645037d034e2dd80d284d718ec1a342638db60cc2126c5c1174508f6349823c843300b4131404582620112106c5110061077e0028d3e83af0e740c841d581d60c7a016c1fb0059070e34b843a835f11a4157416b88fe59020afc96d010503862d394cb2b5102b663f853b191501960328518810f04dc1e340638ca608ca028c1d303be0e6a010c0b529565a840e18232802300841658087002201440af80e080a3014400886a1010e19fc056816b094e018c0eb86b10b4e1c143388b5280c7118c33f848b0d4210242f5806282d7118c0b1c67f02d502b633f80510022122c350808705962d442d380ad0d625b7c0028901022a43ac45290d9070a06d46638163035e129c0ea961f1a21075621c8413079506be04382cb0022081c2838d1082c70b2c350867f0b4e1ac448688c1070a331cb6f8115015a0014a5d81d482bf0144043802116ae0df48a38d0880c719fc24586a1081217a437388b9117e06d487588e304ba1ac408a85a126221c12028c011010e008403182cb02c603840af867f059607dc35081af117e238c35886af0b4618ec02883e6835f15540af4177816a15020afc2cb03ee122c3508d1b055e43ac0d1922b21b206d41068d17040e18fc68886cd0312101c0f7809d0a81038668a929f1a5d014605b81a30a7208ac20383cc8023021c01080510596321463f867f01c20044645853b0f5a129c2d6948d190100460438051004232140708b2b0b4e018c34e815f094e06bc32381a319062bbc0bb8010835f0864359415f84324fda070c08700420144642867f059631fc0708c8702c6322c0af87ad1e22320c2d68185016e195c88f8c808333068c755820d2456131407485e082bf014404382cb18fe322c0318021190a19fc32390030f8259ac40c40e1810e01440108c850cfe0b2c63f80630c7e438464582bb2006057c640408780a20b2c04381990cfe03840d786a1070609ac1268555117222ec45f90eb128e238c86c88ff0d6206d44ce86ea849b2ddc2af85a10b46034c5b741af81c206640438051059609ac0d783830cfe2cec20e83750f5a2cb414a961f049909ae04384a100c509361c18b30846f06d420e86e6841b068c32985db049e48ac116822b089a03a404e85288333021c010806300a20b2c0b181990d42038491f8eab244608341c1929f16e108362328d75083a542437340e1810e0084070806283335c5c64f8cbd247e1eacb0885ad1951))) (q (q (ReplayFast.packedGroup 6 0x2e01380590d2a002c073810680b3016400c84a708c6009c13481050916121c57f80651661016620e8027073a016404a80090022039c1be8b9d2c3e0362073c01100ba193a04ac02700b2118c253863f012a039c3c2810780220e0c5cd40e78d0601741c18e09120621ac12380d701ce11fc2b940e780222eb204ac0270d32002c00896ae80b310741348095094e1be42ed801115fe2bf43508555091622ec2b0886b0c7601642f9409584d2118c0a981051c4a122c4818aff162a2cb44358011048e11fc18e877d21d1006600c80090021009e01380e7081e1f0494580e70d02009c325948b129e238c35783db0a76025411c802d14d604b409d40e7820e009c04a802d027a017c09e849d004e107c04a84a710321f04016869b04724b142eb849d047a0e3408d93f70b4246e408183b901ce3e1408c413d812a009c0168109004e00b411e813d0283056ca5f413d804e00b42a78463027a122426885a1094e27cc13f85a9196e36ec8df413d9ab627cc64c411b8d3e192c01681fb0d4a240448288ed10c620d430e85330fda06d43d581190c12040c8df865e821308f4a5f813d0212050c21e4095804e025420787c104e2121440c4095804e025408d8141036e00b20a0cc6903fe5a6c660411b8496025604a84a7020f009c20d81fb005a0e74076d48d01b329ac2198e2e812b009c1ce860f158e27cc61280952752046c5934095893a08ec01686930906546c40c823d12760e340a04027812a036401380eb08de1eb4a458271083a252c21f88a3075e09f41ac4095812a036201bc31d047a1ddca1e85b5006e042204ac0270012025206cc02701da03645f4831d0936118ca13912f287a0a9408a803b177a4654a9f87c114a22ff41fc82cc81b3009c07680d92d36122472388bf11c6118c58986f92166054c602820d0a02091206cc02701da0df458980eb0b6e06dc607810701b103b607693a901da15c4014815f0052002425384631c4a054c4818b6b189221ac28d8d570eee1bc2076c4630052002425380ed0342053c87281cf2e2d053e231814f039f42b401d41a18012129c2318e25020a240c2458487128e09fc0d0838527de31ea076c0ed0cfe057ca77825e82bf1a0c134811b86fa3122076c463020a054c2458c98804f046c07580ed0d02009c2968f108237004401380ed047214ec36484a681db009c076811b00222f6c1c18b1281db00445ed838304322c4a013c011048a009c076828317562e9c3d6841d232a1f4414a8ba081db009c8a6802702be004407682d1253e1eb46f08afe81db2c4c02e8bbc804f004401380eb003203b2013c0272d36009c11d854f2abe03b600880950579009e00881f9004e073c18982bc804f00440fc824508c60e7415f843303da38c4153821905a203b424590bb1c6208d401384af065a21c2153c011046a0af415395f705a10afe15f821905a20afc24b839d0b9a0b4c2c5876f0eca032e065881885a7004412280d7091a21cc4a8948a85a3004494f8bac857f004415e948d01290af65ed837517d10aee1658011179e0ddc58342b78d020e1a017cb2f005e2dda153cb1315fe2c145818b0908de522c248831a805f1a0401742838a762eaa13fc53b167508de34b969483e301d40f8405980b2386a022c6992b9a153c02283fc83af1784a44802a81f303e419b417b82f6513a0dfc5c30f3a04dc2ce83ad1cb9057e2bd80ea81fb03ac14180fd02be06fc13f86410d3e075c34086af120243ac16585cd06ae287411b8c9a8507057c0df827f0c821a7c0eb86810d5e240c48090eb059603ac2e6860f00521a9450e84bf1831075e0eb815f037e09fc16580eb194a07fc62994490a461184293427f81d60f0c0dfc53b01d615ec0af81d704fe03ac02f80fd0b9a1a7c23189f3193212240a98e470cc622e447681bf046e32ba13fc1d70497057c1258ac713e63092125c4ed01d5057e01482cb01d6057c1258ed100be2fd45d8952b0d0218fca62424b8052057c16580eb0b9a183c3528b9f0d0614bc5fa85891c49057e0af81d70a76086211bc49708d6206210cc46301d600a45de952b0075036601481f90a762ef424580d883f32e5c94f8baa83af184c075415f82364fb4075861308c600a4307815f005203ac309824502a5046e02f80ea81db0dd45d740eb80520b2c0768019005a075c5f880eb040e2faa075c0eb0052075c165811b005a2fd407686a100322fc4106848b0c7e2494366811529760b720ebc463005200b408d820d01da122c0828019005a075a08dd14701d703ac01482cb01da0064016811b17e2075e94f8c0e823703ac076848b00520b2c350802d023600145fa8375179e170c31f82070d9a2fac16e80c7032f0eec3618624823700a401680eb041a03b4245811a81d700a400c802d01d62f94141837517ad03ae0758029059600b40cb800506ea2f3a0cbc02901da116c350802d08c6065c1758bf8832f118c0b180ec81d700a400c881b01d61b2a08dc463020903b6014969b005a2edc33f82cb176200645dc80ed023614ec5de411b85962ec4231814b1766121c08240ed805200b4b4d8197175e00a4016801917722e5ca1f80ed10d6240c08d8e08832f00a4016821900322ee416581971761073e35a8be2832f118c0a9415f97ca14ec5f4405b845a08c404e8098805300a4258805a8187) (ReplayFast.packedGroup 6 0x39e0029377224d03960029377083a59bc2328c6b184631643f987ad219a0e2c22288a6818f00140508063018e107407280e719860014351848b014211944d786e7117206d487591e3022a141c1bf8d0081cf001420e911b12a223044d7837f007a31e2072c005007a0dfc61540e199860fd46c640c7800a028405680c706ea3572063c00527ea449a056c0050951018e0028ca31af631442458091143e43ac6b9952b23c500be056802f00c600140638d9f061e34ca063c005083a4ffc6338d312236254446089af197e25b41468d5906f233f2031c005015a00bc03193ff18d634d40638cc312da0a346ae83791a01031e0028ad11b1a1a8c245841d08c61b7c6ce8687023e365c2e18643092e122c40c80c701631f043ca874123b1018e05680b127fe5a6c002841d2236254446089af129620d445189450d1208d464480e10b86018a070c005114a1eb43f9841d08c64ddc65687c30716518480187eb11f622b41f086ff0c860ba40e483551259018e00284970312018c64b8379018e065c63c4063863a509c2ea802b0152018a06cd26b0f86599a058c00527fe30e400280b112da0a346238379185502c60028c230b86001436f8dd311f2251445290cd18b2125c40c81910f8231743219002815b001401780ad1af60c3c68d40ad800a02b49ff8d76815b001405693ff1a3202c4651896d051a077c1bc8ce481631a8c24581fb019e022c2e180b0819f122c3448467135e1b9c0c088b8816352acb5080d7022a3a0c93d91e2815b00142c18c5080c701bc0b9402f800a490c05040238046129ca6b802f29a900fe01184a721c200fc03180ad0436089c1108697247e176c12794a91d562a4c226871924461334a4383a50c6d02b60318023094e02960d1923f2952194c75582e32cca08ac8fa80f10bc1018e8708023094e195c0d185db0386490201fc023094e018c05286970bb6194c01f40a58046129c11c865701621744052923f29523aac067918a80c7008c25381a300c5028e24d919506da0c941024097800a4d0a04ac6a704d602541d9850321550256287854c807f2a4c01f860c810b0214049c00526e9022e0028272810b00145ad837516d1020e0028b8706fa353a02ec005083a2dd202cd14b0a1a4582022c00503be35546a38d5d0d0a0ef2016c1ab0395008e73b84bd004500a634289c0804700b40148023229a00146b28ca3038e1a8c3e1961909bd00a6002802d16ea00a48fe402d80460424002802d008a586402c802322b645341c180051a4232243e1967480b300142378023171a2dfc3d686850d2e0e2c24387c30ff625148ad80850936525a022c0450046456c1c18005007a0e146674045800a008c0088b5b06fe2d2c01ec49b056610ac155963d06da1f3c19180a3150900b60028023005a0f040729299172900b6016803d000a438494c403d800a00a401e8d8d15a2330a01ec023056a05ec8ca40298022008e0118029007a52645af915b0706340a01ec37d00525264011915b0dad00a601180291cee077a01dc005011500a60118e77000a0df45ba402380462794014402f88964d62014c00500522da4011857126e500a61be8005005100b600290e11729008e25e80050046325c1be8b388047001401193f5005a1a8c002846f083a27041be849f0d0a22e46aa90eb0e1d00b60028b690053456c1ba8b5a804700f400280231aba001464b8ad108b6351a011c03d000a43841be8b948033112c8d0401188fa08e482d831d0926460489782c10712027c1a4400b808a024c2d94009847e051a003c6c1094d0016165800b000a020c8ca83270f82002400380eb0b9a03f40e2813312da09d413281f7054a06d48b1801101f2078a008cd6307ca2fc2003c00b000a020ca8d80070d0200240058005010600b400c8bef160e129c1c1869f179e03840dc847d173d001e00480050016020c193951b000d002600580050076020a002c029001600240028023176200b400884a72c3e07b40764011801600440118ca500122ec4597800506ae326c1c28c7107064fbc05640238022001400486a10916008c25386f90032587c0fb81ed2a565b52011c48b0016008c02e802f00b21a048588383179d01661c18d1a805f122c350831d287a04548e290eb035e002c003865518a5008e58382a316ed0046004881b08b61ab2002c00b000a0df40058011004607dc002848900122c1c5bb8b2f0d021882011c0110016001400486f906fa00bc58340118016001440d87852c3a00b415d4009801607ec00886f90d3e1e14011933d022a00243698059165e329460c80e1006e327a02cc69f091602548e2805908d243ac02e81868013008c0088009088d008e005800500221be43c2848903f6008c1be805996ee2cbc15b8b1c8047002c002837d002211f400580050df21e14244869f16ee2cbc34084690c7e081c01185b117ee2db42038e27046e06d424b818901de016404b802a812b2ddc02e8c5280774ea4008402980ca03aa013c10302f9002e01383270016107c0fd8027073a206c22d96888017002c01480eb012a00ec0db8bb88077118c01d8115134a03aa04ac0fd0015019611e81408017009c0058ed1004e0064253806500220254327846309160df4082867f228e2f8a04ac46315fe058c5864065804e0b140054059885616342dc81db296d)) (q (ReplayFast.packedGroup 6 0x26c14180e3029d026e06f80db02b501fe3a48396801b071c20d81028017002c11d800d0c4e155c03f809b035a135204dc00b289e003203fc00b001a12042e2400d801a38740728acd0cf2038403f94db06fa0112006c00b0bb61a5c28e83c50aae08ecaed807f159a07a4040809b093a206410291ff156a0032005c0e500fe45341058acd01ca4534005837d054d002e00595ed01ca45340cfc37d023d002e0cf80e5229a0774072837d00160a92105c37d03bd07761be812c83a729ac0fb40dd81ba037c094419f80fe067c19381ce833f2b342ad803101ca4534a6d82cb033e0c9c146419f88364302072d69b0476074c03f81ed033e04cc34288f9128a2294a6d80e50575067e03f80a103da2b3409d8525029e08ec8a694db059613e40e9407f80fe5234566823b064e1b3c01d813b057604cc0e28a6b0506298c4d0407fa91a2b349d493db2d360c9c945807f0f821f1c3e6803b01c2069c14d813b02660a5c23487bd0e06041432691d90e821d0c38f814104b24ac40cf40a9830a02a20e9ca6b0505067e14781a683070b4c15b8379028105de213918282d305a41768aa30ddd05a617681690a0613ac78d41699e2613dc8504127a4a2049c28a4165883e5a5a0b1c6012e6a1372048c7ad08d20e7c3738091117505862459126827b083c3488289033e14fa09ac03b026306e405081c4825304a460a849d03fa058a094c163103e042c5cd93eb02c5042e0b1881f02c6042c9f48c368217058c347905f289103fe8a681ae8117063489b808a81df047c01d8de10f5a077a004c23b00110246330941c81170e2c0c6962c805b038402e80a1083a108c016817b0252073a016c42301c201744bd8493080e00b4b0f803d005e065c2ea814702fe0e3c13686a32b2e06040ca809121d6097412d8115036a50f49b6844f08ba571472a402d81c2017420382c3005a05dc04540e180ba1094018841d03c637bc212805d05a20b6c070871b054d0386168805d084a02840e48407006210740f181cb01c20dd415e40e181fe110a02ec425021604c4203805d08460b7c01e80e101090176098805d011600f41be80ee82630b74209803b0575042e09d841d0076078a077c41d03bd038623b816080d30e3c1598e1f0dea587c105836f00d25712061c687143e038c1348487145102de056816281535694179406f823212e41344063859a0b7424f405b80b60abc01780a900c6170c070817108b2030c13c40638b8602dc23b82af026a02a402d806305ea07540b88173026e04c407b806f032a3e1c11483c903a245bca3f80ef013e042cad38a2509d64594782850304ed03be07e8379027902de03183a681530bd405b80b5013a07546e0805b037e00bc0b2847700c602a47c383c922de170c0b481e1031217ec2ef92ab013e087477a920f267203bc0af8235049612e413540ef85c243ec27f850b05b2424202dc06303aa016c03181d503ba1784054852080c70a641578063005e10a42038135014210b404f839d03f6060c134820d01de0b0435180ce8307060c1bc811a8307060c1bc82aa8307130c1bc811e813f065c0a3817f097205f2031c06303ba086c0e9806f281d018e03181d50ca608ac04f84e30131027e329941080c7075405b809d015202d40f092bd044e0b5c2f19487030618cc226839909c2018c04f85050f29018e0b385e301520274a438183089a018c1a6405b8ca6016a17ac0ff0b6e05cc0ea823d03c10bce22882a285cb0af41bf81a085b338d417982d905ca0bc47fc8fcd1f6e4b2c76e42eb83be0a9c4f982aa800b00149fa42e9800a173a050c005014100c6002803085c7001417e427b800a09ea16fc00521a10b76002961885b70014a3d42d3800a4ae2168c00528110b3600293768597001499f42c1800a362215fc00517750af60028bd8857700145bf42b7800a2da215ac0051a190aae0028c96854f00145f342a5800a3572151c0051b390a360028c6a850700145c6427f800a351a13ac00518b109ce0028d6484e300146c2426b800a35fa134c0051b19097e0028d30849700146c94247800a32fa122c00518cd08fe0028d98846f00146cf4235800a32d2110c005184508660028cba841b00146564207800a328a0ffc005167107e60028d1883ef00146b941ed800a2dd20f1c00517e5076e0028d76839f00146bd41cb800a2ea20e4c0051821071e0028c02838b00145ad41c3800a34820dcc0051a6906be0028c888357001469641a1800a2f220cbc00519f9061e0028ce483030014667417f800a31e20bec00519d905ee0028d0082c7001461c415f800a31720adc00518c5054e0028c50829f00145924147800a30aa0a1c00519f105060028b4a827b001467a413b800a2c42099c005172904b60028d54823f0014623411b800a356208cc005198504260028d96820f00146c74105800a2e1a081c0051ad903f60028d4e81f3001469340ef800a31640778c5708d2279440f8c1b28924fac5d040ef800a27bc62c40ed8d22440c01f40eb950a0dc200dd0f11e9a006a025c04b1e610396935928b036a1f0447d40e188ee10b4b14817f136e1d241c9809e818f3d2419983351e89018e05a81672c1100be002802f00c64ffc0508d7718ce367c20e911b12a223044d78375197e4fb46ac4063805e4ffcb4d80050142018c06380e501c2) (ReplayFast.packedGroup 6 0x71c050810908d25a6c11a80e5291a5a6c02b40dd8b9a12fa02bc1c700ae031c06184870822028408486891452035c1b188b921d608d40dd8257022a170c0b74057838e030c208848701420424234969b046a57e40dd8517117222ec33090eb128e095cb3181150eb6015c08388ff01f2170c07d834b0f2a03742ce40e5a892092a06ec6f302d9020e73b803f038e10cc0818083046a52344f984a6810739dc01f926b2d0e465404140d996aa0dd45b140cf9a0e507c6a840c784de057a061c0c30d7a09aa061cb7904d60df4a518d42813705c4419800e812757540754045873a026c04982eb02365234022409381260116165827f01360a9caf6811f083a1eb423787f5073a55842d680451176199c450832f07620dac15a4093a9b6046c04d82a72bda047c3d680c301760adc1008092818709fc165838b082e22ac1d1409b883a1eb41ce80c3013655644a888c1019e0d1406380c2819f047c01789af159a0aaa061c41d0f5a11bc1ce82b7007e030c08f82b50d12446c376894b129e10fc4518837075e123428d827d01ae46dc09640c78556270404dc6890136047a061c149007e03ba04dc685295a04b202cc20701ca088200ec15304ea2b44110400f8186003c0ff814f00ba016400e846709163fc425584b902760aec21481ed224e031a02cc0c32356026c3fa80588137053c00781ff0916017409986891452035c37687ab21761d6c89381ed0186393c8868a6b2332026c13181c5102e069c22a936a8187003c0ff814f00ba122c233849f117621ac4a380c303da033c40d8133217643f474195a50eb61eac06b81850192026c0e28eef0305033e061800f03fe053c0f6805d0916119c24f88bb10d6033c25383ef01b20a0c72b81c508ee03743dd95310ed6098c11740dda25204ca067c1ed0916119c24f88b921d61a8c50e91710276033c15d95470265036612481332b4a061416340c3829e003c0ff848b224e206c099400fa29a053c15b848901860714007846700ba56c422d805d0266449c37695a503da1eac0c2816281870ca406a400f8186053c007813b0576121c02e80390d1240bc85d8363145207b445d833527be0712007c49d01860cec00780d5a29a0212007d14d27b643dc00740c381860354007c14106fe060c00781c481ab0b3c061814f01aa10b493581b502760aec243846700ba4a2c3e08989117a218c06c921d020a47fc32691d90afa084a06cc2bb24d606d402e928b0f82121c4c488bd106a218c09d846707ca13a4005801d0c8a105c44f91d90426062c37d8729209d0356061814f08662b3415d81ed131222e445280d90039031e22d8132818749ac1f88495103102a6054815301860dfc09440c38076053c1bc826d023d02a611080a9070a053a054c39d059e028414689c106fe374c336810a80f749ac03d92508117118c23381528073022c01c91470f0a024a052c149021e0374798408b8072052404582e3039d022e134838303720df4152849b00df465418e818f06d900e601c8059039204cc037817b00b60dfc0dc406f80b209a420981cd026600e40e480b500de073c054828d0116029411b408b8116523c08a832a8153073c1c58413090e09040178acd01fe046415289af1172229409b83ca80df02d41348413085a37e414680d5061a0c5c0f9878f0f12046403789af046e22ec16b886b018606e412883590151030e06380c30b560a8a06acdf9051a10b405a828b052206e406a83150f1e049c134841300de08dc06182d7054652e40f340d5851606e413484131bf20a340f9806f018608dc1ba82a305ae0a942e680d483e74fb49ed41e78b9a079c015812b0225073602c81330072072491d82a501ff016c12c40a583320292045c3450231016605080390276206c050805d057646bc0f6838b0142101425387c3285a03fa01cc03900b2028404580ff864e07fa045c0590072073407f837d03e6022c193820c83e700ec19382068117121c3ba847f03e609f40458327044107ce2438775069e0d2c08f80d70551022e1c5840b08da1994af9808a81ff024c1c180fe839b0b148a3809283370e0c0fc40dd81ba026c0d54059807209a408c819b05c6073c17d8058833700e4b4d811880b3002c11b4039841e00e40e6923b01420a941ba80590372119c527828c80b3028415282690376104424384ab093e08dc45c90eb0b86443412b80590335073601c80a104d21044243820f03f6073c1c58463086648ec12e82a48073083c12d80390435048e0fd8241031a073201cc1bb03f6451c139875904aa00ec09181f32b72204440b910d0c5e112cac6803884e707ec16d848f056e54dc0f684330716118c12ece310681096e10781fb057600ec139841b2d11083e107825b103609a212dc81b043706ec24782e30822073c1c5846312c2145c45c866b114a0d841f195270549083e0508269041e0a9410d825986ea06e210dc0a104d2083c15281bb0822121c10d849f117243ac2e18257022a50a47ec421b8142119c231828d149e073a107c0a1041e118c23281cf04da04d2107c1bb0822121c24f88b9232a22943e093710f3908163429430825f1eb47f285f91fd9035606a812f03ce085401541e983f223fc0fb40e5823257b415f40e38926508a06fc17b0302051c50f814281b7036c1c293ef02f5036e1c181b88137)))) (q (q (ReplayFast.packedGroup 6 0x3972001c21f1daa08947698175085600e43fa814900860b3c0fd80031dca041476e809b05f23b5c2fa804081373b940848ee1020a3b7418893bd1bd256ec8b7400382ea0b3c18083071db23b5c4308003075601060208ee8801b023c060816d0292010c01f80c300ba012c21580390fea089410f82cf03f6055c0ae8151001a026c180830701aa1e2c1a58dfb0416036c35f804481b716d490b40d59f2e3e0c8028fd11f7605d443080030756010480e409b8266026c0a1928d0f2a014c2bc920481373d5c0858f5c801b05440ae8149008600fc06080610136164c48e8f5d001a3d549c385790db2194c86784e681375cec80b800d0c0a1e52030c08f01820524021803f01860174025842b00720c0406a809b0ca6018206ac1490086164c35f836f008a082a025c3031db6012c0ae81511fc63d4c49b8fdf020e591a061c08f0292030c32984a6818705240b680430336021401f803d003a039c01c408f8cb6030c060816d0292010c01f8653094e023c1c281490086060c0bf818715a21eb406a817c811f052402e804303063ba47f6808f086205fc0c381470916449c06ac45b01b5030e32d80c30292060c99e8096818705242f880c10cb6060c04b80430186035444e81490086060c35b8db281ab052402e8043063a04743718593284e126c9c9912f0312291c8ca928101a9030e0a4803f063a026c0b5811d0dc6494c061411d88fe2004adf40c38ca617c42fa85e70186397408e416b82d61b8c92987988183196c0b8816d0292060c04b8043007e060423f849b018106060a48043070a05fc0bd818702c2051a0b8c1490cb6194c02e822704463dfc10e8f9302ea196c0a4804303f6129c0c080030c2e05c472e84011f963fac1ee835d232a09fa0c0c2cf08063f840c08fe706121ccc7da80411fda1e841d5845b0fa9060608281091fbe3f8c2fa8fed00823ed42da916e82e3196c0a4822700ba3f820b6c583229a00ec105837d008a43e401c40d581aa3b6a0a1c1431ff2041c8044143821600347f941339e6a042c79d40d58112012c7f08053020e3f7a000c4bb000204ca043c7270dfa235c48c813a805b0354043802d04e2050c209848708d2127c02188bb149e056c9ef94f90516016c21a41438826121c23481f70f5a127c89385ad1176056c33e88a108fa50141d8402d810e03540c0817102b600b489381f6805b0354043817102b6050c016812c828705b4a1f800e805b0de401681428303122c2448219229a04b20b8c16d07be003a0b6c1dd27de0e140a14087810e0a8a06ac1ab02da528c06a416d8d7a06aa0b4c46704850596047808d0341058e0d783750555057e0e1825f035e130c094414f9f5a04820a2c2d527ce48e20a0c0db054904f60f7922a827713a43a2413389d2134a006c5090019023e047800c824f1694006410f8c9a0032085c4fd0019042627a800c820f13c4006410589de0032048c41d0121006e0d6801a820716ec0c840d581aa5c62038c73100e103fe0c9813c81ef03dc10a403f829200fa07ec6e904c503e6344836480130024133407180e2477415840ef8836104467040ed808a077a06cc2e9056a0de40c0408d811a003206ac38305dd025604a854b0019027604e88d0819f028402140c98c8a0982063c03b070a061c0cd80c7040e03240a4805d091607ec9f780390866403471790c103a6076a064c03b0415031e01d9251028a082a061c54702d20032021c03b001f010c73b800e81070e2c245841b08c60d02021c0c3008604cc041851f001d020e00781ed03fe43944e086850505010e0078697018611f40f6803f0276106c231808303fe27cc53890dd117222ec45e8185114a228443180c700860aea063c41b037627a410883b0818702140f6800f007e04ec20d846301aa07fc4f98a71094e22e4452800f007e04ec0f691952c3e1f044f482ba8107149400740438c62389c34b8239094e001c2ed80432bb6155c0f286390c060a72014c18d02c9003601485c9001900a6006802901f2020c4f2837d192100a607c800d01de036406380ed0062020c01484a7201a0e0c1be80ce805300c401484250106003440f84b523560df406180c91aa100a6041800d096a0df46a58d51005234e207cc00d01de036406380ed00622794599808301de2d8c006881f19ae0dd45aa941f1712403431684a681b303bc041846701fa2d8c24480d91712449c1ba8b6f16aa03e466b40d9810603bc07e800d283e036207ec0fd01860fa400640fd86fa104c243808303b103be077946f001903e6016828b0b5e030a077c5c10019032623485170cc20b2414a4083a946003202bc285085e3b6a016c42706f5003602b802d010609ec07780c30716121c082803b007e071c2319561117222941d1824b00162294016827b01de030c1c581050076015c01f800d038e118c11a89e9037638c43e08361019103bea46802d020a015c01d803f010600340e380e58cbe29247f240c9a32a03f2043c45b0071015e0168105070603e402b87850211015e02b8489091603f48a6823480af031c016912704f500b601680c301ca03e40508057021211a47b488bb128e23fc0648106805b039407c80a100ae042423480ef046a122c07f80fd005a127c45d894711fe021c08340ff81ca0dd407c40c9a95a032406340efad4a015a072c05b00af) (q (ReplayFast.packedGroup 6 0x8aca28805108bd00d68a6802b0176003c73b8327004f0df40174023800a587c166401b83be0dd40fc40198032017c00d401d801e03140b28eda803701bc00c869b0036437447e93d901e20fda00dc0192442009c225801923ea006c8b34019803a00d48ad8691004603fc98290dd01ea03a409c8018806b007401b8345001d007673b801d015200c401a8057001e1a4402c8b471682106c04480cd1686026c23e90dd030a507c1028b4c81372d3c90a83a88113015c05481010141016606b82e705e20224080805881130bc417380cd085e094cb058fb480af00d404480a901f609348a680d8806b02a4018805701f6453406c80fb246e03d48a68691019a00d42178edb028a03ba02bc031001e026c050847d09ca108402b40a9815202ac87180a0815701bc054d14d07e60f7c06c4035806a059c9108265042e4372050d14d169d006e2f6801a8137026c03a89812b224c1204dc265234201cc22595928107020c0104091811a043c771408ba176159425b40298482076c9ef954f005210d2031c41d14e2270445c866123bd016621b9668805f03b4152402b8052016402d948d005e00ac2bd806280d304b41ba802c8057125c02c802900b65234017842910321f3c3e4818900d203640c48497102e10a41c7808b2e4604ac01589b7076e02ac22781210f124e92045c5c30852166c089814f0aae292c0884069826e291c1db80ea80b301b4014c029229a022c03480290042024422d8058812303844d7848b117243acb0f84a7143a478ca958030811700a48a680a100d2038402c961f011600844d788bb012200c406e81c8812326bc45d886b013612ac05c81da80d303840148043229a587ca1f806901220b92034c42707ae0acc7179465052601a204dc119095608da048c0cf012205ec0bf900d032d02461bf8135008306bc806825e805303840108041012200a422d82a50392073c93594db036a08dc0648863117a1b92014c0910082026c014804b039e027e050800e80530084048809b000a116c08c948d005208da04dc45b0391024602080210d12024404d82bf1382078a04dc091004201040028689291a46ec103900d03b50246b4e80450042003c04880c724d6536c43681b5094e218c0644091ab4a0114041c18d018d010602180210082119c0418045291a026c04882b504be122432290bb0eb6170c058928a8123008404d844106ea287c048812c8137033c04bc1b906ea0a92041c0050042033c0208043291a058c2e18467093e22ec43588b921d6020c85d8e8301ae05bc08a833523c6097a041c2a503925a6411b40418086033c02082a7054a06c4155900d291a046a020c02108ce010c0678041039206c4030c1190956523411b404180421a242448477092e42ec514875b01ae0d341af832101950086020969b004204a4020805b0396018411082750822028414684690fe657e4255851711760914330943f0152251c14a811f028e1ff43d580830eb6054cabc80fd0b8601fe03f879480c301842e1804080c301040108129012e026c22c81d501ee00ac110948d00820084094806102a606740bb409b804204a4020805b012e072c0548146812f5a74020c097008209d4007802102524fbc0cf4097801e0e140a3406f803a003a020c041023e126c007803b02a60084037812880c716dc04e8063004a04ac0f54063832a018c0e8820903c205ca031c429071e08a409f80b508960fea010c06302a6033c146802104ea0dd408f961f229a09141108097201a072a04bc06302a6008413a804306ea047cb0f81be812317340684063804209d42328375023e587c122841d229a0884255806100da072a030c39d048a00bc4f981ca80430f5401c83d508ca0ca404b8221082600840e58f6900c222e404880b68043008412284650826025c256822080430ca4329802100c6025c110815b0946054c1bf842d028d008604b82210706003c010815b06ea128c08f815306fe051c05a9451093608c40d285d50bc100861c1800f0b9a00841bf8146812f45340564091891e43ac4528257022a46541b7808f8f824dc2036c003001d018e0db81c0807f003c021803f001e010c0cd8383037206bc15e8091201a06ec253961f0385018613a81bb0441012e0638152808b1274018951b03fa0a9c276804186fa003a01ed69b001d00de01d803e803b45344f282d2801b3f8c0ae8eda800700740c2816d0292010c01f800d05a6082c042800306fa001408f82ab006e43d421581890d7608b411984a7036a02bc8b4802b10ee21aca9a81dd0eee03ccadd401d801a0524021820b06fa007401bc04500710076006814900860df400e80ed0281007600682d3085605b40a48043007e000c87a808506fa047c002847f0eea0174ac18f53029a05a2006c14900ba010c01f800302da003401c849b006e0e0c1c2815f003a027c70785dd0faa465201bc0390bb600760a4805d0086022c1c182cd00c622ec00e822102a604a44e080371ba500760a48043224e430407c869303ed003601e8149008600fc1a9816d012e0c7414f8141070a051c0bf8161030d000e32e865b018605b40a4808f008600fc16780c103f60174025842b043e089401c800d1daa3b4c0ba80031dbe018477280411db201b43948653094e0074344837d059a0ab44458857224e0a0451440418ca6) (ReplayFast.packedGroup 5 0x1c006800900020bfc001803b0866005c01f801f0026029c0398a471492197c7e9814b07b200ba003c001000600eca4684328003002c00380d3001a002400380a7016600040a480170d2e08e4001800b007e017425381bd1f2607c486480250bbe482c915847d258a0432003c149000600fc02e80e50012052400b8697000618440a4805d0012005c11c8003007618ec0038fe3024e29ac0fb802d065200ccb2f82a3025e48aa003c14900ba00341678009002e000c00340018292017400682cf0012005c001803f0002043c7f2865f00223f8c003c60f0d2e08e4003938f0aae16447f08feb1ea61cb403584d711b2224c6ef8fcb00ee283429a4011802e08e4005812714d60862000c00d059e00240a48003007e01743a78fe70022129c3228fe50a5614dc7f08fdf0e4e021c37e813b226a0002008c00d0e9e16ec00b8149007601743288939217e267431785430b3e488a006c00b02920174001803f002e1a5c004803b086e0074006838502fd00360a495eb001a010c253400d8292183c2ed8651152602f4ad982a100f201d47a98fcb1fc23e4c08b81bb00e100260a48003007601740048437003a16ec00640098292000c01d803f00ba00240468edb0866523432f8090801300440a48003007616ec3a7973b001236b43ca4009862e0c4421983eb05660ae41f6800880230064008891c8033000c01f808d0b7620ca008c0030076052402e8edb08660044a5d80848023052400188330076017476d843307aa3b3400b861b0dee0ae40088ed906b6014200bc0030076005c0158432802f000c01f8083029201747bf8017009e01247988edb011a05642dd8fe2802f052402e8003007600fc0418f7f0366005c11e80a4802f0ca411e802102920174b1996390059002e001803b007e052402e80350866002c935801700320084091804a8033011401a8003001649ac945807b03ea05e4928849d040611f400c4045800600d4005814900ba00ec219926b002e00fc524865f011a4ac47844019800600ec01a80390fea002c99192250dc210cc34b823b229a011400c874f0b761a5c9ed85970cea1fdc30585370cb101162ca8154808707c40de8f92807f00fc02282be807f00c4008852f039200ec0f1846f0062004429781c9029252fc08a804300c6078a019c7f5029600e2013c05302e5004612a85c3004e528c8a380330056004401f40338b86528c02e85b50b76003c02b8031008610cc046801d1db600cc9528f5f1efe48ac0414057a946170c03640278b7e170c007803b00ae0214162802680af170c0078057005600e202bc7f50076009a028c2ab006a09fa01bc0990ca6))) (q (q (ReplayFast.packedGroup 4 0x75a006c001001e00ac0c481a3013a04f2005c001001e027c01c802b03120f7c12781a3027a113c07180968013000404f80e1001207240018001013e00e4005813108ca0182005c0390056000c000809f001e293c0e7846300c10026000800f0b860384001846900120194018800b0d0a0044006943f000a127c45d89472cc61d6c3ca8741002612ac4e081db149e008425b80d70051004e2348003000a127c45e88351176251c000800f048e23e432282070fde293c01587c30419004623480030002003c47f89511182127c538837f059a001438d817e801b000c020400b80060864255823e8013003411c8001001e170c2ed86970cf6038423480030046127c45d894711722294032948d2972155c01880810982002c0048069043246543ce81bb011d0026a4680e108d2000c011849f1176251c000800f0b86019400686970472176c33d855729720204260800b0012576c3429659052a598c0f487ab0eb603f403f400d81c211a40018023093e22ec4358001001e170c01090bb1d061d6c06b816f02e623a403281370f2a0a1c02a80688017070c47f82708013000400783bf01b1001e0268026800700f4000c009002e001c0008015008e14d2000c0030076052400b800d000210cc004800b000e02fc08180848017291ca32920a800f) (ReplayFast.packedGroup 3 0x3c0df8008800b000400785c3002a00240028021033218340038eaa800b000c24d88190f8e0fbc000800f0012194c2ed85d5002a027c12080df016a001400580a301262a1403e80990bee19cc01b400b8002003c2e1874d0f2a1c5404a40058ca606a4a28400380060014004800b0002003c2e1800d00220084344801301b210b400a8069143e070c2098295145242ec045815f0f56158c329806707a6423c9ad9094802b0004032800e80270044004800b0042000c002912700350046000800f0b8600240068003013e52a412781a31bf203a407a844d005e0364b50811506ea006c0d781c3024a097c2ed8653082a)) (q (ReplayFast.packedGroup 1 0x1b140004005903e0002001c5bf00030004007800900b60024000800f0006001416783bf0002003c0158189049e068c09e844f284d001600280030002) (ReplayFast.packedGroup 0 0x50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44202 : (runProg 6 (evenMask 217) (s44202,get4 s44202 0) p44202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h32 h60 h64 h80 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u32 Z1606 32)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s44202 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3195,(R (R Z7451 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z569,Z4182,Z569,Z569⟩,⟨Z1410,Z5015,Z1410,Z1410⟩,⟨(R u106 Z2182 106),(R Z6166 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩⟩,⟨⟨(R u65 Z128 65),Z3491,Z7582,(R u65 Z128 65)⟩,⟨Z904,Z4369,Z904,Z904⟩,⟨(R u93 Z1536 93),Z5210,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2332 45),Z6506,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z290,Z3758,Z290,Z290⟩,⟨Z1024,Z4735,Z1024,Z1024⟩,⟨Z1830,Z5410,Z1830,Z1830⟩,⟨(R u49 Z2528 49),Z6812,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4016,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1213 24),Z4847,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1969,Z5670,Z1969,Z1969⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R Z7192 u16 16) u80 80),(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z3304 120),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨Z605,Z4215,Z605,Z605⟩,⟨(R u32 Z1430 32),Z5067,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2217,Z6258,Z2217,Z2217⟩⟩,⟨⟨Z174,Z3564,Z7735,Z174⟩,⟨Z933,Z4415,Z933,Z933⟩,⟨Z1659,Z5241,Z1659,Z1659⟩,⟨(R u45 Z2386 45),Z6582,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3813,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1077 93),Z4759,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,Z5449,Z1848,Z1848⟩,⟨Z2575,Z6857,Z2575,Z2575⟩⟩,⟨⟨Z497,Z4064,Z497,Z497⟩,⟨Z1311,Z4909,Z1311,Z1311⟩,⟨Z2030,Z5954,Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R (R (R Z7484 u16 16) u80 80) u119 119),(R u1 Z43 1)⟩,⟨Z671,Z4263,Z671,Z671⟩,⟨(R u29 Z1475 29),Z5105,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2249,(R (R Z6322 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z190,Z3619,(R Z7799 u119 119),Z190⟩,⟨Z980,Z4494,Z980,Z980⟩,⟨Z1751,Z5301,Z1751,Z1751⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z6670 u64 64),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u103 Z344 103),Z3866,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1139,Z4786,Z1139,Z1139⟩,⟨Z1864,Z5519,Z1864,Z1864⟩,⟨Z2628,(R (R Z6944 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z524,Z4104,Z524,Z524⟩,⟨Z1348,Z4939,Z1348,Z1348⟩,⟨(R u103 Z2065 103),Z6022,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2999,(R (R Z7406 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3427,Z7517,(R u1 Z90 1)⟩,⟨Z767,Z4319,Z767,Z767⟩,⟨Z1500,Z5159,Z1500,Z1500⟩,⟨(R u45 Z2297 45),(R Z6386 u119 119),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z265,Z3675,Z265,Z265⟩,⟨Z998,Z4603,Z998,Z998⟩,⟨(R u103 Z1808 103),Z5340,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2511 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z380,Z3980,Z380,Z380⟩,⟨Z1160,Z4814,Z1160,Z1160⟩,⟨Z1937,Z5589,Z1937,Z1937⟩,⟨(R Z2757 u56 56),(R (R Z7080 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z550,Z4139,Z550,Z550⟩,⟨Z1382,Z4969,Z1382,Z1382⟩,⟨(R u109 Z2121 109),Z6090,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3062 60),(R (R Z7435 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3207 u125 125),(R (R Z7455 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z579,Z4194,Z579,Z579⟩,⟨(R u32 Z1414 32),Z5024,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u106 Z2186 106),Z6182,(R u106 Z2186 106),(R u106 Z2186 106)⟩⟩,⟨⟨Z141,Z3498,Z7612,Z141⟩,⟨Z908,Z4381,Z908,Z908⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5217,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u45 Z2339 45),Z6534,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z294,Z3762,Z294,Z294⟩,⟨Z1031,Z4739,Z1031,Z1031⟩,⟨Z1834,Z5422,Z1834,Z1834⟩,⟨(R u49 Z2532 49),Z6832,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z465,Z4032,Z465,Z465⟩,⟨Z1254,Z4866,Z1254,Z1254⟩,⟨Z1974,Z5693,Z1974,Z1974⟩,⟨(R u120 Z2877 120),(R (R Z7200 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3320,(R (R Z7471 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z612 u80 80),Z4220,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1442,Z5074,Z1442,Z1442⟩,⟨Z2225,(R (R Z6294 u16 16) u80 80),Z2225,Z2225⟩⟩,⟨⟨Z178,Z3575,(R Z7747 u64 64),Z178⟩,⟨Z957,Z4434,Z957,Z957⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5249,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2446,Z6602,Z2446,Z2446⟩⟩,⟨⟨Z329,Z3820,Z329,Z329⟩,⟨Z1095,Z4768,Z1095,Z1095⟩,⟨Z1852,Z5471,Z1852,Z1852⟩,⟨(R u49 Z2579 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u106 Z501 106),Z4072,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1323,Z4916,Z1323,Z1323⟩,⟨Z2048,Z5978,Z2048,Z2048⟩,⟨(R Z2942 u125 125),Z7311,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,Z7490,(R u65 Z63 65)⟩,⟨Z714,Z4280,Z714,Z714⟩,⟨(R u29 Z1483 29),Z5113,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2260,(R (R (R Z6334 u16 16) u80 80) u119 119),Z2260,Z2260⟩⟩,⟨⟨Z194,Z3635,Z7805,Z194⟩,⟨Z985,Z4507,Z985,Z985⟩,⟨(R u106 Z1756 106),Z5317,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2490 49),(R (R Z6698 u64 64) u119 119),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨(R Z1143 u88 88),Z4793,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1869,Z5530,Z1869,Z1869⟩,⟨(R u120 Z2661 120),Z6987,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z532,Z4122,Z532,Z532⟩,⟨Z1354,Z4947,Z1354,Z1354⟩,⟨(R u120 Z2070 120),Z6038,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u127 Z3038 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3451,Z7526,(R u1 Z100 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4324,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u32 (R u29 Z1504 29) 32),Z5181,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u45 Z2303 45),Z6406,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z275,Z3691,Z275,Z275⟩,⟨(R u24 Z1002 24),Z4616,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1818,Z5353,Z1818,Z1818⟩,⟨(R u113 Z2515 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3990,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1191,Z4821,Z1191,Z1191⟩,⟨Z1948,Z5608,Z1948,Z1948⟩,⟨Z2768,Z7085,Z2768,Z2768⟩⟩,⟨⟨Z556,Z4144,Z556,Z556⟩,⟨Z1388,Z4977,Z1388,Z1388⟩,⟨(R u106 Z2166 106),Z6106,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z3072 60),(R (R Z7439 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127),(R (R Z7459 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z588 u16 16),Z4199,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u32 Z1419 32),Z5049,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2197,Z6202,Z2197,Z2197⟩⟩,⟨⟨Z162,Z3505,Z7691,Z162⟩,⟨Z923,Z4387,Z923,Z923⟩,⟨(R u29 Z1567 29),Z5225,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),Z6550,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z298,Z3793,Z298,Z298⟩,⟨(R Z1038 u88 88),Z4746,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1838,Z5431,Z1838,Z1838⟩,⟨(R u113 Z2552 113),Z6841,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4050,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1286 93),Z4889,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2007 103),Z5759,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 (R Z2887 u119 119) 120),(R (R Z7294 u16 16) u80 80),(R u120 (R Z2887 u119 119) 120),(R u120 (R Z2887 u119 119) 120)⟩⟩⟩,⟨⟨⟨Z35,Z3326,(R (R (R Z7475 u16 16) u80 80) u119 119),Z35⟩,⟨(R Z616 u80 80),Z4236,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5089,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R Z2236 u111 111),(R (R Z6307 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z182,Z3593,(R Z7753 u64 64),Z182⟩,⟨Z962,Z4450,Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5268,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6618,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z333 103),Z3825,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1107 24),Z4772,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1856,Z5494,Z1856,Z1856⟩,⟨(R u49 Z2591 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u106 Z505 106),Z4083,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1330,Z4924,Z1330,Z1330⟩,⟨(R u103 Z2057 103),Z5995,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u106 Z2978 106),Z7343,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,Z7495,(R u65 Z67 65)⟩,⟨(R Z721 u80 80),Z4306,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),Z5122,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u106 Z2270 106),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨(R u65 Z232 65),Z3642,(R (R Z7829 u64 64) u119 119),(R u65 Z232 65)⟩,⟨(R u24 Z990 24),Z4568,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1787 u39 39),Z5325,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2495 49),Z6742,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3879,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1147 u88 88),Z4800,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),Z5549,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2678 u124 124),(R (R Z7069 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z541,Z4128,Z541,Z541⟩,⟨Z1358,Z4954,Z1358,Z1358⟩,⟨Z2074,Z6058,Z2074,Z2074⟩,⟨(R u127 Z3044 127),(R (R Z7415 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3456,Z7532,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4336,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1508 29),Z5195,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),Z6422,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z282,Z3719,Z282,Z282⟩,⟨(R u24 Z1006 24),Z4686,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1822,Z5373,Z1822,Z1822⟩,⟨(R u113 Z2519 113),Z6795,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3998,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z1198 u88 88) u119 119),Z4829,(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,⟨Z1957,Z5619,Z1957,Z1957⟩,⟨(R u120 Z2773 120),Z7092,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z560,Z4155,Z560,Z560⟩,⟨Z1396,Z4985,Z1396,Z1396⟩,⟨(R u106 Z2174 106),Z6126,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127),(R (R Z7463 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z594,Z4206,Z594,Z594⟩,⟨(R u32 Z1424 32),Z5060,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2210,(R Z6230 u64 64),Z2210,Z2210⟩⟩,⟨⟨Z166,Z3546,Z7710,Z166⟩,⟨Z929,Z4402,Z929,Z929⟩,⟨(R u93 Z1593 93),Z5233,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2363 109),(R Z6566 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z314,Z3799,Z314,Z314⟩,⟨Z1042,Z4753,Z1042,Z1042⟩,⟨Z1844,Z5438,Z1844,Z1844⟩,⟨(R u113 Z2556 113),Z6849,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z491,Z4058,Z491,Z491⟩,⟨(R u93 Z1299 93),Z4905,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2025 103) u111 111),Z5802,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u120 (R (R Z2891 u88 88) u119 119) 120),(R (R Z7300 u16 16) u80 80),(R u120 (R (R Z2891 u88 88) u119 119) 120),(R u120 (R (R Z2891 u88 88) u119 119) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,(R (R (R Z7479 u16 16) u80 80) u119 119),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4254,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1469 29),Z5097,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2241 u111 111),(R (R Z6314 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z186,Z3614,Z7776,Z186⟩,⟨Z970,Z4463,Z970,Z970⟩,⟨Z1735,Z5279,Z1735,Z1735⟩,⟨Z2473,(R Z6638 u119 119),Z2473,Z2473⟩⟩,⟨⟨Z340,Z3855,Z340,Z340⟩,⟨Z1120,Z4779,Z1120,Z1120⟩,⟨Z1860,Z5511,Z1860,Z1860⟩,⟨(R u113 Z2615 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z516,Z4087,Z516,Z516⟩,⟨Z1344,Z4931,Z1344,Z1344⟩,⟨(R u103 Z2061 103),Z6010,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2990,(R (R Z7402 u16 16) u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,Z7512,(R u65 Z71 65)⟩,⟨(R Z746 u16 16),Z4315,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1493 93),Z5133,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u106 Z2279 106),Z6366,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z256,Z3651,Z256,Z256⟩,⟨(R u24 Z994 24),Z4583,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 Z1796 103),Z5331,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2506 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z366,Z3974,Z366,Z366⟩,⟨(R u24 Z1152 24),Z4807,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z1917 109),Z5572,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2731 u119 119) u125 125),(R (R Z7074 u16 16) u80 80),(R (R Z2731 u119 119) u125 125),(R (R Z2731 u119 119) u125 125)⟩⟩,⟨⟨Z545,Z4134,Z545,Z545⟩,⟨Z1368,Z4961,Z1368,Z1368⟩,⟨(R u45 Z2096 45),Z6074,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u60 Z3055 60),(R (R (R Z7419 u16 16) u80 80) u119 119),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R Z7548 u119 119),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4352,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),Z5203,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2326 109),Z6438,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z286,Z3735,Z286,Z286⟩,⟨Z1017,Z4703,Z1017,Z1017⟩,⟨Z1826,Z5385,Z1826,Z1826⟩,⟨(R u49 Z2523 49),Z6808,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4004,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 (R u24 Z1206 24) 32),Z4839,(R u32 (R u24 Z1206 24) 32),(R u32 (R u24 Z1206 24) 32)⟩,⟨Z1963,Z5641,Z1963,Z1963⟩,⟨Z2777,(R Z7148 u119 119),Z2777,Z2777⟩⟩,⟨⟨Z564,Z4168,Z564,Z564⟩,⟨Z1406,Z4993,Z1406,Z1406⟩,⟨(R u106 Z2178 106),Z6142,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3180 u64 64),(R (R Z7447 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3197,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z4 1)⟩,⟨Z573,Z4183,Z573,Z573⟩,⟨Z1411,Z5016,Z1411,Z1411⟩,⟨(R u106 Z2183 106),Z6170,(R u106 Z2183 106),(R u106 Z2183 106)⟩⟩,⟨⟨(R u65 Z129 65),Z3493,Z7590,(R u65 Z129 65)⟩,⟨Z905,Z4370,Z905,Z905⟩,⟨(R Z1552 u96 96),Z5212,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2333 45),(R Z6518 u119 119),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z291,Z3759,Z291,Z291⟩,⟨Z1025,Z4736,Z1025,Z1025⟩,⟨Z1831,Z5418,Z1831,Z1831⟩,⟨(R u49 Z2529 49),Z6829,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z455,Z4027,Z455,Z455⟩,⟨(R u32 (R u24 Z1215 24) 32),Z4859,(R u32 (R u24 Z1215 24) 32),(R u32 (R u24 Z1215 24) 32)⟩,⟨Z1970,Z5674,Z1970,Z1970⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7194 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3317,(R (R Z7468 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z606,Z4216,Z606,Z606⟩,⟨(R u60 (R u32 Z1431 32) 60),Z5068,(R u60 (R u32 Z1431 32) 60),(R u60 (R u32 Z1431 32) 60)⟩,⟨Z2218,Z6262,Z2218,Z2218⟩⟩,⟨⟨Z175,Z3566,(R Z7740 u64 64),Z175⟩,⟨Z934,Z4422,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5242,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2395 45),(R Z6586 u119 119),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z324 u39 39),Z3816,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u93 Z1082 93),Z4762,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1849,Z5452,Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z6863,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u106 Z498 106),Z4066,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1316,Z4911,Z1316,Z1316⟩,⟨Z2041,Z5958,Z2041,Z2041⟩,⟨(R u113 Z2933 113),Z7307,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u119 119),(R u1 Z44 1)⟩,⟨(R Z692 u16 16),Z4267,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1476 29),Z5106,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2250 60),(R (R Z6323 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z191,Z3620,Z7800,Z191⟩,⟨Z981,Z4495,Z981,Z981⟩,⟨(R u106 Z1752 106),Z5305,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z6674 u119 119),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u103 Z345 103),Z3868,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1140,Z4787,Z1140,Z1140⟩,⟨Z1865,Z5522,Z1865,Z1865⟩,⟨(R u60 Z2648 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z525,Z4114,Z525,Z525⟩,⟨Z1349,Z4942,Z1349,Z1349⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z6026 u64 64),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u60 Z3009 60),(R (R (R Z7407 u16 16) u80 80) u119 119),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,Z7520,(R u1 Z91 1)⟩,⟨(R Z771 u80 80),Z4320,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u32 (R u29 Z1501 29) 32),Z5160,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u45 Z2298 45),Z6390,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z267,Z3677,Z267,Z267⟩,⟨Z999,Z4604,Z999,Z999⟩,⟨(R u103 Z1809 103),Z5342,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2512 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z383,Z3982,Z383,Z383⟩,⟨Z1161,Z4816,Z1161,Z1161⟩,⟨Z1940,Z5592,Z1940,Z1940⟩,⟨(R u120 Z2762 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z551,Z4140,Z551,Z551⟩,⟨Z1383,Z4970,Z1383,Z1383⟩,⟨(R u109 Z2122 109),Z6094,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3066 60),(R (R Z7436 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3208 u125 125),(R (R Z7456 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z580,Z4195,Z580,Z580⟩,⟨Z1416,Z5027,Z1416,Z1416⟩,⟨(R u106 Z2187 106),Z6190,(R u106 Z2187 106),(R u106 Z2187 106)⟩⟩,⟨⟨Z158,Z3500,(R Z7614 u119 119),Z158⟩,⟨Z920,Z4384,Z920,Z920⟩,⟨(R u32 (R u29 Z1556 29) 32),Z5220,(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6538,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z295,Z3763,Z295,Z295⟩,⟨Z1035,Z4741,Z1035,Z1035⟩,⟨Z1835,Z5425,Z1835,Z1835⟩,⟨(R u113 Z2549 113),Z6833,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z470,Z4042,Z470,Z470⟩,⟨(R u29 Z1255 29),Z4870,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z5696,Z1975,Z1975⟩,⟨(R u120 Z2878 120),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,(R (R Z7472 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z613 u80 80),Z4231,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1447,Z5083,Z1447,Z1447⟩,⟨Z2229,(R (R Z6298 u16 16) u80 80),Z2229,Z2229⟩⟩,⟨⟨Z179,Z3579,Z7748,Z179⟩,⟨Z958,Z4435,Z958,Z958⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5252,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2456 u64 64),Z6606,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u103 Z330 103),Z3821,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1096 24),Z4769,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1853,Z5475,Z1853,Z1853⟩,⟨(R u49 Z2586 49),Z6918,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z502,Z4074,Z502,Z502⟩,⟨Z1327,Z4919,Z1327,Z1327⟩,⟨(R (R Z2051 u39 39) u56 56),Z5986,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2946,Z7313,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,Z7491,(R u65 Z64 65)⟩,⟨(R Z718 u80 80),Z4290,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),Z5117,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2261 60),(R (R Z6342 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3637,Z7806,(R u1 Z195 1)⟩,⟨Z986,Z4508,Z986,Z986⟩,⟨(R u106 Z1758 106),Z5318,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2491 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z354,Z3876,Z354,Z354⟩,⟨(R Z1144 u88 88),Z4794,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1870,Z5542,Z1870,Z1870⟩,⟨(R u120 Z2666 120),(R Z7015 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z533,Z4123,Z533,Z533⟩,⟨Z1355,Z4950,Z1355,Z1355⟩,⟨Z2071,(R (R Z6042 u16 16) u80 80),Z2071,Z2071⟩,⟨Z3041,(R (R Z7412 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,Z7528,(R u1 Z101 1)⟩,⟨Z830,Z4332,Z830,Z830⟩,⟨(R u29 Z1505 29),Z5185,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2304 45),Z6410,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z276,Z3694,Z276,Z276⟩,⟨Z1003,Z4674,Z1003,Z1003⟩,⟨Z1819,Z5357,Z1819,Z1819⟩,⟨(R u113 Z2516 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3991,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1195 u88 88),Z4824,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1949,Z5611,Z1949,Z1949⟩,⟨Z2769,Z7086,Z2769,Z2769⟩⟩,⟨⟨Z557,Z4151,Z557,Z557⟩,⟨Z1391,Z4979,Z1391,Z1391⟩,⟨(R u106 Z2170 106),(R (R Z6110 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7440 u16 16) u80 80) u119 119),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R (R Z3259 u119 119) u125 125) 127),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R Z590 u16 16),Z4201,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 (R u32 Z1420 32) 60),Z5057,(R u60 (R u32 Z1420 32) 60),(R u60 (R u32 Z1420 32) 60)⟩,⟨Z2198,Z6206,Z2198,Z2198⟩⟩,⟨⟨Z163,Z3506,Z7705,Z163⟩,⟨Z924,Z4388,Z924,Z924⟩,⟨(R u93 Z1590 93),Z5226,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6554 u119 119),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z299,Z3794,Z299,Z299⟩,⟨Z1039,Z4749,Z1039,Z1039⟩,⟨Z1839,Z5433,Z1839,Z1839⟩,⟨(R u113 Z2553 113),Z6842,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z486,Z4051,Z486,Z486⟩,⟨(R u93 Z1287 93),Z4892,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2010 103),Z5774,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 (R (R Z2888 u88 88) u119 119) 120),(R (R Z7296 u16 16) u80 80),(R u120 (R (R Z2888 u88 88) u119 119) 120),(R u120 (R (R Z2888 u88 88) u119 119) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,(R (R Z7476 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z617 u80 80),Z4246,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1462 u96 96) u124 124),Z5092,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R Z2237 u111 111),(R (R Z6309 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z183,Z3595,Z7769,Z183⟩,⟨Z967,Z4451,Z967,Z967⟩,⟨Z1712,Z5271,Z1712,Z1712⟩,⟨(R (R Z2460 u16 16) u64 64),Z6622,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,⟨(R u24 Z1108 24),Z4774,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1857,Z5497,Z1857,Z1857⟩,⟨(R u113 Z2603 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z506,Z4084,Z506,Z506⟩,⟨Z1335,Z4925,Z1335,Z1335⟩,⟨(R u103 Z2058 103),Z5998,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2979,(R (R Z7398 u16 16) u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3390,(R Z7497 u119 119),(R u65 Z68 65)⟩,⟨Z722,Z4307,Z722,Z722⟩,⟨(R u93 Z1489 93),Z5125,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u106 Z2272 106),Z6350,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨(R u65 Z233 65),Z3644,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z991,Z4571,Z991,Z991⟩,⟨(R Z1788 u39 39),Z5327,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2497 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z360,Z3881,Z360,Z360⟩,⟨Z1148,Z4801,Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z5553,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z542,Z4130,Z542,Z542⟩,⟨Z1359,Z4956,Z1359,Z1359⟩,⟨(R u120 Z2075 120),Z6062,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3045,(R (R Z7416 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,Z7533,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4347,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1509 29),Z5196,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2317 109),Z6426,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z283,Z3721,Z283,Z283⟩,⟨(R u24 Z1007 24),Z4687,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1823,Z5376,Z1823,Z1823⟩,⟨(R u113 Z2520 113),Z6799,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3999,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R Z1199 u88 88) u119 119),Z4832,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨Z1960,Z5620,Z1960,Z1960⟩,⟨(R u120 Z2774 120),Z7093,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z561,Z4156,Z561,Z561⟩,⟨Z1401,Z4986,Z1401,Z1401⟩,⟨(R u106 Z2175 106),Z6130,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7444 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R u120 Z3292 120) 127),(R (R (R Z7464 u16 16) u80 80) u119 119),(R u65 Z23 65)⟩,⟨Z599,Z4207,Z599,Z599⟩,⟨(R u32 Z1425 32),Z5061,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2211,Z6238,Z2211,Z2211⟩⟩,⟨⟨Z167,Z3547,(R Z7711 u64 64),Z167⟩,⟨Z930,Z4403,Z930,Z930⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5235,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2364 109),Z6570,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z317,Z3800,Z317,Z317⟩,⟨(R u29 Z1044 29),Z4754,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,Z5441,Z1845,Z1845⟩,⟨(R u113 Z2557 113),Z6850,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4059,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1304,Z4906,Z1304,Z1304⟩,⟨(R (R (R u103 Z2027 103) u111 111) u119 119),Z5805,(R (R (R u103 Z2027 103) u111 111) u119 119),(R (R (R u103 Z2027 103) u111 111) u119 119)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7301 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,(R (R Z7480 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4256,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1471 29),Z5100,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2242,(R (R Z6315 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨Z187,Z3615,(R Z7781 u64 64),Z187⟩,⟨Z971,Z4478,Z971,Z971⟩,⟨(R Z1736 u42 42),Z5280,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2475,(R Z6650 u64 64),Z2475,Z2475⟩⟩,⟨⟨(R u103 Z341 103),Z3860,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1127,Z4782,Z1127,Z1127⟩,⟨Z1861,Z5512,Z1861,Z1861⟩,⟨(R u113 Z2616 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z518,Z4099,Z518,Z518⟩,⟨Z1345,Z4932,Z1345,Z1345⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z6014 u119 119),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u106 Z2991 106),(R (R Z7403 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨Z87,Z3418,Z7513,Z87⟩,⟨(R Z747 u16 16),Z4316,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1494 93),Z5148,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u106 Z2281 106),Z6374,(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z261,Z3656,Z261,Z261⟩,⟨(R u24 Z995 24),Z4584,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u103 Z1797 103),Z5334,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2508 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3975,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1154 24),Z4808,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1924,Z5575,Z1924,Z1924⟩,⟨Z2734,(R (R Z7075 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,⟨Z1370,Z4964,Z1370,Z1370⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6078,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3056 60),(R (R Z7421 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,(R Z7551 u64 64),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4362,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),Z5206,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6494,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z287,Z3739,Z287,Z287⟩,⟨Z1018,Z4704,Z1018,Z1018⟩,⟨Z1827,Z5388,Z1827,Z1827⟩,⟨(R u49 Z2524 49),Z6809,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4012,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1207 24),Z4840,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1965,Z5645,Z1965,Z1965⟩,⟨Z2778,(R (R Z7173 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z565,Z4170,Z565,Z565⟩,⟨Z1407,Z4997,Z1407,Z1407⟩,⟨(R u106 Z2179 106),Z6146,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3181 u64 64),(R (R Z7448 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3205 u125 125),(R (R Z7453 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z574,Z4184,Z574,Z574⟩,⟨Z1412,Z5019,Z1412,Z1412⟩,⟨(R u106 Z2184 106),(R (R Z6173 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩⟩,⟨⟨(R u65 Z130 65),Z3495,Z7605,(R u65 Z130 65)⟩,⟨Z906,Z4374,Z906,Z906⟩,⟨Z1553,Z5213,Z1553,Z1553⟩,⟨(R u45 Z2337 45),Z6522,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z292,Z3760,Z292,Z292⟩,⟨Z1029,Z4737,Z1029,Z1029⟩,⟨Z1832,Z5419,Z1832,Z1832⟩,⟨(R u49 Z2530 49),Z6830,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z459,Z4030,Z459,Z459⟩,⟨(R u32 (R u24 Z1218 24) 32),Z4862,(R u32 (R u24 Z1218 24) 32),(R u32 (R u24 Z1218 24) 32)⟩,⟨Z1971,Z5675,Z1971,Z1971⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R Z7195 u16 16) u80 80),(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3318,(R (R Z7469 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z607,Z4218,Z607,Z607⟩,⟨(R u60 (R u32 Z1432 32) 60),Z5071,(R u60 (R u32 Z1432 32) 60),(R u60 (R u32 Z1432 32) 60)⟩,⟨Z2223,Z6270,Z2223,Z2223⟩⟩,⟨⟨Z176,Z3572,Z7741,Z176⟩,⟨Z936,Z4423,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5245,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,Z6590,Z2435,Z2435⟩⟩,⟨⟨(R Z325 u39 39),Z3817,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1083 93),Z4763,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z5467,Z1850,Z1850⟩,⟨(R u49 Z2577 49),(R Z6868 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z499,Z4070,Z499,Z499⟩,⟨Z1321,Z4912,Z1321,Z1321⟩,⟨Z2043,(R (R Z5970 u16 16) u80 80),Z2043,Z2043⟩,⟨(R u113 Z2934 113),Z7309,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,(R (R Z7486 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z694 u16 16),Z4268,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1477 29),Z5109,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2252 60),(R (R Z6326 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z192,Z3632,Z7801,Z192⟩,⟨Z983,Z4496,Z983,Z983⟩,⟨(R u106 Z1753 106),Z5313,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z6690 u119 119),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R u103 Z346 103),Z3873,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1141,Z4789,Z1141,Z1141⟩,⟨Z1866,Z5523,Z1866,Z1866⟩,⟨(R Z2651 u56 56),Z6948,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z529,Z4115,Z529,Z529⟩,⟨Z1352,Z4943,Z1352,Z1352⟩,⟨(R u120 Z2068 120),Z6030,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3025 u63 63),(R (R Z7408 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3437,Z7522,(R u1 Z92 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4322,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z5163,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u45 Z2300 45),Z6394,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z268,Z3689,Z268,Z268⟩,⟨(R u24 Z1000 24),Z4614,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u103 Z1810 103),Z5347,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2513 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z386,Z3983,Z386,Z386⟩,⟨Z1167,Z4817,Z1167,Z1167⟩,⟨Z1943,Z5593,Z1943,Z1943⟩,⟨(R u120 Z2763 120),Z7082,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z554,Z4142,Z554,Z554⟩,⟨Z1384,Z4973,Z1384,Z1384⟩,⟨(R u106 Z2164 106),(R Z6098 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3067 60),(R (R Z7437 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3209 u125 125),(R (R (R Z7457 u16 16) u80 80) u119 119),(R u1 Z12 1)⟩,⟨Z581,Z4196,Z581,Z581⟩,⟨(R u60 Z1417 60),Z5042,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2188 106),Z6194,(R u106 Z2188 106),(R u106 Z2188 106)⟩⟩,⟨⟨Z159,Z3501,(R Z7617 u64 64),Z159⟩,⟨Z921,Z4385,Z921,Z921⟩,⟨(R u29 Z1564 29),Z5222,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),Z6542,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z296,Z3764,Z296,Z296⟩,⟨(R Z1036 u88 88),Z4742,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1836,Z5426,Z1836,Z1836⟩,⟨(R u113 Z2550 113),Z6839,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z471,Z4043,Z471,Z471⟩,⟨Z1278,Z4871,Z1278,Z1278⟩,⟨Z1976,Z5700,Z1976,Z1976⟩,⟨(R u120 Z2880 120),Z7206,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨(R Z614 u80 80),Z4234,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1453,Z5086,Z1453,Z1453⟩,⟨Z2231,(R (R Z6305 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨Z180,Z3589,Z7749,Z180⟩,⟨Z959,Z4446,Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5253,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2457 u16 16),Z6610,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z331,Z3823,Z331,Z331⟩,⟨(R u24 Z1099 24),Z4770,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1854,Z5476,Z1854,Z1854⟩,⟨(R u49 Z2587 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u106 Z503 106),Z4075,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1328,Z4922,Z1328,Z1328⟩,⟨(R (R Z2053 u39 39) u56 56),Z5990,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u60 Z2959 60),Z7314,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,Z7492,(R u65 Z65 65)⟩,⟨(R Z719 u80 80),Z4295,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),Z5118,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2262 60),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,(R Z7822 u64 64),(R u65 Z221 65)⟩,⟨Z988,Z4556,Z988,Z988⟩,⟨Z1761,Z5321,Z1761,Z1761⟩,⟨(R u49 Z2493 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3877,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1145 u88 88),Z4797,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1871,Z5545,Z1871,Z1871⟩,⟨(R u120 Z2667 120),Z7054,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z536,Z4124,Z536,Z536⟩,⟨Z1356,Z4952,Z1356,Z1356⟩,⟨(R u120 Z2072 120),Z6046,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u127 Z3042 127),(R (R Z7413 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3454,Z7529,(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4333,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),Z5193,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2312 45),Z6414,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z277,Z3716,Z277,Z277⟩,⟨Z1004,Z4675,Z1004,Z1004⟩,⟨Z1820,Z5358,Z1820,Z1820⟩,⟨(R u113 Z2517 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3992,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1196 u88 88) u119 119),Z4826,(R (R Z1196 u88 88) u119 119),(R (R Z1196 u88 88) u119 119)⟩,⟨Z1951,Z5612,Z1951,Z1951⟩,⟨(R u120 Z2771 120),Z7088,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z558,Z4152,Z558,Z558⟩,⟨Z1394,Z4981,Z1394,Z1394⟩,⟨(R u106 Z2171 106),Z6114,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7441 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7461 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z591 u16 16),Z4202,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1422 60),Z5058,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2199,Z6210,Z2199,Z2199⟩⟩,⟨⟨Z164,Z3531,Z7706,Z164⟩,⟨Z926,Z4398,Z926,Z926⟩,⟨(R u93 Z1591 93),Z5229,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6558,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z300,Z3795,Z300,Z300⟩,⟨(R Z1040 u88 88),Z4751,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1840,Z5434,Z1840,Z1840⟩,⟨(R u113 Z2554 113),(R Z6847 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z488,Z4052,Z488,Z488⟩,⟨(R u93 Z1292 93),Z4896,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2016 103),Z5777,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 (R (R Z2889 u88 88) u119 119) 120),(R (R Z7298 u16 16) u80 80),(R u120 (R (R Z2889 u88 88) u119 119) 120),(R u120 (R (R Z2889 u88 88) u119 119) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3333,(R (R Z7477 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4247,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1464 u96 96) u124 124),Z5093,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R Z2238 u111 111),(R (R Z6310 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z184,Z3596,Z7770,Z184⟩,⟨Z968,Z4452,Z968,Z968⟩,⟨(R Z1733 u42 42),Z5272,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6626 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z335 103),Z3848,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1111 24),Z4775,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1858,Z5501,Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,⟨Z1336,Z4927,Z1336,Z1336⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6006,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u106 Z2982 106),(R (R Z7400 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,Z7498,(R u65 Z69 65)⟩,⟨Z724,Z4313,Z724,Z724⟩,⟨(R u93 Z1490 93),Z5129,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2275,Z6358,Z2275,Z2275⟩⟩,⟨⟨Z244,Z3645,Z244,Z244⟩,⟨Z992,Z4572,Z992,Z992⟩,⟨Z1789,Z5328,Z1789,Z1789⟩,⟨(R u49 Z2502 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u24 Z363 24),Z3923,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1149 24),Z4803,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5554,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z543,Z4131,Z543,Z543⟩,⟨Z1360,Z4957,Z1360,Z1360⟩,⟨(R u120 Z2076 120),Z6066,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3049 u124 124),(R (R Z7417 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,Z7537,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4350,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1510 29),Z5198,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2322 109),Z6430,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z284,Z3722,Z284,Z284⟩,⟨(R u24 Z1008 24),Z4688,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1824,Z5377,Z1824,Z1824⟩,⟨(R u113 Z2521 113),Z6800,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4002,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 (R u24 Z1203 24) 32),Z4833,(R u32 (R u24 Z1203 24) 32),(R u32 (R u24 Z1203 24) 32)⟩,⟨Z1961,Z5623,Z1961,Z1961⟩,⟨(R u120 Z2775 120),Z7099,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z562,Z4166,Z562,Z562⟩,⟨Z1402,Z4989,Z1402,Z1402⟩,⟨(R u106 Z2176 106),Z6134,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3158,(R (R Z7445 u16 16) u80 80),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3293 127),(R (R Z7465 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z600,Z4213,Z600,Z600⟩,⟨(R u60 (R u32 Z1426 32) 60),Z5063,(R u60 (R u32 Z1426 32) 60),(R u60 (R u32 Z1426 32) 60)⟩,⟨Z2212,Z6242,Z2212,Z2212⟩⟩,⟨⟨Z172,Z3550,Z7733,Z172⟩,⟨Z931,Z4404,Z931,Z931⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5237,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2365 109),Z6574,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z321,Z3810,Z321,Z321⟩,⟨(R u93 Z1070 93),Z4755,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,Z5445,Z1846,Z1846⟩,⟨(R u113 Z2558 113),(R Z6855 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4062,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1307,Z4907,Z1307,Z1307⟩,⟨(R (R (R u103 Z2028 103) u111 111) u119 119),Z5809,(R (R (R u103 Z2028 103) u111 111) u119 119),(R (R (R u103 Z2028 103) u111 111) u119 119)⟩,⟨Z2893,(R (R (R Z7303 u16 16) u80 80) u119 119),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,(R (R Z7481 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4258,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1472 29),Z5102,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2247,(R (R Z6318 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨Z188,Z3616,Z7797,Z188⟩,⟨Z972,Z4480,Z972,Z972⟩,⟨(R Z1737 u42 42),Z5283,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2478,Z6654,Z2478,Z2478⟩⟩,⟨⟨(R u103 Z342 103),Z3861,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1128,Z4784,Z1128,Z1128⟩,⟨Z1862,Z5515,Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z519,Z4102,Z519,Z519⟩,⟨Z1346,Z4935,Z1346,Z1346⟩,⟨(R u103 Z2063 103),Z6018,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u106 Z2992 106),(R (R Z7404 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨Z88,Z3422,Z7515,Z88⟩,⟨(R Z748 u16 16),Z4317,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1496 93),Z5152,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u106 Z2283 106),Z6378,(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z262,Z3671,Z262,Z262⟩,⟨(R u24 Z996 24),Z4599,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u103 Z1798 103),Z5335,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2509 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3978,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1155 24),Z4811,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1934,Z5579,Z1934,Z1934⟩,⟨Z2754,(R (R Z7076 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z547,Z4136,Z547,Z547⟩,⟨Z1380,Z4966,Z1380,Z1380⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6082,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3060 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,Z7578,(R u65 Z126 65)⟩,⟨Z883,Z4363,Z883,Z883⟩,⟨(R u93 Z1534 93),Z5208,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2329,Z6498,Z2329,Z2329⟩⟩,⟨⟨Z288,Z3741,Z288,Z288⟩,⟨Z1019,Z4733,Z1019,Z1019⟩,⟨Z1828,Z5403,Z1828,Z1828⟩,⟨(R u49 Z2525 49),Z6810,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4014,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 (R u24 Z1209 24) 32),Z4843,(R u32 (R u24 Z1209 24) 32),(R u32 (R u24 Z1209 24) 32)⟩,⟨Z1966,Z5666,Z1966,Z1966⟩,⟨Z2780,(R (R Z7188 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z567,Z4171,Z567,Z567⟩,⟨Z1408,Z5000,Z1408,Z1408⟩,⟨(R u106 Z2180 106),Z6150,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3182 u64 64),(R (R (R Z7449 u16 16) u80 80) u119 119),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3206 u125 125),(R (R Z7454 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z575,Z4192,Z575,Z575⟩,⟨Z1413,Z5023,Z1413,Z1413⟩,⟨(R u106 Z2185 106),Z6178,(R u106 Z2185 106),(R u106 Z2185 106)⟩⟩,⟨⟨Z139,Z3496,(R Z7608 u119 119),Z139⟩,⟨Z907,Z4376,Z907,Z907⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5216,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u45 Z2338 45),(R Z6530 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z293,Z3761,Z293,Z293⟩,⟨Z1030,Z4738,Z1030,Z1030⟩,⟨Z1833,Z5421,Z1833,Z1833⟩,⟨(R u49 Z2531 49),Z6831,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z460,Z4031,Z460,Z460⟩,⟨(R (R u24 Z1224 24) u56 56),Z4863,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z1972,Z5678,Z1972,Z1972⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R Z7196 u16 16) u80 80),(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3319,(R (R (R Z7470 u16 16) u80 80) u119 119),(R u65 Z29 65)⟩,⟨Z611,Z4219,Z611,Z611⟩,⟨Z1441,Z5073,Z1441,Z1441⟩,⟨Z2224,(R Z6278 u119 119),Z2224,Z2224⟩⟩,⟨⟨Z177,Z3574,Z7742,Z177⟩,⟨Z941,Z4430,Z941,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5248,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2440,Z6594,Z2440,Z2440⟩⟩,⟨⟨Z328,Z3818,Z328,Z328⟩,⟨Z1091,Z4766,Z1091,Z1091⟩,⟨Z1851,Z5468,Z1851,Z1851⟩,⟨(R u49 Z2578 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u106 Z500 106),Z4071,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1322,Z4915,Z1322,Z1322⟩,⟨Z2045,Z5974,Z2045,Z2045⟩,⟨(R u113 Z2939 113),Z7310,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨(R Z695 u16 16),Z4278,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1479 29),Z5110,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u60 Z2259 60),(R (R Z6330 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z193,Z3633,(R Z7802 u64 64),Z193⟩,⟨Z984,Z4506,Z984,Z984⟩,⟨(R u106 Z1755 106),Z5314,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z6694 u119 119),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z347,Z3874,Z347,Z347⟩,⟨(R Z1142 u88 88),Z4790,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1867,Z5527,Z1867,Z1867⟩,⟨(R u120 Z2660 120),Z6951,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z531,Z4116,Z531,Z531⟩,⟨Z1353,Z4946,Z1353,Z1353⟩,⟨Z2069,Z6034,Z2069,Z2069⟩,⟨(R u127 Z3037 127),(R (R Z7409 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3439,Z7524,(R u1 Z99 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4323,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u32 (R u29 Z1503 29) 32),Z5178,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u45 Z2301 45),(R Z6398 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z270,Z3690,Z270,Z270⟩,⟨(R u24 Z1001 24),Z4615,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1815,Z5350,Z1815,Z1815⟩,⟨(R u113 Z2514 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z392,Z3986,Z392,Z392⟩,⟨Z1186,Z4820,Z1186,Z1186⟩,⟨Z1946,Z5596,Z1946,Z1946⟩,⟨(R u120 Z2764 120),Z7084,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z555,Z4143,Z555,Z555⟩,⟨Z1385,Z4974,Z1385,Z1385⟩,⟨(R u106 Z2165 106),Z6102,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z3068 60),(R (R Z7438 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3244 127),(R (R Z7458 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z585,Z4198,Z585,Z585⟩,⟨(R u32 Z1418 32),Z5045,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,Z6198,Z2189,Z2189⟩⟩,⟨⟨Z160,Z3503,Z7689,Z160⟩,⟨Z922,Z4386,Z922,Z922⟩,⟨(R u29 Z1565 29),Z5223,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2358 109),Z6546,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z297,Z3765,Z297,Z297⟩,⟨(R Z1037 u88 88),Z4745,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1837,Z5429,Z1837,Z1837⟩,⟨(R u113 Z2551 113),Z6840,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z480,Z4044,Z480,Z480⟩,⟨(R u93 Z1281 93),Z4874,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2004 103),Z5756,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2883 120),(R (R Z7293 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,(R (R Z7474 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z615,Z4235,Z615,Z615⟩,⟨(R Z1460 u96 96),Z5088,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨Z2235,(R (R Z6306 u16 16) u80 80),Z2235,Z2235⟩⟩,⟨⟨Z181,Z3591,(R Z7750 u119 119),Z181⟩,⟨Z960,Z4447,Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5256,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6614 u119 119),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z332,Z3824,Z332,Z332⟩,⟨Z1102,Z4771,Z1102,Z1102⟩,⟨Z1855,Z5479,Z1855,Z1855⟩,⟨(R u49 Z2588 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u106 Z504 106),Z4082,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1329,Z4923,Z1329,Z1329⟩,⟨(R (R Z2055 u39 39) u56 56),Z5994,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R Z2971 u42 42),(R Z7316 u119 119),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3384,Z7494,(R u65 Z66 65)⟩,⟨(R Z720 u80 80),Z4296,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),Z5121,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u106 Z2269 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R Z7826 u64 64),(R u65 Z227 65)⟩,⟨Z989,Z4567,Z989,Z989⟩,⟨Z1765,Z5322,Z1765,Z1765⟩,⟨(R u49 Z2494 49),Z6735,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z357,Z3878,Z357,Z357⟩,⟨Z1146,Z4799,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5546,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2673 120),(R (R Z7068 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z539,Z4126,Z539,Z539⟩,⟨Z1357,Z4953,Z1357,Z1357⟩,⟨(R u120 Z2073 120),Z6050,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u127 Z3043 127),(R (R Z7414 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3455,(R Z7530 u64 64),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4334,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),Z5194,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),Z6418,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z281,Z3718,Z281,Z281⟩,⟨Z1005,Z4676,Z1005,Z1005⟩,⟨Z1821,Z5361,Z1821,Z1821⟩,⟨(R u113 Z2518 113),Z6793,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3994,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R (R Z1197 u88 88) u119 119),Z4828,(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,⟨Z1954,Z5615,Z1954,Z1954⟩,⟨(R u120 Z2772 120),(R Z7091 u119 119),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z559,Z4154,Z559,Z559⟩,⟨Z1395,Z4982,Z1395,Z1395⟩,⟨(R u106 Z2173 106),Z6118,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7442 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127),(R (R Z7462 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z593,Z4203,Z593,Z593⟩,⟨(R u60 Z1423 60),Z5059,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2209,(R Z6218 u119 119),Z2209,Z2209⟩⟩,⟨⟨Z165,Z3545,Z7709,Z165⟩,⟨Z927,Z4399,Z927,Z927⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5230,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6562,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z308,Z3797,Z308,Z308⟩,⟨(R Z1041 u88 88),Z4752,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1842,Z5437,Z1842,Z1842⟩,⟨(R u113 Z2555 113),Z6848,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4055,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u93 Z1293 93),Z4904,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R u103 Z2024 103) u111 111) u119 119),Z5781,(R (R (R u103 Z2024 103) u111 111) u119 119),(R (R (R u103 Z2024 103) u111 111) u119 119)⟩,⟨(R u120 (R (R Z2890 u88 88) u119 119) 120),(R (R Z7299 u16 16) u80 80),(R u120 (R (R Z2890 u88 88) u119 119) 120),(R u120 (R (R Z2890 u88 88) u119 119) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4248,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1465 u96 96) u124 124),Z5096,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R Z2240 u111 111),(R (R Z6311 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z185,Z3613,(R Z7775 u64 64),Z185⟩,⟨Z969,Z4462,Z969,Z969⟩,⟨(R Z1734 u42 42),Z5275,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2472,Z6630,Z2472,Z2472⟩⟩,⟨⟨(R u103 Z336 103),Z3854,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1114,Z4778,Z1114,Z1114⟩,⟨Z1859,Z5509,Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z513,Z4086,Z513,Z513⟩,⟨Z1342,Z4928,Z1342,Z1342⟩,⟨(R u103 Z2060 103),Z6007,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u106 Z2989 106),(R (R Z7401 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,Z7499,(R u65 Z70 65)⟩,⟨(R Z745 u16 16),Z4314,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1491 93),Z5132,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2277,Z6362,Z2277,Z2277⟩⟩,⟨⟨Z247,Z3649,Z247,Z247⟩,⟨Z993,Z4582,Z993,Z993⟩,⟨(R Z1791 u39 39),Z5330,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2505 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3954,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1151 24),Z4804,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5557,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2714 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z544,Z4132,Z544,Z544⟩,⟨Z1363,Z4960,Z1363,Z1363⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨(R u60 Z3054 60),(R (R Z7418 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,Z7546,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4351,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z5202,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),(R Z6434 u119 119),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z285,Z3733,Z285,Z285⟩,⟨Z1009,Z4702,Z1009,Z1009⟩,⟨Z1825,Z5380,Z1825,Z1825⟩,⟨Z2522,Z6807,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z420 1),Z4003,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u24 Z1204 24),Z4836,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1962,Z5638,Z1962,Z1962⟩,⟨(R u120 Z2776 120),Z7101,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z563,Z4167,Z563,Z563⟩,⟨Z1404,Z4992,Z1404,Z1404⟩,⟨(R u106 Z2177 106),Z6138,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3179 u64 64),(R (R Z7446 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u120 Z3298 120) 127),(R (R Z7466 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z601,Z4214,Z601,Z601⟩,⟨(R u60 Z1429 60),Z5064,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2213,Z6254,Z2213,Z2213⟩⟩,⟨⟨Z173,Z3555,Z7734,Z173⟩,⟨Z932,Z4414,Z932,Z932⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5238,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u45 Z2383 45),Z6578,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3811,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1076 93),Z4758,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z5448,Z1847,Z1847⟩,⟨Z2574,Z6856,Z2574,Z2574⟩⟩,⟨⟨Z496,Z4063,Z496,Z496⟩,⟨Z1310,Z4908,Z1310,Z1310⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),Z5855,(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,⟨(R u49 Z2902 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4262,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),Z5103,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2248 60),(R (R Z6321 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z189,Z3618,Z7798,Z189⟩,⟨Z979,Z4491,Z979,Z979⟩,⟨(R u106 Z1749 106),Z5298,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2482 u111 111),(R Z6658 u119 119),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z343,Z3864,Z343,Z343⟩,⟨Z1131,Z4785,Z1131,Z1131⟩,⟨Z1863,Z5516,Z1863,Z1863⟩,⟨(R Z2626 u119 119),(R (R (R Z6942 u16 16) u80 80) u119 119),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z522,Z4103,Z522,Z522⟩,⟨Z1347,Z4938,Z1347,Z1347⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6019,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R Z2994 u124 124),(R (R Z7405 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3424,Z7516,(R u1 Z89 1)⟩,⟨Z750,Z4318,Z750,Z750⟩,⟨(R (R u93 Z1499 93) u125 125),Z5155,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2293 u124 124),Z6382,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z263,Z3672,Z263,Z263⟩,⟨Z997,Z4602,Z997,Z997⟩,⟨Z1800,Z5338,Z1800,Z1800⟩,⟨(R u113 Z2510 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3979,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u24 Z1158 24),Z4813,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1936,Z5588,Z1936,Z1936⟩,⟨(R Z2756 u56 56),(R (R (R Z7078 u16 16) u80 80) u119 119),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z548,Z4138,Z548,Z548⟩,⟨Z1381,Z4967,Z1381,Z1381⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6086 u119 119),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3061 60),(R (R Z7434 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,Z7580,(R u65 Z127 65)⟩,⟨Z894,Z4364,Z894,Z894⟩,⟨(R u93 Z1535 93),Z5209,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2331 45),Z6502,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z289,Z3756,Z289,Z289⟩,⟨Z1023,Z4734,Z1023,Z1023⟩,⟨Z1829,Z5406,Z1829,Z1829⟩,⟨(R u49 Z2526 49),Z6811,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4015,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 (R u24 Z1212 24) 32),Z4844,(R u32 (R u24 Z1212 24) 32),(R u32 (R u24 Z1212 24) 32)⟩,⟨Z1968,Z5667,Z1968,Z1968⟩,⟨Z2785,(R (R Z7191 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z568,Z4172,Z568,Z568⟩,⟨Z1409,Z5012,Z1409,Z1409⟩,⟨(R u106 Z2181 106),(R Z6154 u119 119),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3183,(R (R Z7450 u16 16) u80 80),Z3183,Z3183⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44202 ok44202)
