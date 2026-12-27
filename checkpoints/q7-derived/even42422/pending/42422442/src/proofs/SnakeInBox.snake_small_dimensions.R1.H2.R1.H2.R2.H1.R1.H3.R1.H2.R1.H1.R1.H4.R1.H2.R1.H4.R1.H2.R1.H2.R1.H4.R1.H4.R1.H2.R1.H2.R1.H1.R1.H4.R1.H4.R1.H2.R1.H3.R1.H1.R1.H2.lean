import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s39041 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522835) (lf 8781388846397831544844) (lf 57349)) (node (lf 10478020865789331144716) (lf 112155286634531) (lf 8707908145663846449220) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 7822230222052832739358) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 11006148635) (lf 15101305037) (lf 15101305037))) (node (node (lf 1677795335) (lf 3359035) (lf 7674521155976508391444) (lf 1677795335)) (node (lf 57728185999399) (lf 117660629778467) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333810761) (lf 1008923970718318632) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 936856480001851419) (lf 15638241445) (lf 15638241445))) (node (node (lf 5435924489) (lf 3195235) (lf 101166076067876) (lf 5435924489)) (node (lf 7717969971) (lf 864785696656031768) (lf 7717969971) (lf 7717969971)) (node (lf 15034097868) (lf 1008911881727639604) (lf 15034097868) (lf 15034097868)) (node (lf 16040960233) (lf 6789041405042750504968) (lf 16040960233) (lf 16040960233))) (node (node (lf 84023517546408279848181766) (lf 954846689523949592) (lf 135256305746036) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 6715398554930970476572) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 1130481581190922252) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577667257) (lf 8781478916191355863048) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1204363) (lf 3490077) (lf 8707800028486463782924) (lf 1204363)) (node (lf 10551816850382935736334) (lf 107213927022636) (lf 9076843028238220197958) (lf 10551816850382935736334)) (node (lf 565315) (lf 7822338308443889827870) (lf 565315) (lf 565315)) (node (lf 123710025179345) (lf 14496235547) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9597722763) (lf 3260743) (lf 9002758786880050085908) (lf 9597722763)) (node (lf 15772016811) (lf 123158389325896) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 7527091331768779194412) (lf 59928820162573) (lf 59928820162573)) (node (lf 6912794663) (lf 1130537660177088582) (lf 6912794663) (lf 6912794663))) (node (node (lf 7748434236364146507923) (lf 3539315) (lf 127554489745446) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 810731500642664472) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 918834384642572342) (lf 48933972254741) (lf 48933972254741)) (node (lf 1908945) (lf 9002677715489687502856) (lf 1908945) (lf 1908945))) (node (node (lf 118209782145159) (lf 105563585536028) (lf 9002893903664964468772) (lf 118209782145159)) (node (lf 101717107974297) (lf 7896026204447548293148) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332377) (lf 1130534357749841932) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153055660596461752) (lf 9445624753240890982408) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 91268994875406) (lf 9463472261)) (node (lf 1351717) (lf 105565197197364) (lf 9445831962804215513176) (lf 1351717)) (node (lf 125908377247941) (lf 105564793585704) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 1130494776941264932) (lf 942187) (lf 942187))) (node (node (lf 112711552835723) (lf 3277139) (lf 8707908119275567382548) (lf 112711552835723)) (node (lf 12684992653) (lf 6420169582758764707864) (lf 12684992653) (lf 12684992653)) (node (lf 130306960629957) (lf 7896161321232462676012) (lf 130306960629957) (lf 130306960629957)) (node (lf 1621353597059530792) (lf 1153059507812696152) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 117108257235091) (lf 3391869) (lf 118760409858116) (lf 117108257235091)) (node (lf 134702859460773) (lf 8265060162915189489688) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307415701) (lf 1008922877649223764) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852564533) (lf 108860778528776) (lf 7852564533) (lf 7852564533))) (node (node (lf 48932092846101) (lf 774708756708950046) (lf 8560181054193896308774) (lf 48932092846101)) (node (lf 11584834534455200006170) (lf 8265105201110486532124) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761939) (lf 1130537656418992142) (lf 761939) (lf 761939)) (node (lf 2105473) (lf 9445795890026731372552) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617368583) (lf 3506479) (lf 8560036925811680657422) (lf 2617368583)) (node (lf 56628003282983) (lf 100060390514742) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453701) (lf 963870381587218472) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 1130533259983028262) (lf 1990851) (lf 1990851))) (node (node (lf 3154370575) (lf 3277145) (lf 7305793441184017317910) (lf 3154370575)) (node (lf 11745452175) (lf 7526983234382605828120) (lf 11745452175) (lf 11745452175)) (node (lf 1504262754050588742) (lf 963875885051199534) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 15906726093) (lf 5460866824533992112136) (lf 15906726093) (lf 15906726093))) (node (node (lf 7822230220957885309074) (lf 774708756306296856) (lf 134154378182736) (lf 7822230220957885309074)) (node (lf 65424633258007) (lf 105563585576988) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 10402988040) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798700558169410289718) (lf 9002749773083725561864) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 119309428007061) (lf 1008893184392585246) (lf 9445669815625443835960) (lf 119309428007061)) (node (lf 9224227824150015983770) (lf 7527046288075924013086) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 1130537656821645332) (lf 1728667) (lf 1728667)) (node (lf 3416479) (lf 7969660049559096819724) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548871) (lf 3162391) (lf 9076545758776975998988) (lf 548871)) (node (lf 85837127663780156267462668) (lf 117660831105064) (lf 8560226107782356140102) (lf 85837127663780156267462668)) (node (lf 516127) (lf 7527091324072197799966) (lf 516127) (lf 516127)) (node (lf 14832738461) (lf 16845684774) (lf 14832738461) (lf 14832738461))) (node (node (lf 4899151881) (lf 3506491) (lf 108861583835156) (lf 4899151881)) (node (lf 57727112224777) (lf 123158187999267) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 7527055302971760164908) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 1130531062973005892) (lf 16443547845) (lf 16443547845))) (node (node (lf 149538950201356) (lf 3342691) (lf 118758262374436) (lf 149538950201356)) (node (lf 16308936883) (lf 7895981166252251250712) (lf 16308936883) (lf 16308936883)) (node (lf 102158438002440724053245970) (lf 1008905279020531764) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1958121) (lf 8781289765007005958152) (lf 1958121) (lf 1958121))) (node (node (lf 87421443301511) (lf 734173611149213724) (lf 7231871364596804927524) (lf 87421443301511)) (node (lf 9076653869361651925142) (lf 7822203199355556839452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 16845471756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443580633) (lf 7969876220142187741192) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1597587) (lf 3440927) (lf 8707908114877520871436) (lf 1597587)) (node (lf 999886538786652302) (lf 1008900880973979692) (lf 8707836094666878156880) (lf 999886538786652302)) (node (lf 1614019) (lf 8265096195010743402526) (lf 1614019) (lf 1614019)) (node (lf 141302345474265) (lf 15838961772) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 13624270987) (lf 3457353) (lf 7969822183543728963604) (lf 13624270987)) (node (lf 59926403964941) (lf 963882483530252364) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344237589254090412032012) (lf 105564659580972) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577847527) (lf 1130522267685158992) (lf 16577847527) (lf 16577847527))) (node (node (lf 46730922074131) (lf 3277173) (lf 135251071254566) (lf 46730922074131)) (node (lf 93091568025198314593337364) (lf 819738699897421848) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 7896125297933001785398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679251) (lf 7231799291609604079624) (lf 7852679251) (lf 7852679251))) (node (node (lf 7896026202252887867526) (lf 85766739353628) (lf 9445624768634053771300) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 954868684588482588) (lf 12416639129) (lf 12416639129)) (node (lf 12691760790363645214744) (lf 1130485979371716622) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7852630109) (lf 9002947931467330224136) (lf 7852630109) (lf 7852630109)))) (node (node (node (lf 10000375941) (lf 3408169) (lf 118756785979406) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 98960878886964) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026932878448541828) (lf 1008901980485435432) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892581) (lf 1130512369127571492) (lf 1892581) (lf 1892581))) (node (node (lf 112711552966797) (lf 3424597) (lf 108861718052886) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 702645109585575960) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 864790096179003438) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 1130538761970434152) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657349) (lf 3506557) (lf 140750642741316) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 6346391615862070296604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 963886874261880904) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662517) (lf 129751499767816) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330573028832560988180) (lf 819744752982736926) (lf 9445669805729839185958) (lf 10330573028832560988180)) (node (lf 1548443) (lf 819741997224230942) (lf 1548443) (lf 1548443)) (node (lf 1558296054108602394) (lf 10403086356) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 17248821441) (lf 5534662810227242549260) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 9076626824669780443150) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 1008906378532118582) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 116561118134312) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726437) (lf 1153059504457252902) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154370575) (lf 3473755) (lf 8560181045397803286550) (lf 3154370575)) (node (lf 16040452239) (lf 783709901133512728) (lf 16040452239) (lf 16040452239)) (node (lf 1504262753647902734) (lf 1008901980485648430) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 15906676909) (lf 7231754255613330292744) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 810731500307120152) (lf 129756868477016) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 963856087935942684) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713788950) (lf 1130494775062216712) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781943) (lf 7231871349203642138632) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878684850667668) (lf 95668450738216) (lf 7969885260326791331908) (lf 972878684850667668)) (node (lf 499765) (lf 6641611579735509680158) (lf 499765) (lf 499765)) (node (lf 1810525) (lf 1130493676490096662) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 101164465455116) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 9076680866765797359628) (lf 1138821)) (node (lf 990878240020267148) (lf 123158389325864) (lf 9076734941847163109446) (lf 990878240020267148)) (node (lf 12819292335) (lf 105563720056862) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 13154607172) (lf 14967038111) (lf 14967038111))) (node (node (lf 83572078723204) (lf 3178821) (lf 129752305074196) (lf 83572078723204)) (node (lf 10920940896786378424328) (lf 112155286896707) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 630859) (lf 864790096044785708) (lf 630859) (lf 630859)) (node (lf 7449944167) (lf 1130538759554515012) (lf 7449944167) (lf 7449944167))) (node (node (lf 1543675923) (lf 3260777) (lf 134151425392676) (lf 1543675923)) (node (lf 1482805) (lf 864786796167675928) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 7896161325630509187124) (lf 16309215443) (lf 16309215443)) (node (lf 17248919785) (lf 6051198663690790535176) (lf 17248919785) (lf 17248919785))) (node (node (lf 118207768879239) (lf 878296495806578716) (lf 8707610890496253411364) (lf 118207768879239)) (node (lf 1515577) (lf 864790094971043868) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1130511268005314572) (lf 1777753) (lf 1777753)) (node (lf 17248886969) (lf 9076680864566774104072) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 6789077437138304417806) (lf 2483101701)) (node (lf 303139) (lf 105564793757742) (lf 9076843033735778336848) (lf 303139)) (node (lf 1613893) (lf 105564659351592) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 16846323828) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5167489035) (lf 3457357) (lf 7674737328758622568468) (lf 5167489035)) (node (lf 11068532865973856059428) (lf 963886874261880899) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827939109294114897932) (lf 1008911881190768684) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781927) (lf 1130537660848177232) (lf 16577781927) (lf 16577781927))) (node (node (lf 29138736029701) (lf 3211639) (lf 114361557975096) (lf 29138736029701)) (node (lf 99517816152213) (lf 918839887301017624) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400518164) (lf 112163071557704) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896691) (lf 8559964864919107715080) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 954852741669879836) (lf 9445705833427346587684) (lf 13745439023113)) (node (lf 12953526425) (lf 954848888547246108) (lf 12953526425) (lf 12953526425)) (node (lf 15101272279) (lf 1130494775464869902) (lf 15101272279) (lf 15101272279)) (node (lf 1711438234393477180) (lf 8707836055084459556872) (lf 1711438234393477180) (lf 1711438234393477180)))) (node (node (node (lf 13221666949) (lf 3391789) (lf 140747018862606) (lf 13221666949)) (node (lf 810742502000967812) (lf 954862082686738484) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5839069255) (lf 918833285130780712) (lf 5839069255) (lf 5839069255)) (node (lf 1876131) (lf 1130538757407031332) (lf 1876131) (lf 1876131))) (node (node (lf 918828892453707914) (lf 3359063) (lf 140747555733526) (lf 918828892453707914)) (node (lf 61027123585063) (lf 8264843990133075312664) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854109071898083468) (lf 8264952088618760306734) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 1153059509154873452) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 3408255) (lf 129755660517446) (lf 117108257235077)) (node (lf 9002857885867424645268) (lf 864778000342958108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 137997836312584) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443416757) (lf 140746616209416) (lf 16443416757) (lf 16443416757))) (node (node (lf 84122774184073) (lf 105563720015902) (lf 8707908129171172032550) (lf 84122774184073)) (node (lf 1564827) (lf 954849988058611742) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 1130504671472320532) (lf 2056413) (lf 2056413)) (node (lf 3195139) (lf 7231763265011608305676) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3408183) (lf 9445624756539425865742) (lf 13355786375)) (node (lf 1035927981531652258) (lf 112163071557667) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166964745) (lf 116553870278696) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 1130522266074546232) (lf 7852630117) (lf 7852630117))) (node (node (lf 86871016292486) (lf 3375457) (lf 8707800033984021921814) (lf 86871016292486)) (node (lf 12953444525) (lf 83567715876888) (lf 12953444525) (lf 12953444525)) (node (lf 663629) (lf 8265105211006091182126) (lf 663629) (lf 663629)) (node (lf 909419) (lf 8559919828922833928200) (lf 909419) (lf 909419))) (node (node (lf 30238650343447) (lf 107215269855256) (lf 140751984918616) (lf 30238650343447)) (node (lf 93696104730988573316399126) (lf 6715389547731715719196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881991) (lf 1130517864806744072) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896681) (lf 8707610875103090622472) (lf 16577896681) (lf 16577896681))) (node (node (lf 237595) (lf 107214597963816) (lf 7969930296323065118788) (lf 237595)) (node (lf 12953559221) (lf 7527055295275178770462) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 1130512368188047382) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 127552744914956) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 8560181039900245147660) (lf 1138823)) (node (lf 1302559) (lf 105564660326444) (lf 9002983994349209714758) (lf 1302559)) (node (lf 12953575609) (lf 1008911880251244574) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401323098192) (lf 16845946950) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 10201669766) (lf 3293509) (lf 7231862348601457147924) (lf 10201669766)) (node (lf 11745468587) (lf 116561319460936) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 7896017206044386557996) (lf 1679437) (lf 1679437)) (node (lf 7986864231) (lf 1130522267014070342) (lf 7986864231) (lf 7986864231))) (node (node (lf 10134659219) (lf 3244397) (lf 107763280150566) (lf 10134659219)) (node (lf 64324987412501) (lf 7895990173451506008088) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972369429) (lf 918839889314283574) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105581) (lf 7674512142180183867400) (lf 2105581) (lf 2105581))) (node (node (lf 118209782145171) (lf 810737553593761820) (lf 8707691955289546227748) (lf 118209782145171)) (node (lf 31339638497305) (lf 8264952078723155656732) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287348809) (lf 972862741059141644) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153056760913526968) (lf 8560181037701221892104) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 8559964868217642598414) (lf 4630618117)) (node (lf 1351843) (lf 963865983540813870) (lf 8707908156658962727000) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 963864884028997672) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214430691536) (lf 17180917787) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 5167751181) (lf 3408207) (lf 8707800032884510294036) (lf 5167751181)) (node (lf 11611234469) (lf 1008923970718318659) (lf 11611234469) (lf 11611234469)) (node (lf 112713566560397) (lf 1008900880974020652) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621353597059760200) (lf 1130533263338471512) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 46732801187861) (lf 3449251) (lf 135252279214136) (lf 46732801187861)) (node (lf 103916265447573) (lf 954846689523990552) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 954875284074168396) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 90169080578056) (lf 2007157) (lf 2007157))) (node (node (lf 48929945346057) (lf 1008892084880957468) (lf 8707691956389057855526) (lf 48929945346057)) (node (lf 516147) (lf 7896125283639350624284) (lf 516147) (lf 516147)) (node (lf 123709622493337) (lf 1130517865209397262) (lf 123709622493337) (lf 123709622493337)) (node (lf 210015311806574) (lf 9076842994153359736840) (lf 210015311806574) (lf 210015311806574)))) (node (node (node (lf 1543577607) (lf 3522861) (lf 7969732108252646506510) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 1008913530995081268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117661100425350) (lf 105565330522152) (lf 117661100425350) (lf 117661100425350)) (node (lf 1892515) (lf 1130512369261789222) (lf 1892515) (lf 1892515))) (node (node (lf 2080497675) (lf 3490135) (lf 8560027923010472411158) (lf 2080497675)) (node (lf 11142328842320922066958) (lf 6641539518842936737816) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7449747471) (lf 8264961095818015064110) (lf 7449747471) (lf 7449747471)) (node (lf 7315693645) (lf 1130538762775740532) (lf 7315693645) (lf 7315693645))) (node (node (lf 117110136348821) (lf 734172511369134104) (lf 118761215164496) (lf 117110136348821)) (node (lf 31339772698647) (lf 7895918118056491204636) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 1130480481410842632) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896951) (lf 7305649318299359805448) (lf 7986896951) (lf 7986896951))) (node (node (lf 119307280507017) (lf 918821190502998046) (lf 8707746009480191049784) (lf 119307280507017)) (node (lf 2056371) (lf 6641602572536254922782) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 1130522263658627092) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 8559928838321111941132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3522871) (lf 8781623034677966864398) (lf 11208417415)) (node (lf 31338833174565) (lf 116561118134307) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 963882476215304232) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 1130537659237564472) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206178758790) (lf 3490145) (lf 9445705825730765193238) (lf 783713206178758790)) (node (lf 12886327468) (lf 1008889885857480728) (lf 12886327468) (lf 12886327468)) (node (lf 5436448841) (lf 105565196451892) (lf 5436448841) (lf 5436448841)) (node (lf 909359) (lf 5534662808028219293704) (lf 909359) (lf 909359))) (node (node (lf 47832447000599) (lf 918823944382414872) (lf 135255768875116) (lf 47832447000599)) (node (lf 101717107859607) (lf 7822194192156302082076) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 1130534357481406472) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249001689) (lf 7231952413996934955016) (lf 17249001689) (lf 17249001689))) (node (node (lf 1302683) (lf 4832165923) (lf 9445669822222513602628) (lf 1302683)) (node (lf 12685058205) (lf 6715425577628246376478) (lf 12685058205) (lf 12685058205)) (node (lf 761933) (lf 1130533258909286422) (lf 761933) (lf 761933)) (node (lf 3457297) (lf 140746884644876) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 9076536751577721241612) (lf 155653)) (node (lf 10478164980977407000588) (lf 112161125400616) (lf 9076843027138708570180) (lf 10478164980977407000588)) (node (lf 516151) (lf 8264952079822667284510) (lf 516151) (lf 516151)) (node (lf 15101304989) (lf 11007123492) (lf 15101304989) (lf 15101304989))) (node (node (lf 2751537159) (lf 3391803) (lf 90169885884436) (lf 2751537159)) (node (lf 57727112241161) (lf 117660630409302) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852041) (lf 6641611587432091074604) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443613413) (lf 936856485035114564) (lf 16443613413) (lf 16443613413))) (node (node (lf 149534520999944) (lf 3228003) (lf 107763145932836) (lf 149534520999944)) (node (lf 92487031301390908245950482) (lf 774702703623634968) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 918833285130944564) (lf 1728595) (lf 1728595)) (node (lf 16040960209) (lf 7305550239107557474312) (lf 16040960209) (lf 16040960209))) (node (node (lf 87421443301523) (lf 963853888912908312) (lf 140753863966836) (lf 87421443301523)) (node (lf 135801968320663) (lf 864786796436111388) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1130484879725854732) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985321) (lf 9445561702846107680776) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1335435) (lf 3522845) (lf 9445669791436188024844) (lf 1335435)) (node (lf 105014031999119) (lf 954857684640227372) (lf 9445777909713082318918) (lf 105014031999119)) (node (lf 581699) (lf 7896125284738862252062) (lf 581699) (lf 581699)) (node (lf 141302345490649) (lf 14496784472) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 11476770955) (lf 3293511) (lf 7231952420594004721684) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 954875276826345539) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59929625468997) (lf 7822239236948668891180) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577798375) (lf 1130538759688732742) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 3178869) (lf 129753513033766) (lf 1220629)) (node (lf 64324987297813) (lf 7896017195049270280216) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 963870381587365942) (lf 64327403610133) (lf 64327403610133)) (node (lf 2105553) (lf 9445399573259522048008) (lf 2105553) (lf 2105553))) (node (node (lf 6715326495144419672198) (lf 105564056289308) (lf 7969885242734605287460) (lf 6715326495144419672198)) (node (lf 12416639157) (lf 8264961085922410414108) (lf 12416639157) (lf 12416639157)) (node (lf 48933972287513) (lf 1130537656284774412) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056435) (lf 7969930263337716285448) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 101164599672846) (lf 10000343173)) (node (lf 29140078370853) (lf 105565196410932) (lf 8781713156148537688168) (lf 29140078370853)) (node (lf 117111747289221) (lf 95662343831592) (lf 117111747289221) (lf 117111747289221)) (node (lf 876611) (lf 828752495148040219) (lf 876611) (lf 876611))) (node (node (lf 95118293049477) (lf 3293523) (lf 90170020102166) (lf 95118293049477)) (node (lf 15906218125) (lf 6641530511643681980440) (lf 15906218125) (lf 15906218125)) (node (lf 121509793800333) (lf 8265096202707324796972) (lf 121509793800333) (lf 121509793800333)) (node (lf 1621353596925313064) (lf 1130533264412213352) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 99516339626131) (lf 3416479) (lf 127556503011396) (lf 99516339626131)) (node (lf 134702859460757) (lf 8265096191712208519192) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771093) (lf 1008923977160851542) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852433461) (lf 114358336749576) (lf 7852433461) (lf 7852433461))) (node (node (lf 48932092846089) (lf 878296495940796446) (lf 9445624769733565399078) (lf 48932092846089)) (node (lf 1564861) (lf 774706000279437342) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 1130538755930636302) (lf 761931) (lf 761931)) (node (lf 1056865) (lf 9445804897225986129928) (lf 1056865) (lf 1056865)))) (node (node (node (lf 4764852231) (lf 3277107) (lf 9002758783581515202574) (lf 4764852231)) (node (lf 88859811120685952419553314) (lf 107214598111286) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933166964805) (lf 1008906378532012072) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 1130534359494672422) (lf 1990819) (lf 1990819))) (node (node (lf 253967) (lf 3359067) (lf 7674728322658879438870) (lf 253967)) (node (lf 12819226791) (lf 7822131139562495524888) (lf 12819226791) (lf 12819226791)) (node (lf 1504246260973486094) (lf 1008911881324986414) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 15906726061) (lf 76974940848136) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230218758660702340) (lf 878296495538143256) (lf 135253889826896) (lf 7822230218758660702340)) (node (lf 65425170161703) (lf 85766739132444) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426780905495) (lf 16845438984) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 9076536749378697986056) (lf 16577880279) (lf 16577880279))) (node (node (lf 119309428007049) (lf 94560953106467) (lf 8707908139066776682552) (lf 119309428007049)) (node (lf 1548349) (lf 7822194193255813709854) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 1130538756333289492) (lf 2056395) (lf 2056395)) (node (lf 3449251) (lf 82472767504396) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 3277079) (lf 7305793435686459179020) (lf 548883)) (node (lf 103914386137229) (lf 123151745089571) (lf 8707800060372300988486) (lf 103914386137229)) (node (lf 12953575607) (lf 7822239229252087496734) (lf 12953575607) (lf 12953575607)) (node (lf 1008927826794610844) (lf 12349300792) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 4899282953) (lf 3522875) (lf 114359142055956) (lf 4899282953)) (node (lf 57728185999369) (lf 123158188548192) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135164195684672269221896) (lf 7895990184446622285868) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 1130533261996294212) (lf 16443547813) (lf 16443547813))) (node (node (lf 149538950201352) (lf 3178857) (lf 127554355527716) (lf 149538950201352)) (node (lf 12282388627) (lf 8264916047727113371672) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 7822338320538517733428) (lf 14430150867) (lf 14430150867)) (node (lf 17248936145) (lf 9002650693891923230728) (lf 17248936145) (lf 17248936145))) (node (node (lf 100615985504407) (lf 711654507528044572) (lf 7305658340891777351716) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 7895990175650529263644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 1130494775330652172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443580601) (lf 8560172030501967134728) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 9076842996352382992396) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 1008913530458210348) (lf 9076770976141740277840) (lf 999903581552459926)) (node (lf 1630403) (lf 8265105202209998159902) (lf 1630403) (lf 1630403)) (node (lf 141302345474257) (lf 16846258284) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 8560117993903508357140) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 1008918477656555596) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827885064449117683724) (lf 918839888643194924) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911047) (lf 1130531063778312272) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004465171) (lf 3309941) (lf 140748629475366) (lf 29139004465171)) (node (lf 93091568025196665124454420) (lf 7896026202248525037592) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400632852) (lf 8265060179407863906358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 7305586267904576503816) (lf 7852679219) (lf 7852679219))) (node (node (lf 7896026205551489900678) (lf 107212853280796) (lf 8560262117887677497380) (lf 7896026205551489900678)) (node (lf 106115288703129) (lf 963875883843239964) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622509781) (lf 10403037198) (lf 123709622509781) (lf 123709622509781)) (node (lf 7852630077) (lf 9076734907762302648328) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 11074117765) (lf 3424553) (lf 127552879132686) (lf 11074117765)) (node (lf 99517413499013) (lf 107214463893556) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276495052932) (lf 819754091852234792) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925349) (lf 1130522264732368932) (lf 1925349) (lf 1925349))) (node (node (lf 774704907278172292) (lf 3473749) (lf 118757322850326) (lf 774704907278172292)) (node (lf 1433647) (lf 7526974227183351070744) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 810743595270570030) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960491) (lf 1153059508886437992) (lf 7449960491) (lf 7449960491))) (node (node (lf 99516339658901) (lf 3539325) (lf 114362497499206) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 6420178592157042720796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 8265096220299510841420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706483601589) (lf 130851011411976) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 84628054252196339615170568) (lf 819741998096760862) (lf 8560262118987189125158) (lf 84628054252196339615170568)) (node (lf 2056381) (lf 105563719794718) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 16845537300) (lf 1827037) (lf 1827037)) (node (lf 17248821441) (lf 78074720927756) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9597689991) (lf 3506485) (lf 7969876223440722624526) (lf 9597689991)) (node (lf 100617059360903) (lf 12886237256) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 117660629778472) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 1130511270958104632) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911371) (lf 3490139) (lf 9445624760937472376854) (lf 96217938911371)) (node (lf 96218744414351) (lf 810731499300388888) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 7896125293534955274286) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 7305541231908302716936) (lf 15906480301) (lf 15906480301))) (node (node (lf 17044108140563) (lf 819738699561877528) (lf 130856380121176) (lf 17044108140563)) (node (lf 93696104730989123407855638) (lf 1008892084880736284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419007622332438) (lf 1130504670667014152) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577650871) (lf 7305658325498614562824) (lf 16577650871) (lf 16577650871))) (node (node (lf 7969822186296669536392) (lf 98966985670696) (lf 8560181070686570725444) (lf 7969822186296669536392)) (node (lf 4094009373) (lf 6715398556030482104350) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 1130504671606538262) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 108861046964236) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 9445615748240659480588) (lf 1204357)) (node (lf 990895282651873428) (lf 783720904101576748) (lf 9445669823322025230406) (lf 990895282651873428)) (node (lf 12819292319) (lf 918839887703670814) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 16845930564) (lf 1843297) (lf 1843297))) (node (node (lf 83572078723204) (lf 3195205) (lf 134150351650836) (lf 83572078723204)) (node (lf 1400875) (lf 112163272884296) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 810742495758942252) (lf 15772262603) (lf 15772262603)) (node (lf 7986815079) (lf 1153059506470518852) (lf 7986815079) (lf 7986815079))) (node (node (lf 5570207763) (lf 3309929) (lf 135250937036836) (lf 5570207763)) (node (lf 31339638579237) (lf 783709902878392344) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 8265096207105371308084) (lf 14430134419) (lf 14430134419)) (node (lf 15906709713) (lf 6789068426640514777096) (lf 15906709713) (lf 15906709713))) (node (node (lf 118209782161559) (lf 783712100156727324) (lf 9445480653445977653284) (lf 118209782161559)) (node (lf 31339772813353) (lf 810733699665920028) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 1130512367516958732) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248755897) (lf 9445615746041636225032) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 7305586271203111387150) (lf 4630585349)) (node (lf 319523) (lf 107215270035502) (lf 9445777915210640457808) (lf 319523)) (node (lf 46734412161093) (lf 94562832187432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942040) (lf 16509747227) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 3020005381) (lf 3490125) (lf 7969885233938512265236) (lf 3020005381)) (node (lf 11068532857727317475340) (lf 963886881576763476) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724082885) (lf 918828887084433452) (lf 114912724082885) (lf 114912724082885)) (node (lf 15503777959) (lf 1130538760359821392) (lf 15503777959) (lf 15503777959))) (node (node (lf 46730922074117) (lf 3252619) (lf 118759604551736) (lf 46730922074117)) (node (lf 134702322573477) (lf 954868684320047128) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530437) (lf 116561118134344) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 8707538817509052563464) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301653) (lf 954848888547205148) (lf 8707908128071660404772) (lf 31337759301653)) (node (lf 864792845495992472) (lf 963856087936204828) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509721) (lf 1130504671069667342) (lf 123709622509721) (lf 123709622509721)) (node (lf 1711431637323710524) (lf 9076770936559321677832) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13221798021) (lf 3440941) (lf 6125057700878335901710) (lf 13221798021)) (node (lf 1026919682631049378) (lf 963869282075697204) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821732469624815622) (lf 954862082686615592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 1153011673150554139) (lf 1925351) (lf 1925351))) (node (node (lf 7527046286980775231620) (lf 3408215) (lf 6789140491931134230550) (lf 7527046286980775231620)) (node (lf 61026049777679) (lf 711652306692849688) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436432455) (lf 864791195690647598) (lf 5436432455) (lf 5436432455)) (node (lf 7315742797) (lf 1130537662861443182) (lf 7315742797) (lf 7315742797))) (node (node (lf 117110136316053) (lf 3441023) (lf 130855172161606) (lf 117110136316053)) (node (lf 1499191) (lf 711654507863588892) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 138002668584987) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 6125057697579801018376) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101715094462613) (lf 107215269904414) (lf 9445777892120896274470) (lf 101715094462613)) (node (lf 2056383) (lf 963857187447570462) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 1130511268542185492) (lf 1810587) (lf 1810587)) (node (lf 3219847) (lf 7305550241306580729868) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 7969930266636251168782) (lf 10134610055)) (node (lf 1035923583015338118) (lf 112163072270412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 117653516124200) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 1130531062167699512) (lf 7315693637) (lf 7315693637))) (node (node (lf 95667109314694) (lf 3408225) (lf 9445669796933746163734) (lf 95667109314694)) (node (lf 1433773) (lf 918817891967893528) (lf 1433773) (lf 1433773)) (node (lf 6510223433) (lf 864791196093300788) (lf 6510223433) (lf 6510223433)) (node (lf 7449960495) (lf 8781280757807751200776) (lf 7449960495) (lf 7449960495))) (node (node (lf 47830836387863) (lf 89620398800920) (lf 129757942218856) (lf 47830836387863)) (node (lf 101717107957927) (lf 864785696924467228) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 1130522262853320712) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577896665) (lf 8781397851398063046664) (lf 16577896665) (lf 16577896665))) (node (node (lf 253979) (lf 12885229603) (lf 8560226106682844512324) (lf 253979)) (node (lf 12953559213) (lf 7822203200455068467230) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 1130517865746268182) (lf 6241820749) (lf 6241820749)) (node (lf 3375377) (lf 130851279847436) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 9445624755439914237964) (lf 1204359)) (node (lf 1288046537603203086) (lf 105564659540012) (lf 9445705852119044259910) (lf 1288046537603203086)) (node (lf 12953559225) (lf 918821190503039006) (lf 12953559225) (lf 12953559225)) (node (lf 1585337444088905816) (lf 13959299099) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 10201669764) (lf 3342661) (lf 7969732111551181389844) (lf 10201669764)) (node (lf 11611234443) (lf 117653516124227) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710789) (lf 8264952087519248678956) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927719) (lf 1130531063107223622) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161191059) (lf 3260781) (lf 108862791794726) (lf 14161191059)) (node (lf 33538930286629) (lf 8264925054926368129048) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135158341) (lf 954868686333313078) (lf 64327135158341) (lf 64327135158341)) (node (lf 1941713) (lf 7969660047360073564168) (lf 1941713) (lf 1941713))) (node (node (lf 100615985488007) (lf 810733699330375708) (lf 9002839860469435924516) (lf 100615985488007)) (node (lf 11511025036863824265240) (lf 864791194482688028) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287348761) (lf 1130522263121756172) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153056760913395896) (lf 8707754990291166740488) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 8781325797102559870990) (lf 2483200005)) (node (lf 1368227) (lf 1008901980485607470) (lf 9076843038133824847960) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 1008900880973791272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 17181139072) (lf 843877) (lf 843877))) (node (node (lf 42334217805837) (lf 3457359) (lf 9445669795834234535956) (lf 42334217805837)) (node (lf 12684992677) (lf 5829873772398985314328) (lf 12684992677) (lf 12684992677)) (node (lf 121510062301381) (lf 7822338316140471222316) (lf 121510062301381) (lf 121510062301381)) (node (lf 1621353597059760168) (lf 1130534362850115672) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 83418980840614172431630340) (lf 3187075) (lf 140749837434936) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 963853888912949272) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237829) (lf 963882483328925772) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852679253) (lf 91268592222216) (lf 7852679253) (lf 7852679253))) (node (node (lf 48932092846103) (lf 1008913529384468508) (lf 9445561719338782097446) (lf 48932092846103)) (node (lf 516139) (lf 8265060165114212745244) (lf 516139) (lf 516139)) (node (lf 14564368537) (lf 1130531059349127182) (lf 14564368537) (lf 14564368537)) (node (lf 210015311806526) (lf 9445777875628221857800) (lf 210015311806526) (lf 210015311806526)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 8560027918612425900046) (lf 2617319431)) (node (lf 1368103) (lf 105565330522147) (lf 1368103) (lf 1368103)) (node (lf 126457193447558) (lf 100060390408232) (lf 126457193447558) (lf 126457193447558)) (node (lf 1990891) (lf 1130517866820010022) (lf 1990891) (lf 1990891))) (node (node (lf 3154239499) (lf 3539287) (lf 9076536757075279380502) (lf 3154239499)) (node (lf 11142328850567594852366) (lf 6715326495137909162008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7449698375) (lf 105564793798702) (lf 7449698375) (lf 7449698375)) (node (lf 7315693613) (lf 1153055653616320539) (lf 7315693613) (lf 7315693613))) (node (node (lf 117110136283269) (lf 702645109250031640) (lf 127557308317776) (lf 117110136283269)) (node (lf 65424767508519) (lf 8264852999531353325596) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 1130481580922486792) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 7969732104954111623176) (lf 7986798679) (lf 7986798679))) (node (node (lf 119309428007063) (lf 918841536971112478) (lf 7969885253729721565240) (lf 119309428007063)) (node (lf 1400987) (lf 6715389548831227346974) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 1130531059751780372) (lf 1826971) (lf 1826971)) (node (lf 3318163) (lf 81373255860236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3178809) (lf 9076770939857856561166) (lf 13355901063)) (node (lf 22542605918217) (lf 116561118781524) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 1008918473160097832) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 1130538758749208632) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739465) (lf 3514795) (lf 8707908120375079010326) (lf 1006739465)) (node (lf 1466419) (lf 6420241640352802766872) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 918839889180065844) (lf 6510223437) (lf 6510223437)) (node (lf 16040943791) (lf 78074452492296) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832447049751) (lf 918817891968114712) (lf 140753327095916) (lf 47832447049751)) (node (lf 135802102669479) (lf 7895981168451274506268) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1130537656016338952) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001657) (lf 7674674271766769500168) (lf 17249001657) (lf 17249001657))) (node (node (lf 1269907) (lf 10939334696) (lf 8560262135479863541828) (lf 1269907)) (node (lf 12684992669) (lf 864790095105261598) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 1130534358420930582) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 6125057699778824273932) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 9445471633052583362572) (lf 286725)) (node (lf 10478164998020038606868) (lf 112163272884264) (lf 9445777908613570691140) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 864791194616905758) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 16845668388) (lf 14832804045) (lf 14832804045))) (node (node (lf 40134925950981) (lf 3440955) (lf 101165002326036) (lf 40134925950981)) (node (lf 31338833158153) (lf 117660629778499) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 6715398563727063498796) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 1130517868833275972) (lf 15906676933) (lf 15906676933))) (node (node (lf 1225023080049508360) (lf 3260771) (lf 108862657576996) (lf 1225023080049508360)) (node (lf 12282405043) (lf 7527046284777389129752) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 954862082686779444) (lf 5839167571) (lf 5839167571)) (node (lf 1958125) (lf 8559928836122088685576) (lf 1958125) (lf 1958125))) (node (node (lf 100615582834835) (lf 1008889885857701912) (lf 140753998184566) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 783712101901647900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 1130485979237498892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248985305) (lf 7305793433487435923464) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1597579) (lf 3359007) (lf 8707836057283482812428) (lf 1597579)) (node (lf 122606218043535) (lf 963864884029186092) (lf 9445831952908610863174) (lf 122606218043535)) (node (lf 614467) (lf 8265060166213724373022) (lf 614467) (lf 614467)) (node (lf 141302345490641) (lf 16846094424) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13624254603) (lf 3342663) (lf 7305739396888977145876) (lf 13624254603)) (node (lf 1417261) (lf 954875284275494988) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 7896026213243641315372) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 1153059506604736582) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944596496403) (lf 3195253) (lf 130853024677926) (lf 15944596496403)) (node (lf 93089501971846011145191444) (lf 8264952076524132401176) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 1008906378532159542) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153052362330144976) (lf 82472499068936) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7895918115861830975622) (lf 105563585798172) (lf 8560181053094384680996) (lf 7895918115861830975622)) (node (lf 106115288719513) (lf 105563585839132) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287234073) (lf 1130538755796418572) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056427) (lf 8560226073697495678984) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 108861181181966) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 107215270084660) (lf 9003074085033454960744) (lf 88255274378863047984037892)) (node (lf 1026937276964839618) (lf 918829986595848232) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 942147) (lf 1130504672546062372) (lf 942147) (lf 942147))) (node (node (lf 112710479093893) (lf 3375445) (lf 91269531746326) (lf 112710479093893)) (node (lf 103915460010125) (lf 6715317487938654404632) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 8265105209906579554348) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908967) (lf 1130534363923857512) (lf 1908967) (lf 1908967))) (node (node (lf 117108525670547) (lf 3441021) (lf 129755526299716) (lf 117108525670547)) (node (lf 134702322458773) (lf 8265105198911463276568) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 954875276826345544) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724904574675183108148) (lf 118756383326216) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10330428896601853558792) (lf 783715955963707422) (lf 7969930279830390702118) (lf 10330428896601853558792)) (node (lf 1548467) (lf 783713199668396062) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 1153059502846640142) (lf 680011) (lf 680011)) (node (lf 2105569) (lf 9445831918823750402056) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2617434119) (lf 3375413) (lf 9076545759876487626766) (lf 2617434119)) (node (lf 88859811084653856798556166) (lf 954863182198366262) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 12885491752) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 1130537658029604902) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 385039) (lf 3391835) (lf 8560172038198548529174) (lf 385039)) (node (lf 11745419407) (lf 7895918115857467949080) (lf 11745419407) (lf 11745419407)) (node (lf 1504262754050588686) (lf 918829986596061230) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 130307900154029) (lf 6051162634893771505672) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230220957683957892) (lf 878297595049787416) (lf 140751448047696) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 918820090991149084) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419557713788998) (lf 1130493675550572552) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577880247) (lf 9445471630853560107016) (lf 16577880247) (lf 16577880247))) (node (node (lf 828746454143238280) (lf 94568939094056) (lf 9445777902016500924472) (lf 828746454143238280)) (node (lf 4094074925) (lf 7895981169550786134046) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 10403102742) (lf 1663131) (lf 1663131)) (node (lf 3482023) (lf 90169349013516) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293463) (lf 7969876222341210996748) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 123156241842216) (lf 8781587036667273412678) (lf 121506572181645)) (node (lf 12953575599) (lf 7896026205547059920926) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 16845832248) (lf 15101321431) (lf 15101321431))) (node (node (lf 40134926082057) (lf 3350935) (lf 118757188632596) (lf 40134926082057)) (node (lf 10920724715757726105608) (lf 123158187999299) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 99135754527527676485877768) (lf 8264925065921484406828) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 1130534361507938372) (lf 15369543845) (lf 15369543845))) (node (node (lf 149538950184968) (lf 3211625) (lf 129753378816036) (lf 149538950184968)) (node (lf 16308953267) (lf 6641611576436974796824) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 7896125296833490157620) (lf 16309199059) (lf 16309199059)) (node (lf 2105583) (lf 9445372551661757775880) (lf 2105583) (lf 2105583))) (node (node (lf 118208171548823) (lf 89620666974236) (lf 7969741127546529169444) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 8264925057125391384604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 1130504670935449612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443449529) (lf 8707745983091911983112) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 872488965) (lf 3490079) (lf 82472901722126) (lf 872488965)) (node (lf 999903581552459918) (lf 810743601377476654) (lf 9445705857616602398800) (lf 999903581552459918)) (node (lf 1663171) (lf 810742494416699432) (lf 1663171) (lf 1663171)) (node (lf 141302345441489) (lf 16846274670) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1155085) (lf 3391821) (lf 7305793440084505690132) (lf 1155085)) (node (lf 59926403915789) (lf 1008918473160097859) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 954868685662224428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 1130533262801600592) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004497941) (lf 3342709) (lf 107764488110136) (lf 29139004497941)) (node (lf 101716973740197) (lf 8264961083723387158552) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974708232082422267924) (lf 8265096208204882935862) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986896979) (lf 7674521149379438624776) (lf 7986896979) (lf 7986896979))) (node (node (lf 7896026205551422750854) (lf 918820090991370268) (lf 8707836070477622345764) (lf 7896026205551422750854)) (node (lf 12953526453) (lf 1008911880117026844) (lf 12953526453) (lf 12953526453)) (node (lf 14564384981) (lf 16845488142) (lf 14564384981) (lf 14564384981)) (node (lf 1711438234930479196) (lf 9445669789237164769288) (lf 1711438234930479196) (lf 1711438234930479196)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 130851414065166) (lf 13221601413)) (node (lf 125906229502117) (lf 918833285130903604) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 105565196288040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 1130534359360454692) (lf 1990885) (lf 1990885))) (node (node (lf 918820095354028164) (lf 3490133) (lf 127553416003606) (lf 918820095354028164)) (node (lf 61026049810471) (lf 7822122132363240767512) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132620) (lf 7822230230848925761582) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 1130534364192292972) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525703317) (lf 3359103) (lf 118760544075846) (lf 117108525703317)) (node (lf 9002839869819446395028) (lf 6641539521041959993372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 8265105227498765598796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547861) (lf 134149546344456) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330573028832560988168) (lf 105563719753758) (lf 8707836071577133973542) (lf 10330573028832560988168)) (node (lf 1564851) (lf 86866250760222) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 1130493676355878932) (lf 1810643) (lf 1810643)) (node (lf 3162371) (lf 6051171644292049518604) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3522869) (lf 7969885230639977381902) (lf 10134560903)) (node (lf 127005875364007) (lf 12885491779) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 123158187999272) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 1130512370469748792) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911367) (lf 3539291) (lf 7969930271034297679894) (lf 96217938911367)) (node (lf 131403384938639) (lf 819738698689347608) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448841) (lf 8265060175009817395246) (lf 5436448841) (lf 5436448841)) (node (lf 1067481769849749676) (lf 7674476113383164837896) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 30238247673875) (lf 105564056256536) (lf 134154915053656) (lf 30238247673875)) (node (lf 93696104703966975552176150) (lf 6420241642551826022428) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748167) (lf 1130511267736879112) (lf 119311441748167) (lf 119311441748167)) (node (lf 1112522164304265398) (lf 7969741112153366380552) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850667656) (lf 100066497314856) (lf 8707755023276515573828) (lf 972878684850667656)) (node (lf 499757) (lf 864786796570329118) (lf 499757) (lf 499757)) (node (lf 6510321741) (lf 1130511268676403222) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 114358605185036) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3473689) (lf 7674737324360576057356) (lf 1335429)) (node (lf 990895282651873420) (lf 819749701120606252) (lf 8560262136579375169606) (lf 990895282651873420)) (node (lf 12819226783) (lf 954868684722700318) (lf 12819226783) (lf 12819226783)) (node (lf 70925010280529) (lf 13288128539) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 9195012228) (lf 3227973) (lf 135249863294996) (lf 9195012228)) (node (lf 3154485291) (lf 116559171977288) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 7527082324569524437036) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 1130517868967493702) (lf 7047274567) (lf 7047274567))) (node (node (lf 5570224147) (lf 3342697) (lf 140748495257636) (lf 5570224147)) (node (lf 31339638579221) (lf 7527055291976643887128) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929188018558074372242) (lf 8265105214304626065460) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1941737) (lf 7231790284410349322248) (lf 1941737) (lf 1941737))) (node (node (lf 100615985488019) (lf 783715955829489692) (lf 7969822192339821985828) (lf 100615985488019)) (node (lf 31339772813337) (lf 7527082315773431414812) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603593) (lf 936833944040112140) (lf 48934106603593) (lf 48934106603593)) (node (lf 15638143161) (lf 7674737322161552801800) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 7674521152677973508110) (lf 1409392645)) (node (lf 352291) (lf 107214061240366) (lf 9445795929609149972560) (lf 352291)) (node (lf 55531042086981) (lf 918828887084204072) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942032) (lf 16510050422) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3020136461) (lf 3539277) (lf 8560181044298291658772) (lf 3020136461)) (node (lf 11068532865973856059404) (lf 1008922871206674499) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912724082829) (lf 954857684640268332) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266164902) (lf 1153059507275825232) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801155093) (lf 3277175) (lf 127555697705016) (lf 46732801155093)) (node (lf 134702322573461) (lf 963875883574804504) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530389) (lf 117660629778504) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 9076473698983914684424) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945346069) (lf 954870333855924252) (lf 9445777891021384646692) (lf 48929945346069)) (node (lf 499755) (lf 1008892084880998428) (lf 499755) (lf 499755)) (node (lf 14564384921) (lf 1130511268139532302) (lf 14564384921) (lf 14564384921)) (node (lf 8658018415) (lf 9445705818034183798792) (lf 8658018415) (lf 8658018415)))) (node (node (node (lf 1105927) (lf 3457325) (lf 6789140487533087719438) (lf 1105927)) (node (lf 1026915284114751620) (lf 1008905283517022260) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023044231) (lf 963869282075574312) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990887) (lf 1130504672680280102) (lf 1990887) (lf 1990887))) (node (node (lf 918828892453707908) (lf 3424599) (lf 7305649325995941199894) (lf 918828892453707908)) (node (lf 11142112669538808283150) (lf 6346391613663047041048) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7449747527) (lf 819750794525327406) (lf 7449747527) (lf 7449747527)) (node (lf 7315742765) (lf 1130538762373087342) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516339626117) (lf 3473791) (lf 135253218738246) (lf 99516339626117)) (node (lf 31339772796967) (lf 7526983236581629083676) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834291348) (lf 138004682096667) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023543) (lf 6789140484234552836104) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507029) (lf 86866250981406) (lf 7674728341350577111096) (lf 119307280507029)) (node (lf 1466539) (lf 1008893184392364062) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 1130512368053829652) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 7674485122781442850828) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 8560262105793049591822) (lf 11208351879)) (node (lf 1035927981061849222) (lf 112163071557699) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852101) (lf 123151745351720) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693605) (lf 1130533261190987832) (lf 7315693605) (lf 7315693605))) (node (node (lf 95668115988618) (lf 3440993) (lf 8560262110191096102934) (lf 95668115988618)) (node (lf 1581231) (lf 954846689523728408) (lf 1581231) (lf 1581231)) (node (lf 663625) (lf 7527091336166825705524) (lf 663625) (lf 663625)) (node (lf 909415) (lf 9076428662987640897544) (lf 909415) (lf 909415))) (node (node (lf 30238247673863) (lf 83567716098072) (lf 135255500439656) (lf 30238247673863)) (node (lf 101717107957911) (lf 774704902646890524) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 1130531058946473992) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896633) (lf 9002758780282980319240) (lf 16577896633) (lf 16577896633))) (node (node (lf 221203) (lf 12886237224) (lf 8707800059272789360708) (lf 221203)) (node (lf 12953559197) (lf 7895990176750040891422) (lf 12953559197) (lf 12953559197)) (node (lf 761941) (lf 1130522263792844822) (lf 761941) (lf 761941)) (node (lf 3408145) (lf 134149814779916) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 7969930265536739541004) (lf 1335431)) (node (lf 1288063580369010710) (lf 107215270019116) (lf 8707908146763358076998) (lf 1288063580369010710)) (node (lf 17248559289) (lf 954849988058873886) (lf 17248559289) (lf 17248559289)) (node (lf 1585337444088905808) (lf 13959913552) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 1138699) (lf 3162439) (lf 8560027921910960783380) (lf 1138699)) (node (lf 15772000427) (lf 117660831105096) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 864791195556429868) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798663) (lf 1130533262130511942) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013723795) (lf 3285391) (lf 114360350015526) (lf 12013723795)) (node (lf 31339638464533) (lf 6715425574329711493144) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 963875885588070454) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248886993) (lf 8559955857719852957704) (lf 17248886993) (lf 17248886993))) (node (node (lf 118208171532423) (lf 819744752848519196) (lf 9076626836764408348708) (lf 118208171532423)) (node (lf 1405154423310975000) (lf 819740898920677404) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 48934106505241) (lf 1130531059214909452) (lf 48934106505241) (lf 48934106505241)) (node (lf 1108019664322756792) (lf 9002902895471056437256) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 9076473702282449567758) (lf 4630683653)) (node (lf 1400995) (lf 1008913530592428078) (lf 9445777919608686968920) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 810743593928343592) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827427) (lf 17181925504) (lf 827427) (lf 827427))) (node (node (lf 95118293049483) (lf 3490127) (lf 8707836061681529323540) (lf 95118293049483)) (node (lf 11611185293) (lf 702645107438092312) (lf 11611185293) (lf 11611185293)) (node (lf 130306155323589) (lf 7896125292435443646508) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282128667113555558440) (lf 1130537661385048152) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 86321931657363) (lf 3219847) (lf 108864805060676) (lf 86321931657363)) (node (lf 134702591025317) (lf 1008889885857742872) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237781) (lf 1008918479602712652) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852679221) (lf 101164197019656) (lf 7852679221) (lf 7852679221))) (node (node (lf 31337759285257) (lf 89620801191966) (lf 9002893904764476096550) (lf 31337759285257)) (node (lf 516123) (lf 7896161312436369653788) (lf 516123) (lf 516123)) (node (lf 15101272217) (lf 1130533258372415502) (lf 15101272217) (lf 15101272217)) (node (lf 210015311740990) (lf 8781713103371979554824) (lf 210015311740990) (lf 210015311740990)))) (node (node (node (lf 4764803079) (lf 3408175) (lf 9076536752677232869390) (lf 4764803079)) (node (lf 30239724216359) (lf 105565330628662) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 918834384642424872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925315) (lf 1130522264866586662) (lf 1925315) (lf 1925315))) (node (node (lf 122891) (lf 3178841) (lf 8560036930209727168534) (lf 122891)) (node (lf 11142328850567594819598) (lf 864778000074522648) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449698319) (lf 918839888777412654) (lf 7449698319) (lf 7449698319)) (node (lf 7315497005) (lf 1153059509691744372) (lf 7315497005) (lf 7315497005))) (node (node (lf 6641530511650192507012) (lf 711652308504789016) (lf 129756331606096) (lf 6641530511650192507012)) (node (lf 65424767508503) (lf 774704900767809564) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 1130484879457419272) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986798647) (lf 8560027915313891016712) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715094446217) (lf 954849988058832926) (lf 7969930289725995352120) (lf 101715094446217)) (node (lf 2056363) (lf 864785697058684958) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 1130533258775068692) (lf 1728715) (lf 1728715)) (node (lf 3326211) (lf 6789068428839538032652) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3211577) (lf 8707908115977032499214) (lf 13356032135)) (node (lf 57727112241189) (lf 116561118134339) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 963886874261880872) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 1153059505665212472) (lf 16443580645) (lf 16443580645))) (node (node (lf 5435940877) (lf 3539297) (lf 9076843001849941131286) (lf 5435940877)) (node (lf 3691421747) (lf 6641602569237720039448) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 954868686199095348) (lf 6510223433) (lf 6510223433)) (node (lf 16040911023) (lf 6051171642093026263048) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546408279848181778) (lf 918841536568459288) (lf 135255903092846) (lf 84023517546408279848181778)) (node (lf 135802102669463) (lf 8264916049926136627228) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 1130538755527983112) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577798361) (lf 8560117987306438590472) (lf 16577798361) (lf 16577798361))) (node (node (lf 1269899) (lf 4832387112) (lf 8707836088069808390212) (lf 1269899)) (node (lf 1564735) (lf 810734799177547806) (lf 1564735) (lf 1564735)) (node (lf 761885) (lf 1130537656955863062) (lf 761885) (lf 761885)) (node (lf 3522833) (lf 6789140486433576091660) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155655) (lf 3326229) (lf 6789149493632830849036) (lf 155655)) (node (lf 10478164998020038606860) (lf 116559171977256) (lf 7969930297422576746566) (lf 10478164998020038606860)) (node (lf 516143) (lf 819741998432305182) (lf 516143) (lf 516143)) (node (lf 14832803997) (lf 11140382747) (lf 14832803997) (lf 14832803997))) (node (node (lf 2751668233) (lf 3473723) (lf 107762072190996) (lf 2751668233)) (node (lf 57728185999397) (lf 117660831973462) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745161) (lf 864786797509853228) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 1130522266879852612) (lf 15906676901) (lf 15906676901))) (node (node (lf 1225023080049508360) (lf 3309923) (lf 114360215797796) (lf 1225023080049508360)) (node (lf 12148170899) (lf 7822194189957278826520) (lf 12148170899) (lf 12148170899)) (node (lf 5704933395) (lf 963869282075738164) (lf 5704933395) (lf 5704933395)) (node (lf 16040927441) (lf 8707502788712033533960) (lf 16040927441) (lf 16040927441))) (node (node (lf 118207768879251) (lf 1008913529116033048) (lf 6789149506826970382372) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 7527055294175667142684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 10403020812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248985273) (lf 7674728314962298044424) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1335443) (lf 3408159) (lf 9445705820233207054348) (lf 1335443)) (node (lf 855771350710796430) (lf 1008900885470511148) (lf 8560262142076933308496) (lf 855771350710796430)) (node (lf 680003) (lf 7896161313535881281566) (lf 680003) (lf 680003)) (node (lf 123709890961617) (lf 16846225512) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11476787339) (lf 3408201) (lf 7674674278363839266836) (lf 11476787339)) (node (lf 59926403964965) (lf 963882476215304259) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947140) (lf 8264961094718503436332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 972891874627551259) (lf 15638257831) (lf 15638257831))) (node (node (lf 29138736029715) (lf 3228021) (lf 134151559610406) (lf 29138736029715)) (node (lf 93091568025198314593337380) (lf 864791194214252568) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 7822338321638029361206) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 6051207670890045292552) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551489900690) (lf 107215269888028) (lf 9076689887159191650340) (lf 7896026205551489900690)) (node (lf 12953526455) (lf 918839887569453084) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210438565912) (lf 1153006726154289164) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8658002029) (lf 8707800026287440527368) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 13221568645) (lf 3375401) (lf 114358739402766) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 98966985834548) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 954875284410613892) (lf 963865983540641832) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 106994141370981130044981282) (lf 891802896575283236) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835717) (lf 3391829) (lf 101165136543766) (lf 112711552835717)) (node (lf 130303739076749) (lf 864776900562878488) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 6715425586424339398702) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908965) (lf 1130537662458789992) (lf 1908965) (lf 1908965))) (node (node (lf 117110136283283) (lf 3473789) (lf 135253084520516) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 711654505716105244) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 1008918473160097864) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662549) (lf 127552476479496) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330573011789929414664) (lf 810734798842003486) (lf 8707800042780114944038) (lf 10330573011789929414664)) (node (lf 1548459) (lf 810734797835272222) (lf 1548459) (lf 1548459)) (node (lf 679963) (lf 1130485979774369812) (lf 679963) (lf 679963)) (node (lf 2105537) (lf 5460875833932270125068) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 8560117990604973473806) (lf 4764917767)) (node (lf 88859811120682653817520134) (lf 1008906378532012067) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 112163071557672) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 1130538757541249062) (lf 1876069) (lf 1876069))) (node (node (lf 3154239499) (lf 3440987) (lf 7674737329858134196246) (lf 3154239499)) (node (lf 16040452263) (lf 8264852997332330070040) (lf 16040452263) (lf 16040452263)) (node (lf 1504262754050555918) (lf 963865983540854830) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 15906676941) (lf 6124949611188743929864) (lf 15906676941) (lf 15906676941))) (node (node (lf 7822230220957885309060) (lf 810737553325326360) (lf 127557845188696) (lf 7822230220957885309060)) (node (lf 93694038668630720082395158) (lf 954848888546983964) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12617969311018801217558) (lf 747672307484549128) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16577781975) (lf 6789149491433807593480) (lf 16577781975) (lf 16577781975))) (node (node (lf 972861642219094152) (lf 107213926793256) (lf 7674737355146901635140) (lf 972861642219094152)) (node (lf 4094074909) (lf 8264916051025648255006) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956932425629850) (lf 16845553686) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3514795) (lf 91268860657676) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 8560172032700990390284) (lf 1106053)) (node (lf 846763051944411276) (lf 123151745310760) (lf 9002947965552190685254) (lf 846763051944411276)) (node (lf 12953575583) (lf 8264961087021922041886) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 13153894427) (lf 15101321375) (lf 15101321375))) (node (node (lf 79791760605869319544422404) (lf 3547567) (lf 127553281785876) (lf 79791760605869319544422404)) (node (lf 10920940896786378440740) (lf 123158390112352) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1663051) (lf 6715425585324827770924) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1130537660042870852) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3228009) (lf 130852890460196) (lf 1204243)) (node (lf 8929043885775664726162) (lf 6715398552731947221016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 8265060178308352278580) (lf 14295916691) (lf 14295916691)) (node (lf 1958097) (lf 81372987424776) (lf 1958097) (lf 1958097))) (node (node (lf 100615582834823) (lf 774704902311346204) (lf 8560036937906308562980) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 6715425576528734748700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 882790748511567884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248887001) (lf 9002893888271801679880) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 6124994650483552600078) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 105564793585699) (lf 8707908152260916215888) (lf 8191210140077751713934)) (node (lf 1728707) (lf 819749693805658152) (lf 1728707) (lf 1728707)) (node (lf 9445746397716005191888) (lf 16375513115) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 3020005387) (lf 3440973) (lf 7674728321559367811092) (lf 3020005387)) (node (lf 11068316684945203691532) (lf 1008918479804039244) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344827939107644646129676) (lf 963875884916981804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781959) (lf 1130534362313244752) (lf 16577781959) (lf 16577781959))) (node (node (lf 46731190542357) (lf 3162487) (lf 108863999754296) (lf 46731190542357)) (node (lf 101716973740181) (lf 105563317403672) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726246480931749908) (lf 8265105215404137693238) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13651122103080490516530) (lf 7969669054559328321544) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1253401) (lf 918841536836894748) (lf 9076770951952484466724) (lf 1253401)) (node (lf 12416622745) (lf 918820090991411228) (lf 12416622745) (lf 12416622745)) (node (lf 119311441764505) (lf 1130493675953225742) (lf 119311441764505) (lf 119311441764505)) (node (lf 1711438234930348092) (lf 8560262102494514708488) (lf 1711438234930348092) (lf 1711438234930348092)))) (node (node (node (lf 11074183301) (lf 3375405) (lf 135249460641806) (lf 11074183301)) (node (lf 125906229436549) (lf 954862087988478004) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 98960878764072) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1130537657895387172) (lf 1876163) (lf 1876163))) (node (node (lf 918828891447050372) (lf 3539285) (lf 135249997512726) (lf 918828891447050372)) (node (lf 34637770711055) (lf 7895909108658213191704) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 7896017207143898185774) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 1130537662727225452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190661) (lf 3383707) (lf 127556637229126) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 6715326497336932417564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 8265105231896812109908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547829) (lf 135249057988616) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330573028832560971784) (lf 105564056305694) (lf 9445705834526858215462) (lf 10330573028832560971784)) (node (lf 1564843) (lf 918821190502776862) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 1130494775867523092) (lf 1810635) (lf 1810635)) (node (lf 3187075) (lf 6789041407241773760524) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 9076689875064563744782) (lf 11208302727)) (node (lf 819750800901554310) (lf 13087801416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745223) (lf 112155286896680) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 1130517868027969592) (lf 7047258149) (lf 7047258149))) (node (node (lf 783713206178758790) (lf 3318163) (lf 8560226081394077073430) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 105563317141528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223437) (lf 8265096203806836424750) (lf 6510223437) (lf 6510223437)) (node (lf 1957999) (lf 7969624018563054534664) (lf 1957999) (lf 1957999))) (node (node (lf 47830433718291) (lf 105563317362712) (lf 135254426697816) (lf 47830433718291)) (node (lf 93696104730989123407757334) (lf 6641602571436743295004) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 1130512367248523272) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249001717) (lf 8560036922513145774088) (lf 17249001717) (lf 17249001717))) (node (node (lf 972878684850651272) (lf 100060054863912) (lf 9445624786226239815748) (lf 972878684850651272)) (node (lf 499741) (lf 783713201413275678) (lf 499741) (lf 499741)) (node (lf 794717) (lf 891795194289283094) (lf 794717) (lf 794717)) (node (lf 3293449) (lf 118756651761676) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 7969885229540465754124) (lf 1597573)) (node (lf 8117414155484147122316) (lf 105564659351587) (lf 8707836089169320017990) (lf 8117414155484147122316)) (node (lf 864796144030826654) (lf 963875883977457694) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12987084341976316444752) (lf 13288824902) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 83572078723204) (lf 3260741) (lf 140747421515796) (lf 83572078723204)) (node (lf 7181033515) (lf 116553870278723) (lf 7181033515) (lf 7181033515)) (node (lf 1053954476615417994) (lf 7822230229749414133804) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274535) (lf 972886377069330459) (lf 7047274535) (lf 7047274535))) (node (node (lf 82814444134824463330082835) (lf 3195245) (lf 101166210285606) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 7822203197156533583896) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 105565330669622) (lf 1744981) (lf 1744981)) (node (lf 17248919761) (lf 7305577260705321746440) (lf 17248919761) (lf 17248919761))) (node (node (lf 118208171532435) (lf 783712101566103580) (lf 8560118002699601379364) (lf 118208171532435)) (node (lf 31339772715033) (lf 7896017197248293535772) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106603545) (lf 1130517865075179532) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153056760913527000) (lf 7969885227341442498568) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 7969669057857863204878) (lf 2483134469)) (node (lf 417827) (lf 954858784151855150) (lf 9445831958406169002064) (lf 417827)) (node (lf 46734412128261) (lf 954857684640038952) (lf 46734412128261) (lf 46734412128261)) (node (lf 1153045214564909264) (lf 16846340214) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 5167620109) (lf 3359055) (lf 9445624759837960749076) (lf 5167620109)) (node (lf 11068532865973856010252) (lf 1008922877850550356) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886871749) (lf 963864884029227052) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 1130531064315183192) (lf 1908841) (lf 1908841))) (node (node (lf 29139004465157) (lf 3342711) (lf 134152767569976) (lf 29139004465157)) (node (lf 103916265447589) (lf 1008911879848591384) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 123158187999304) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 9445408580458776805384) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759301641) (lf 963856087936163868) (lf 8560118003799113007142) (lf 31337759301641)) (node (lf 499739) (lf 7822338307344378200092) (lf 499739) (lf 499739)) (node (lf 15101272277) (lf 1130512367651176462) (lf 15101272277) (lf 15101272277)) (node (lf 7986864191) (lf 8707908112678497615880) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 1006706695) (lf 3506477) (lf 7305649321597894688782) (lf 1006706695)) (node (lf 1026919682161262724) (lf 1008905279020490804) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 126458200121538) (lf 1008905279020367912) (lf 126458200121538) (lf 126458200121538)) (node (lf 1892547) (lf 1130511269750145062) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 3473751) (lf 7969732112650693017622) (lf 1171471)) (node (lf 11142328850567594852390) (lf 6420178589958019465240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5436399631) (lf 7896026214343152943150) (lf 5436399631) (lf 5436399631)) (node (lf 59930564993069) (lf 1153059509289091182) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 117108525670533) (lf 3506559) (lf 140750776959046) (lf 117108525670533)) (node (lf 34638441930791) (lf 7822131141761518780444) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 138005219033115) (lf 1761367) (lf 1761367)) (node (lf 7986896983) (lf 7231862342004387381256) (lf 7986896983) (lf 7986896983))) (node (node (lf 101715094462601) (lf 107212987498526) (lf 8560172056890246201400) (lf 101715094462601)) (node (lf 1466523) (lf 6420241643651337650206) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 1130517865612050452) (lf 1827019) (lf 1827019)) (node (lf 3285391) (lf 7969633027961332547596) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 8707836058382994440206) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 112163273834572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 954875276826345512) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 1130534360702631992) (lf 7852564549) (lf 7852564549))) (node (node (lf 95668115988614) (lf 3473761) (lf 8707836062781040951318) (lf 95668115988614)) (node (lf 1581229) (lf 963853888912687128) (lf 1581229) (lf 1581229)) (node (lf 794705) (lf 8264961099116549947444) (lf 794705) (lf 794705)) (node (lf 7449927727) (lf 9445363544462503018504) (lf 7449927727) (lf 7449927727))) (node (node (lf 47830433718279) (lf 107212584845336) (lf 140753058660456) (lf 47830433718279)) (node (lf 105015777091751) (lf 7527046286976412385308) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 1130533257969762312) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249001705) (lf 9445480638052814864392) (lf 17249001705) (lf 17249001705))) (node (node (lf 1286299) (lf 13087801384) (lf 9076734940747651481668) (lf 1286299)) (node (lf 12685058221) (lf 8264925058224903012382) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1130531059885998102) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 135249326424076) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597575) (lf 3473693) (lf 8560226075896518934540) (lf 1597575)) (node (lf 1288063580369010702) (lf 94562832375852) (lf 9003056051943247773766) (lf 1288063580369010702)) (node (lf 1153027620231151800) (lf 963857187447832606) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585337444088873040) (lf 16846028880) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 1006739467) (lf 3211591) (lf 9002749779680795328532) (lf 1006739467)) (node (lf 11745452171) (lf 123151745351747) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 819749695013699628) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798631) (lf 1130534361642156102) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161207443) (lf 3482023) (lf 118758396592166) (lf 14161207443)) (node (lf 64325255864357) (lf 864790094702608408) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 1008911881861857334) (lf 64327403610181) (lf 64327403610181)) (node (lf 2105577) (lf 8707529810309797806088) (lf 2105577) (lf 2105577))) (node (node (lf 118209782210711) (lf 819740898585133084) (lf 9445561718239270469668) (lf 118209782210711)) (node (lf 106115288719541) (lf 7527091322972686172188) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287332425) (lf 1130533258238197772) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153056760108089528) (lf 9076689871766028861448) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 90169483231246) (lf 4630814725)) (node (lf 1466531) (lf 105565196288035) (lf 9445804941206451241048) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 819750793317302312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 747687700647411739) (lf 942183) (lf 942183))) (node (node (lf 112710479093899) (lf 3539279) (lf 9445705824631253565460) (lf 112710479093899)) (node (lf 15906218149) (lf 6346382606463792283672) (lf 15906218149) (lf 15906218149)) (node (lf 114912724033677) (lf 8265060173910305767468) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282128667113555558440) (lf 1130538760896692312) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516071190675) (lf 3375485) (lf 114362363281476) (lf 99516071190675)) (node (lf 103915996881045) (lf 7896125281440327368728) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771141) (lf 963886881375436884) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852564565) (lf 107761266884616) (lf 7852564565) (lf 7852564565))) (node (node (lf 48929945329673) (lf 86865915215902) (lf 7969885243834116915238) (lf 48929945329673)) (node (lf 417835) (lf 8265096193911231774748) (lf 417835) (lf 417835)) (node (lf 1008925627905638552) (lf 1130534357884059662) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 210014640652350) (lf 9003074032256896827400) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1543626759) (lf 3457327) (lf 6789149494732342476814) (lf 1543626759)) (node (lf 25841275035655) (lf 107215270101046) (lf 25841275035655) (lf 25841275035655)) (node (lf 1035945575395639430) (lf 954863182198259752) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 1130531060959739942) (lf 1925283) (lf 1925283))) (node (node (lf 122887) (lf 3211609) (lf 7674674279463350894614) (lf 122887)) (node (lf 11745452199) (lf 711652308840333336) (lf 11745452199) (lf 11745452199)) (node (lf 7449665551) (lf 954868685796442158) (lf 7449665551) (lf 7449665551)) (node (lf 13429720636300764741676) (lf 5239505895649074839560) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822122132367603810436) (lf 89620398538776) (lf 130855843250256) (lf 7822122132367603810436)) (node (lf 30239992635415) (lf 810733698323644444) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003847) (lf 1130485978969063432) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 8707601867903835865096) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307280490633) (lf 963857187447791646) (lf 8560226100085774745656) (lf 119307280490633)) (node (lf 2056347) (lf 774706002158518302) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 1130534358286712852) (lf 2056403) (lf 2056403)) (node (lf 3350935) (lf 7305577262904345001996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3277113) (lf 82473304375316) (lf 1122313)) (node (lf 31338833174537) (lf 116561320345684) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 1008922871206674472) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 1130512371275055172) (lf 15638241477) (lf 15638241477))) (node (node (lf 5435940873) (lf 3162467) (lf 91270471270436) (lf 5435940873)) (node (lf 7717953587) (lf 6715389545532692463640) (lf 7717953587) (lf 7717953587)) (node (lf 15101206733) (lf 963875885453852724) (lf 15101206733) (lf 15101206733)) (node (lf 131407344877742) (lf 6124958618387998687240) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517546404981246148614) (lf 954852741401444376) (lf 140753461313646) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 6641611578635998052380) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164759) (lf 1153059502443986952) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577798329) (lf 8707691939896383438856) (lf 16577798329) (lf 16577798329))) (node (node (lf 1286173) (lf 13086818344) (lf 9445705851019532632132) (lf 1286173)) (node (lf 4228309039) (lf 7527082316872943042590) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 1130538756467507222) (lf 15101305045) (lf 15101305045)) (node (lf 3391763) (lf 8560027917512914272268) (lf 3391763) (lf 3391763)))))))
set_option maxRecDepth 524288 in
private def p39041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ac22b538f846604440d9835904ce05fc9c6c84110172474405435180ee116a1a6c351078a0d329c5c5ff0c1a18c2955c07d25554e260c686110b114e1e0a686070a9d4e162ba8456a7070fb46485381808202449bfc019019d06ae0d59085037e44ca0d5c1bd038642320d3c1ab0036069a9bed37d26fe442c1429134a6ff0a241459100a6fb3d1c79e82871e714dee7878f4d06463ce29bcc239009609429bbc39907262c9a9bac11902b94dce01080bf24e14dc62fc80b909621b7415a936f928e215648f885490b3223c42c536d8d2a1afa9b5c68d04b14da629c85e6a6cf028406553658172408213bc413082a09da9b1c41107094d8608c81a4a6bf1f1431b535d915a250c45c5267a4ce0b6a9adc88d122909161188037055a09129acc11902c54d5e05080f2a6ab028407753538142033a9a8c5d907c108b60fc85cb04594d3e3588276a69b1f2431b463981e60a6c05082c88c6f18e42e5863691170f04447888aa6970dac4a98873927221ca9a4c4290d1211343038549249108b6079822c842b07dc10a53478a1a1cda492c93d12494d1605080f0a68708f414d802aa6830d6c133533f803a199299ec42300d2114a99dc837125324744945339860a0f8299bc1d926014cd6028815ea66708ec3568664a663047c2b78514906720cc997c93d0fd94cb647f890a913b227449d87eaa657006c01080f0a65312142358d6ea64f39e418e8de0a64b149c991c945119324e446453218852011c22549418cca1e8c39a85e68fc325043f0931f91e6186a21dc42108754c7649d889ca6370d6c62d53198462091298bc06d01251cce3d18732a62b1084336847708751cce39985e6a6270c74337803b048d4c46336847b0d7d4c3e1cd883d907a24ec43d530d8232057a985c4910bda12a206ac18d0c2208ba068c0d100220352936c41324d94c260f9840102e20872983c1f3080a03a410f44b187da1b743d8422b83f208aa255c4ab0b8612c2982c56926071f8c414416783e2186c291820482c305840098166813708e4022868b067a095a04cc09b001e0262980c06d01314bfe02884468fa7008400d861101e11f4600687d30fa112d605284b5019d117e03d845ea5fb187497dc7bd25e3253447852e391ea204e49c881288bf10ac2c186af08bd151633f8444810708ec1bc82748103016402d805d00ae02040418545208a432488d805505ca08ec97186ad22a64bc413752f58cde0912978c0f703161be457452e380aa4b4e11d82728a8b016402d805700aa10ac2a28de5205a431417286b301ee117c9598611082608aa892c42b25a51516215810100b6015c02a8545224a411c88e92f50d664b8c95951258a8a016c02b805525ea4bc489292f98d564b1a978c05525e24bde387904ca5eb4bd482082e922494bd617382e520991516080805b00ae01542a29047223a0b94979c23b0d6609ca978d2b30d6610ac971c0f7033e117a2a2c05b00aa4b8c96386af22521ed4391912a8a6f14dc2a285e6a5df08ec353827285d7029c17580eea5db1d443ce52eb88561a9422e52e9860a0e1a973c05102c5238696c887c8faf1f5c47085a8a5cb04640d4487f923a21fa96bc42b25ad4b8e02a92bca5c310a411c805300554b7e28585e689831a14260844492574b7435f486d800e00044364803927a200a3edc7db12554b7696c890ca5b71a34029844890db04ec43685a8a5b324f441952d78aee116296ac6a5258d4b4e2bb845ca5a3148459c483b809e0d140b147df8fbe20ea403c7df100d02ae0fe80aa85c70b8c16f83e0a59f247447052cd88561162963c42b08b54af621592c6904b4af441252cb842e17441f052c989c649963f2882a9177499445d52c78d66116a962c6b104e94b0e11d8276a58304640d152518c06494295fc3fb042522de45b92bd929e23c295dc157028a00aa95cc14102a200aa109c60704254ade215845ea56b10ac359845ea54307dc95052b384761acc13b52b18a16154a94fc1f7253d4abe4a788b6926704ec44b8805923a201248cc9331231237e30084c890db237c40147e98fd221b2956c93d11254aae3598274a55324644998894a54f23c4468c94f11a14a963fd88f28fcb1f9445d485192862142951d25911e5236647d88d88fc71f8c46a487791b223ec43b52a18c124a7e1fa8214a53b22644778838a53716a444988df927a237a929c60924a54a66434893910394a5e35f9295912624f44865293880e336a948c86912722512947c82112914a362048c06a517056c2218554a513253449f5287871e0f541775285818a0852941c23d047e0f82940c27d2225206e3f287f902111fee4a1881a8fcf1f9c3fd527f81da08b2433c94310cd49f6216842f0bcd49ee2828568a4f3048c39c854ea4ef0c1414c83f707c149d60f885fd040949ce1fc814b249149c610a821107f2058a937c5fd0f5d49b60fc818b045549ae344844aa4d320c447fc93b107903d607a801901ed1f3e3e788ff0c8d499e93087bca4cb247c4aa526385b649864aa885f923e217a42dc94f10b5497e08c802aa4bb07e4116525b8a16153a92cc9431281495e4a78824a4ab255c416c8fb105925364a7894ca4a707dc064925187f60852410c7e71041493e0f880b5040e4936084924b9036250c3fa421383ee0534109524983ee084a923c493098d) (ReplayFast.packedGroup 6 0x247e0208090923b01ac048490988de501231ec0650c79241e21493a8920b108c9d0490380d24fba47dc23125e923e6277930a91df1814945420583e2081210fc1f3043d23b63049284849308c412442478462091a103c1f1040d08260f88208840307c4100420383e2080a21cc421087110fe210843e844307cc110421d83e6087210dc1f3043509a6119826888a7108c229426584660992131c23304c523ae20a927e911f11ec9d34117911e045a43cc88f10f120be447882e9047223c4114817911e205a3fec88f0ff9221e47d8886919b23ec47c48bd91f62332459c8fb1179223647d88b28fbb22343ee47f1911a1fc2284c8ef0a111f6647787d8914723bc451480d91de2032458c91f116122a648f88a8909b247c42647f9923e1fe2434c93910d1212e49c884a910b250c44247ff92861ffa3eac9430fa922b64a188ac9113253c444486f929e21ba441c91d11050c0e48e830291d3247449a47cd92761f32397c9210e5d191e484864691cf241c32348e5920a191a471c9030c8d172647685c89187239c2e448c191d21722444c8e30b91221e47585c8910b23942e4450991861422441c8c10a110f0644483c090c722141e04801910e0f023ffc88307810c0e4318302822f200408b47d58ffe045a006c7d500191f363e6800c8fb31f6400647dd8fba00329f1c1f727c551263558456a71716ac9c553c180d24f021c6c42b07194f4e23893d286a310ac1a84277847609da9b5c23926d54d1e3d19346848b19d41225331885e4cc206ac1f901a94c4e1439312a5ff10a497f52d780f64b5a260c429098115162148544a24b01ec89242eb80ea0baa928c1f724a104860fd81208e6f1e8c39b42a3847a0a8a138c23b04e1125e2168496841f07dc107421183ee084210bc1f7042d096611c825884af08e412b42538472094a12ac23904a909be11d826e888f10a4223444d88521132367c7a50d9d0c3e11f830e8a2b10bc28a425184720942114c1f9045108be0fc822e844f07e4113526f87de49ba224c429089111162148444a58b01e496253d980ea4f62959c07d25654b6e21492daa88f12fc22442738056195c13940f7847603dc0c5826ea88b060c015544388f65092980c1d726015106303816284cf1a5c119941f04cd50fe336943d91324e9aa1ac90d100604ea9ffc06f04760b9413953918b920f04a1a88eaa71b019411993ff271a4e4222cc42b0aae11629d3c03d274d50ee0ae94398042032aa1bc07125f149de2089276a86b23ec44454338622058aa18c8f30c3121164468844a7c30a049f0542f8b9a1612a16c1df0086508a1b9c37307c150ae07782f926aa029ca14c71905914ec6023845c91334ec444c5427835200840795425807a4c4494a93a6a72f0a049cb542380de025a46ac5c911aa15a2a10c2812682507e99686bea83b0244a0dc01101e54b1611d8383258950663e8889ea82f08ec1bd86b104e109d611d827504e60dcc17153738c124dca9e6c23b279950563938761126a247448886baa70b1abc9c2541391e6231e4a188c6a74f108433693a6a807016c35f9403281550262119408a8231ccc2f3811f0a294da603e92b48a8f151c9b4443d884210f2a07c23304cd4f86119869727c150361659356a69f01e411d8383269d4aae11d92aaa81700bc0df808ea813156c22954078b92235646a893911cd4aae1bc92aa814b02942f354058cd64db29e6c6b127994d6e3f8935b0d79500e9ad87f0a803224c04753ff822206d40bf53fd83ba4faa2bdc5810af54f6e03d93da8a6b14d42f3538f80ca4e3a9fdc6050a9d24f6352845b885601c422d4917927a245a9fcc6770a4a1d129fbc27f06b64c3c9a053f58cfe4f0e2a093c29103253c44083c0a7e704440da8521007a04ea9dbc55b08464eda9f8c52518a54ede13f86a1276e4fbe1ac93c0a7db077c9f5c04301254fa611d92aa926f1d8449b8844a7cf1dac1c5455583a2025a2a8c5510b9a15529f2c76b0b15112e214844aa76f4edc22953e38c0e0842404c93b101118f631e863b27c30d64133432f86720cbc1f0534184664d029efc6c90dbd4f76088817ea7b71a9489253d985ca4bba9ebc2cb01e54ede9db88a2a7ab130c25c85e68af715ec2f353d380ba4efa49bc88d126d240649e89010c8d4f4611d82748fb71f6c44c492f927624ba9e7c23300b64d0634f9340a79b0dec13a53cb884200cc21e52e583a64b929e1c42927854f263fd8826a65f0a841f04893a65e224a9e3c0330b194f16119869f06ca099a9e1c05108954f0611986a104cd4efe211869d0ab2114a9dec1e30131245648a8844a72f0d64190930f272d4eee007801f0d1214fc225465b8d2e0d649cb932d0cb54ee62a0815ea76f23bc42153b591464ec69d886b8a767175c26344c585861314067465b8cd21afa2b9c6a90eda196c37f456f8ae615bc2f353b191de244a9d7d31d1215163621086770a3e10f22c5c58b0baa163295ec07d25794eb62d793ab8a1616229d4c7310d1219929d3c52108794e96344853f264149ae214926aa7470d949cb4915911a245435d53a18d3a158c229539fa6da01749cec9132737023c3f7c8ef0fdd11760ec9316871b1abc038845c87170e2c1e6838ca73301049a9531384624c4a9cbc23327214e56009800f03454e4e00781a4a7231a5c032826688af)) (q (ReplayFast.packedGroup 6 0x21a442944ad892212b2ae7c5bd0c655736464852aab9709ac9b146e38dd21b8c33255c98e7249baae3c3e90e861ebaae2c8d90ad1570e2488888ab8310c42a555bf860a0d2aadec5d7099956ee342844aab7321dc1b555b782a6153aadac60324a2492402480bd027a00aaad9c3e925221ebaad8c873105156be3448448ab5b1ab413855ab8a1e0482ad4c823119d569e0a5834aab4b142c2c355a38e720d2aad0c25d06d1567e30685b30c6556760a9834aab3725244668616ab3303a41105265a4ca1392acbc60f24d9565620583a7083d564e20487bb2b23495410f558f8d5e115aac6c0e90df2139445c88bf0fca22144178955044215843df558b8df21ef2ac4c17b08a24b241105587825a0812ac2d3c904094a469488328ab071ef445d84e4ab0305649244887910e255aabfc8c90a4d55f630685b10c6555ee09195798c06518aabbc75f0f7555d63e4956eaae70bf4440556d8c1a55b2ab3d567095155c609c8208aadf16dc2ff8632aadb16ac319556b8d4e09c2ab4d55b0389559e458881e91b323644ab55658d5e116aab1c88d129155863458252aabf125c2f3555d928e22c4256555b8ff62042aacc04f04a1555e20482210f7655560b487550711554e3f284e2aaa31a04129554f8c064a7aaa6c25304a2192400792d2aa97180c10a554980f64b32aa3c40b074a107aaa2c7f91055227602d84710d42023c44e8452aa871a04aa0c04504a94a76a7a831f11c1163601f94f5253a163292fc07324bd54fe3508264907714149c845438a8620ea040c081011d54f634b805b28ee503c17e83ff2a771ffc42e82daaa7301dc97c5401a8021632a38c52528e154de3f288c085db01d417655358fde244ca99c6970d7d54c61888246aa5f220442782b4898701342618448aa5b00bc23e94c0aa57012c12a55138d1a544aa80c04f2a0150ce33d9432aa53184492e55278d1a014ca5d5525801e0952041c0790105548e027868b068a095aa90c8d30ac9547e0268446aa3b19ac01781bd24fd113634680530899546e019808ea8f31fbca3c551982320cec0b155178aee4ad2a8ac33d04ad544e029844aaa234a5421d550f896612ec2b8c5710ada179a402c805048d54361729356aa170b4ca3b55098a824bfaa83c67f1269514e0289452926b013449a5505895a540e45888c0aa031a04a7fc33b04ad53f603e92d4a9eb0c7ca7a54fb80f64b52a7cc67b087553de3528350a9eb19e412354f389261b3aa78c30507112386470839a900b201409d54ef8d360992a76c38b06b2316aa75c079297953a615d82750c92095c12a832d05720b8c1f0837704dd0aee15d833704a1539e15c83e0a52f4a5c21d54e580d602848d754e3807a0c7412354e1808a1172a6fc06506b2503aa6ec57728a1536e29594d99192230aa6bc68b04ad531e01f8465298e091aa6ad4a91219534e1828411071153462e58588a99f192496354cd8c920952a65c187024153263408254a98f4b64486936ca98b00fc33d94c1063a530e44d87df048d5306290843c873b0c7498988e1073952fe33d9319253a10f2a5ec6a70d0252ee9e892d304ae49dc12a54b98d1a095aa5bc68d04a952d615e8254a96706d4a58d4090ab61f5e3eb88a0a833044404f8035283152be03681d7012150662119419281152b60228250a9574c4c337892aa9534b6412354a780e2025207bc2e501ed529698994a3a5b2243435d4805900a20daa50c0470129527e0a5949d87f21824924549b807e19bc35e890d255a4b6421d931909320a949cc54998cde1afaa19c03f087a091c28b9432a8ef1a5c1418264a7af21c41b544d180b60a0ca0544cb8996173c268530b91fe46bc9e0802128ed46be350806911fe4f5c13242ed85da4c2a86dd0db0ab646baa4bc02b032a03baa23d44727ed4c5620983888a7b243495684f1262914d629e8534a90719b4a41540980ce5022400c8551001525630d9493910a23caa48c11925cd523e1828346a91b1ac4969548b8542199286ac55d0ec11b0e36190d4a9131824a315487893a4c5282ec77120b9521618883b2a21f443c81f53b78cd21ae2887d3b7221e40faa41c89927ed0dd61ba81a8a7c301949f0510f80e2441c26c92b70d56443aa40c90d0d7151fe206841ea8fb4ab4486863aa8f718042635479922618eaa3bc353035151d60a38120a8e719ac35f53f780724fdaa38c677087951bea368c1f02e2348aa36c17902e6301aa35c17908a551a61e1838ea8cf19fc22454658bae18d2a31c3f5249151862078226a35f158c8d750dba1ae156486d545f860e0482a2ec30b0241516e3048210a34f01bc9b846c38ab615748d346c187520e2a31dc6c30c761b02a2cc60f04514ede9db9106a8af242c35c545580de0252a29c54924d5514603892cca89f01c4975544d892a02aa723ce471c92179a943c411250d512e81f80fd1fc9511e94a9410a8435044336803d121a4ab421e54118cda1af29fbc49f26294fbe3d087310f3d4ede26b9104a753183c92e53a786a61db29d0c60304214e7e2ea854ea6e30b9c985c6ad25a54bd6336936ca51719a435d400d900a00320b3c5f102cd4a1693e941081ef01cc07b527f88e64e7a938c1f724e1493e1f5924e929f1a5ca10494380b64fda49dc069276d196e140865a92730fb49b849358852511a490c0750129) (q (ReplayFast.packedGroup 6 0x1c84b0b5589880256221b7c46506dd5b5624396d4a5a311f496856b18d2e5ac2b38c1f72ce1589e2169626ad13016cb44568788e25a1ab3dc0372cf5531e33d94c6a6e700449b9569b8ea25a6ab7cc6072df109de03e8276ad9b1a449db56258cd65a3aad3c6792d99561e2859624aa170fe4ad354c187ce561a040c02d0101134624384d0a97f016ca8544c5807e52fa1bac03d2981047608e837483eb0134262411783ea045a284c4270a11220e21388828fab07d43ea4303846e0c0a9cbc1b3272d59d61f59674aaef100cabb56e787de5b9aa86c0752a1953e601f94f8aa7f01a4a9f569180f65a42b3bc68b2ced571e2fa95c6ae2711f49e35471807a51c2afac1d32be957561f695d4ab03181cac0551780f6545a9c2c42b270924160338904ae23103c9d448ed83ee23b2475c1f911d55c3e1fa8212a96f014ca5b536b80a64daab86c40f2cb55c2eb82821d0eaa05a42c456758bf659d2b84c60f0b7218cab83d249042a028495d569b860a0564b4d570588121eeaad1c3ef0bfa1fec92c82052b4649bab81c5f5025e0fbc10257018eca1da437356ff8c0213fc31756fd8bee590ab7dd257129a08741ae87baadbf17ecb6f56f982b21d442a755b587f656d26cdc5f10c3536666cd8d990bcd4c16982821cadef087caa2810a801b027c01a800cadeb05cc10e528d88064a32b79c60f0f9618d2b78c61b2ddf4bc43dd56ed8b2649eab75c4910be61722adbc7512b6d5ba60c5841307095b9e2fe8206adcb156481b56e3974a02dc69856e18c120852b6fc0b7040d5b762af8884adb70d5416a43b9808a502a1b7c0330cda49fc34a866d26da00cc486890b255a4c7421e85972d250db61b783b906d95b66964821a84ef1acc95b861104ee08aab2ec5052cba159ab6bc0310cde49faa3bc05b28ed5b563368899278d50ce95692d928655b4e01f867b08795b46036811903a206a2b67c40705b55b361918246ad2f1a14b4b56cb801e4b1ab64d41f04c9530e1ac82669c47384471184631c2d4e6e33d803f28e20c8ca615319807e19ec98c533f803e4cfa41cd4e3037a4e6c41c52d1837e4b42a71c67b29c55b1e418880902fd5b163369532ad8719b421d56c1897a4b6a163c04b058d5afe027940aad7b014ca0555f792521d129fcc0752bed4ee602893b88fb71f6c9fc55f783fa07e417280ee858f1a1c1638254a8170afcafb48939126502aa8ac68b2a29201633c832310095aee3ca834a9427265405a8a12906720cc9895269a4d24c62b5cc04101295ade17480f4a88f1a6c23b827d288d5ad619d854ead6716cc22b56b18cd20a0c35e56af84fa441ab56c5fd07de1ec2979c07d25e54ee60fd81f727710036006813aad572204478493b88e224eab54c1b90ab62272b45c685008e5a2ab53c46525e95a963b58388ad4704bc6e456a183f607f4214804700555a7e34a846b288d5a7670884671c2d5a6e1d1834aacd3013cb345699802e1992b4bc4bd0a7e1112b4ac05126e95a4e02e8452ad2307ec0fc857703495a3e34986bead1b1a14b45c4bd08915a1e02e82852d0d5a2613f96878386023ab42c6530dd95a0e1ad8c4aacf759ec122568196ea59fe05b8cb2acfb129423f843aacf720e43f78080a7bb155c1a98e8380b206c49ee4d958aea0e226c7cd95094212746c74d959b2a1294741567982e6086a3ebc5590fae4efaa93c6b300fa549ab3bc33d04a559d605d82068dcf1b843738664ace718443b5819f0b111b363d286cd0bcd59c630380a90142179c1e58214acdf17c4ac3566d832e0674015566b83e217c44425669868a58c2b33c429085a131ab32c0870219499e14a80e524cd598e2098611033e08aab30c4130316089ab2fc611031a08a2b2ec4e30fca235ab2dc611031a08aa933c4070df2499ab2cc4130336089ab2bc5f12c8559562f89643254a186ab29c4f72ca317c4b2192a50c39593e07184f7043e209430f48fd8ffa23f2b26c08b0219592e10b9453099559260628216ac8f17742eb8588ac8b087c15bc8250c350ace15b83b5056558962d79624ac870fac05a8206ac8347cc7d28467241158fe2c8852aac7b14142cb852aaabb17e4aae95d4ac7734ccb1cc5b70c6d58de0a5834cac6b3d7c8d98283232158ce35b879cac631a2c12c562f829a4f8ab16c7431a6557e61fc95f8896317b4acd84b0ac570a5415a56298a0a2222b13c02b0cbe125ab12c14d0a99588e3019272ac43254c3dd561f81d2587637c82daac371f14319561990de2192931c6f924c61efab0bc71527ea131ab0ac1ad03d9584e1a3874f2a5558463e3841eac1f1ac4138560d815a083a49cc2951271582e3a18328ac13144c0905607881a0fd4b02c3b10f92107ab01c3b12bb157c6204875f2be158061f883ab083d57fe03a826ea56b117c95a8386ab9b57344a255fd88121ef2afdc869064d57e60a5820eabef1a1c12a55a38246568aafac37900f24b02af9c3f1083d57c60bd87bf24aa0882af7c881109e0ac2af6d5e105b557ae1d6841eabd301e413755e787ca0bf41c98243064a574415b55e58d0e094aaf1c87310c557864168860abbf097416a55dd8f8e5652aedd5d5251e0822ab6c5ff2ad957661fa841e917b164431b486b8df21efa2e3c32910ca21ac44088bd0b8e14aaaebc2431799575636e85f90f65574e2fc84b0aba3) (ReplayFast.packedGroup 6 0x1ac403a92d29df33be4bca982f86ba413ac16c06b012a0044077582b80d64d5a98bd0c71e7a4e5498b5829adce492c081581bb03620aabe4c4092aee05ecbe45827b04e0a1413f90feb04f3cec13c8f38b04b6094140827f1e8d6096890828b1e750bae17b82eaafe31f9c430556987de55a493a541d86620f82785c86f10313c1e78587a71e0d4b2e308973ca073089c199c06b28390bae1fb8a8f1516338c1998c19080a038417597f104b640e418292cb175a4fe414e9743104e20acad1885f05aa0b7414987b5049a5c6c71b83e0a5970fdc0fb814b068e0af415c92caa073338c0708c6d1a3e09c4b9b826f2bfe1a9c03c8ef902f6350c2da97fe9df33be4818828b20715fc61998ce31832038420297f11a3e0c141c383850eaa05a41109821905a255c43557f198da338c12e833318323e0607080f520810bae6718c1901c231b41fb8b37010e3e0412d93f92fe20c14c108d6305d63beabf8cc6d1a3e5e661cb97949f032cdc1fb8f81060a0e14bcb8d631df635841f08073053603babcbc3f700da5fc40484f8198da338c68f97992e8d0cce6718f8106660c140c596e90712096c3aa9127880e608a199cf8118da338c68f825d07fe0cccaff80d51a861d7cc115123a3763ddc1429192866731b46718d1f04ba3e040fc83f72f2e609415c82bf1c12448c1f087a70666449ac12cd1f04ba0fdcb2d911721fe350c143875f224244a436287710eda0c241a458238df25f9c93087beaf2f347c1ff8c6d04ba5f9c930958aa9cf0a1c87f4f8183f231b467183f7166e021cbcb8f81060a0a74c1094e707121ac496980750dfe3c2637c80e51e11539e182982103f20fdc0cd92ef1ac6539c9be582187ee508cbf8c24b2fe13e066368ce31a3e56b4b9b83970df23e02bcbc1f915162a3c1fb9797060a0e1c14e824d2e35607e1fb824b02aa0d1abcbcce318da2cdcbcb8d1ea7f34fe46d5581d80ea01e4816581b90be5f9ac0cc0891a6d605e03681a885d70bac1f058158f82107ac09c8c71021604600981a8b01f01bca46580d80de4f42c05c86f101d49ee2cb927a8fab05b409487d486d3216c43782d70f6a0da2c04c85b2fcf1be4bf358078ed6067c1c4580582d208aab99c6072e65600e4a6958aa8af1d643ae87cf28ad5fce04397f2b003022c79e57ffac1e4acc13780790b155ff6043808918e95fee7b2827d1f755fe627a810aafcf039416e5277860a093493b87a32fcd5fdeb9b8f50afeb0b541df8366afe7026479e57f180860d1a59ec08701162cf299dd33b0e895fbe42a882aafdb2f9cba18c8cafd716d43d057e9a7925d0abf3c30524ee10443d29720afcb16d4bf1c18d03d15f86a5b834cafbf1d440a9834cafbb01fcb7b84eb2fb7544c26557d981c20d7abebd3c92dbd5f569e4972cafa733bc12e8d2cae8b5d14ab59040afa30f3c16457cf80d601cc0f357cda4ae5cb2b1bc2410e7258dabe5c49108a25972b82d7052f93495410e5555ae0a555410e57c78b9a177426757c5882a0352be1c24106995f0627a810caf7f08fcbb157bda51e5b9aadec5cb2b795eee275810a853b1e9414e83e0849b0fdc126874f06910d7e0f9925710b60d7c44057b9ae865ebab19c7552c6551160c49444af6f01ac04a57b596b603845c657b384ba417a40dc81b10555ec6bd484510b8a15aabd7cbe72e462d6abd6cc8d2e462e32bc6d78d194d5eae0c195aaaf5313d422884e2af4f13d4b7b57a583de5e8e0f4806d01295e862d7850b270d5e7e2fe83ef2f2208121b8c2d5077e0dc2bbac0ed2ee943ce8e490f306b24782bced5d32ac7558cb98579b8c1234f2b24c1552c915e666718d1f18da57fcbcbc3972f255e5682195ff222d5e4e12e9116af234a3c937578f90aa207abc6d72317455e2e9aa800f26a55e2692e80a12e795e1e03c92d2a5534aa436f5785828605540155783918e17d4b1e55c9a4b25722bc0c71909995cc62fc86dd2e615dfe28296eaaefb1494a10577bacda08aabbcc4952e790f6e1ea83c707b6522abbbc3d5078e0d22bbac0eb00555dce09f802aaee317d43d9576f86121cda3edc7db28e15db601781bd051649fabb5c34906965da60278254944f289c5158664aecf1ce43a887af24de17d45df5765a58a0bbabb1c30700555d868bb828722295d7e3a78798abdb4c1c20295ecaebb0a541f685f90dba02e4b8c8857111a12b21afc2d506be0882badc5f524b21ecabacc947116212b2ac0c60907f25604476924911d64dccbabc14300555d56249849505455d4e8ad910704fa4472ba8d041207e09f4825574ba4925d2c10a548ba506522c1f0574f80965322ba6c0e519b15d2e02480ceae930854924804926a55d1e12e9040ae8b40fc825828904fa3becb9b9040ae87038410f574182f60882b8fd71f069d04ee48c88348017002c09d573f81ca038c5fb573d8456497403980f2ae770fdc19694e6ae7300840d4573780de09bab9ac32d07c15cce0ac8216ae0f181cb835731817212b627884acae331b74b8c572f853a53cab96c0e3043d5cae20983e0a96b012ca5a572987f25602b93c17b04395c960a98550ae4717f4b2157218cca5c6c1368386ae3f0f54164571d8e762402b8dc7650ed21992b8cc0b905695c5e4468856a62b0c1498a571587f2492237ec0b92cc91bee37d86fd0cc9592e304964aac2f)))) (q (q (ReplayFast.packedGroup 6 0xf341a4976b0c9a1924340975f2fd61db237bc7090f41028e37b80a317595e56c0c8b36af1b3fa48219355001e4d9a37bc0a305d632c4671978d016a0fac0f883112e460c0620382951032207c42d88810ff2215416d82d5046e040c15a82af0dee1bcc02d827b0cea00c4123883111fe503c1808a8d0f9d5e3605180e519c55b6e65897231032216c6588ce32c3b0a54b08c40701ca5872af9c49d29f1417e207925c8fe718142634309903a204c0e340a381460c2417587f316fa417c9cac7c124cd417e20795f29ecf0fb4aea936f2e311fce05187f306113d4e308819f045d1fce20783f1083e101c39c87c124de600c49f40a38612103c051873905d62c6c5c68c8d2f5a02d440e88c91892021cc1480d70ea22e342fe8b1b19de60d40978611045e05a40cf9569072e3362184c3090146101c7b3829507e21ce43f9841f0f825d9c5ad97b51ea65b6c5d147f388161fcc175830908165e341e680a3080e3d9c14a83f115a22d6cbda83ed03e605c4b0890c720861d3c9ca8073258209541a347f38612028c2038f67016a0fac0f882eb2f1a0a543f9905f04ba5cfc0819795010e58445734f6785d62c2c5be97ed104e1fecb81875119850c261f8873905d63d9c3e08309083d5e4641089569ea7101c5ad97052e86096c7a95767af225c8ab6dc3ed052a5f6449f9766ac23419cba155e1af1e0aba833c82710561ffc42f96da8613102c1844109904660e2051c3f10212028a7b7c0b530513d9e5c697912f59028ec3083f105d6028c182840b068e3d9c06b8f6f20ce074420f871f26fa417a833c30530764176c1883889edf2fdc204986e9ecf028c205986107e20bac7b38f6f20ba417e2038c3b16d62f54bf49722a0bb107c81f90430e3e0a1c8254f6f87e2028c20582eb0e725ed407097af1046252cc0a926e9ecf0bacc2e4f53abc20b523facf671ea60a1c7b740a381ea028c175973f30e25e343fa826f2c1e410cc17981c8feb3f2c820825d30d1028e1f880a30213103cb0840a385d661841f8986d02120c141a3814f26ce032c0fe80a307c25cfc6d6430999b22fdcc2a97ac82130fc4c30973f05d6034405681af30e25e341ff87f30212040c82e8011002e003c00a814f01de09bc1a383d506121fd282ec0ad05d661c4bc683ff0fe6040c08480d126ce032c00c8023004a028c13787490feb01fc17583110e9e1d443fa803120ba618c833905f05121a5c337848529aa1afa82ec7150d8a1c24a7986648feb1d4403f82eb062241548299863128641723f9c7f50ff61fcc92b97b8b0e33364201986eb0db0bacc3081af07e20f341fe840b068e053c0a9936701960064137986d2e7e61bc175840b2f1a0c448218efb2082618c4a18771209d61be5fb97ad2792087ac36c40b05d661841f883cd068e053c065801904de4d9c0e8973f207e410c820902d06b209e4631586185d60fc43458255068a004c007804530c25842c35c5df0ba21532c34cc3b016a2daac2ecbf708126172a88c4a52a215e36bc68c0f30cf2064c32c40724ae5d0ac31c3ff30c630ec5b58bd518fe0fbcb7e829506be2062c31c25d20c20a2c77f58618816103cc2f5825b04a3cf488b82832269617e0f781e50b6a06b2c2ecbf72f5a206492b973f043d616e463852ab0af13c4c2b58598d621e62c2bc0e50211615620097d4b0a7492c086555baab6073ac27c5f7309d5f4ebe98c7eb0a3035c084490f9232243ac27c12f0409613613e9116b08b063cae55835963633bc5c68cf1304704bcb1e581b802e00a40af5801881e107abcbc3cd083d5c162048305070e60ec3aa81692e0956b605b82029e13175c05e80aa85d70bcc1754ef987de5b7a20bc0f520590bae17582f7082e3be41bb8ce318da56b4aff9737308a021c7844ef9882e096c17b8ce305d60ff477c8c1930365d0a862c1731e493be6636825b19c6104c68f82712c1e57fc13797370d4e01e40728ef8882f431417b8ce305d631b420b84131a3e09741d78b37306a0ebc04c44178746105a862c2f705d65e5c2098d1f19c631b412e90c51e765f760458d36a18b31b417584131a3e097488b8397166e0ff4bee81d1218a0d74c1157dd98da0bac2098d1f04ba0f341fb834704960394bdb9040af2f0bdc67182eb07fa0f3460c841701c25d0c413882b105a1fe44ab8c6d2fba2cdc043980107165e5c79e8f4f304a1c7c3848f510f6a3d2ac00c75510d55f763fd82eb079a0fdcbee98010246052c5d6984b87de49d2c00c34b03de1e2469b982530015f763fd82eb07fa0f341fb807f020602b4afc8bad07de49d4b6f81231a7a0d1c1a586eb0ea25f72817d05f06ba40bac24c6c50f3d5dbe28887630e925dbaba3c0e12e8d3cd63af81791e69611e2829304b08b0ebc59b42eb85e60baac21d59322560d6c89d58418ba25c52c1fc5b50b1560f62328f94b0770c141c2583992961eca786cf071e1960de115807324b960ce1fb81550186083abfdc091123e010c1075745927e2534abb53f98baa08aa81cd357044d0bae1759039075a0e8c6368ce304b609bcaff8079044e30640708dad27f25cecba252cbaff63dda81cc2eb074660cc17583ad19c6347c12e83af166e021c79d9039183260dc0709040a07340e4a57806d0022004c96581a8b06f01ac0778011123960d60438f3ab0670bac1d68c6cb063) (q (ReplayFast.packedGroup 6 0x58de1cb90c6a6ff601cc368c191a3e1004a4f8d3d05d632c4afc814b26fe05a410e882710a249648ec96372ba94dfe0f2804126fe0252c03c2eb300e61b617a80a2b00f32c468f8c19300e2eb2c34c2eb1961618e6bd87a71aed618608684d90205617614f80bf2899616605c973109e222d43fe9664afbb5f746365855a96e132ac23c813105160e60cd95ca849f0554127834cb06b0c1c11f8cb1151e5dd4b248d3d2ac65752c18c6c530b160bead88366ab2357f42049590b03b0d1cb9f8254b03302d4bee9828b02b1d7c3df5809860a1d3c3a49720a65f1e949975807b0aa5c8abfec19b032a00aabfac4012e595fb6024804b06994b7e30292deafa73d1c79d827d1e715eee00780f2967b2cf4bfe8af88147028c17582f8af6b247c02080190195028e1d680a2ac9318241fc9648af5b23642b2579986ba071abadd25710b65d5e11082d502d2096c1c253058a0a05cc982575590260722ba1d72907f207dc304949f11da4dccbab9714955f104cc034aab95562abc01547318ea2181c398552bae7e54ac1a340a381465d0c17587c119c6499c65857438f8e028aaaac40924ae2534aaa573f868e1a2c1a5573388260e1a051c2eb01460be2b95c3f902aa0d34025820ead9f01ec0d4536fa6de1ecab34c3052e55584e1da97429a97165cc23473182b221aa1e0c39720610ed641683c085275ed442740a3876a028c14982b507f260043988d4b01460fe4c0082eb083e2f545fb83cd08165dac607864904ba0e5c13891169a97028c1fc841f1a96038405183f93002101c1da829505260ad439883cd08160d24ba18241104e20ac41483ed10a2217c43991d9055e5b3c05692a09a97028c1fc980105260ad41da873101460fe462480871a96107a8ecc0b90dba0aca6a5c3cd08160d2c66c812302e24c241cb87ad9052204c0e24731b0122c6a1dac2eb01460a4c15a8b0b191a0fe4c008be7080a0384bf6882b1052217c43983b5080a30ecbfa8ca7060a0d24b5f834a876b0bac05183f930020a4c15a8b0b05d632345f384052fda20b44ab882910e620ac42f80e101460fe4bd68c3b015a021cbfa96f7194e13ac18283492ed652dc333868109961c9465f86ef0942127c27c82dd0f7e4764900825f129d0ad6a8583cd2c010a4e14986d1014659a41fc9801076a0a5415a83ed0e625ed449f47318e721ecc2fa875118510ad605183f930021ce4b3482930da20ed417596130f5a0ad405697330172038414a84070d065cfc182840b260e20ac414885f0fc60b5412d838730761d5439881690ed61da46a586090dc2085c99f93609a97352c93d8d4cae7f038414a84072e86209c41583ed24b2217c3d982d50bea5f4a15ac0e1052a101c1f682b5109e495c10f47ad880e1ce457383ed2e861d44413975b16850ed6b3480a307f2600420382930da20bacb09873917ce2c2c07097ed104e20ac414925910be1f8cb9f80ad2e66330c2fa87b30f5a0ed416a82db04b61ed4baa8ca704ba30eabaac30508160e1cc1d876b02d249ec662573facd2028c1fc980105d6584cbd68b0aac975d541f0429381460fe4c0c80ad2cd26004c0a8293052a02e4bcc8c252e7e584443087e72c955e66c0c8293017259a414a80a3302a02b407083f9080e5e64182840b260e20ac3fc885f05aa0b6c12d86ef070e1dc439284eb2ffa042abccc0e12e8620ac41487f910be21ccb2596cf98f65fd4695564baffa5eecb254293814659a4c0a840730320bac05183f930025fb441488731056217c3fc882724b202b4b998cc30bea2f9c070873903ee30ec043810b09d65e64bfa8ca7060a0a4c16a96cf04b61bbc1c387710e490a4e27580ad05260ed41f087b30ba2178c25084cd197d5fd60b8825d072e5fd2bcccc3b0816329c12e9798b02b0bacb0983f930026052c0cc2eb0146584cb3483f930020bacc0a97ad052a60645ea80872e7e040cbf8d7f12c216066070930710561fe4bfe8102af5b101c5f38c3b01c25fb404397acb02b0bac585980995ce57b614a80e10df257b2bacc2951ecd584e1fc814b2bf258041e69612acd30bac05183f930025d64056973319de17d464680b919da02b41f68bf70e7203d4b9f9669055a1eccc01c93f2fd7495cbe1c4092e5959a630482172cd240fabacc0a32f861824bac8cecaf87312405183f930022fdc20492731636021c5fb973f2e5a5eb6aa28102aeb31d4467785f505d6323439c86dd2eb257529cad78f0569028e9ca80a317595e5e12d8386a72b028c1f88b8d05d62df4bcb840f272a107abcbc0a3171a101c1758b7d052a2d6cba1882b10be5842180c0890205028e0f882eb0622028c6718cb107de02d4b9180e506015b6e03981a281475b6c051574d852a0aba435c5ad24b5028ebcb83f101460bac3e3974d060a0d2cbb581230d8e1e643aa83ef24ea101c40c894d10d55d361f89797014607c41f797ad016a0a54b918819103e2154157824106920bec44083ff18c62cb4043974d30515eb61758b0b1876329c043839704ba5eb41f78819108e49d414681232f855eb61ff9808af2f0fc43e397972f595fa6308822eaf5b1f1c17597ad103a204c58d83f101460d2c091841f2b2a103c66c8bf7189205c4bd7c397010e0712b6dc2eb2f5e5b6abecc2952f735c8c40c97b590b65842bd7c3f101460bac3e39547083e) (ReplayFast.packedGroup 6 0x3bac74c4fb1a61639e2588b72aee7481c91384731f455cd63428444a397010cbb98096a32f465c8e58fed01f63d0a8e5c0fd01fe3b8a8dbc0712357011404a5197a08e3f2c0808efa856f0adc10e518f817202d45aa5187808a5eda7aec3372e691fd67ae918f230e09f414487f4a31f3d7414582810fe9461e7aa8283230d3d767ae918f04f20a143fa518fa36e09ec7be4f5da32e463c13f8f5ca31b46ac8c6827d05123db28c6cf5b050646328d5d1ab1f5e09ec8e5571f87ee0134028971eb1cb195428a583b80e601d4c1d58e3816e2dcabb1c3f903ee4a0cbb183e093b71014b2249c393b6574c4e158e18d364e3ac6fc4fb18dd56861ff95a0b1bb169404484fd0915636e1f68c86ae730064b9c555d8dba0fb4aae58d99602574c59858198036003c0b247478e8e6062c6bd4b72bca4de426558d585fa629ac69c18f04d60e2ac68d3792ab2083aae8d5d10649561e3039586907300cc41c58c18c0e0852c52d8a531821992c67c07303495b6ec6196dab09b613463658cd8c0e1532c65c0c30292083abddc0112f7563260eb822ab18f004400780f0b02f60d4c0b58c5808a0242c61c021003603bac60d33f004a03bab4cd5150d165a62c5fc4052ded56c620095b0b0e70394c39557187ce55c2c5ec24318d955c62fb9570b15b09bcb9b807903c94986304814931590b6693082d8b177064403581ecaef71844bbd58b98df24d2ac3fc3ab029657e4b00952b879a54aac23c04103c920060f8987f100208220e2c1c5308e0882c5bc25d2e6e44aac0ac40330292efe0968bbeaf270e4cbc958b58c224eaac59d5612bca4de49b595592d4962c612191148f5b1eb410e58af878a0852c56c0c5042162ae0c581e8a5234a44beb58a98ec61d9c37149418d5e2502bbcc5d72ef158f609a963cb14f0a541f287feb0e71be4c4b57d787d21ecabcbc39506510c5e008802102c50bee42887ff062e0ac216ac82710561ffc42f82fb2f2e0b52b96d7d72e5949d6c399274b14b008c00e80eeb147008400d80f2ac170e541b5557387fe55ca94cc3e730e24a64b0558a1afd62062193c2fd064d4d2e20198150ebe05e49a5589f9fe63fac26a8fec83031d0c2fa81352b6505f61ca8324800f0604003817cb10f49d49378123310d2efe09a8bbeb13b61c494795c6b137243c36f58998b6a1dac3cf5897892213c4272534782f24d1ac4ac30b071157ee0b4989090c757ec431589382723f6ab3cc0e32cf162462dd81e8895b17ec256588fa5320802c46c0f51f95622e3528664b1130f141c44f5388263d4a400c31d062a2004157587f87ca61fac43c73910d55d56baa881cb10b2174b08543b809250eac3ac3ef30e9620e2dd87a0b103216cb0e587f9032207c4408855077e0c4c157587d8112071a9a3c4030ebe4d2cabb412b825604dc3ee505dacc2062c82e96e887771a0412b42dd861a1d1c9a342d985ba0eec16c587b8aba1eeac3cc76b03264f9c979983eb0ef1b44265575b880a5d6ac3ac7fb24b249d4190926eac1704e4b05467d8cfa1d4ac39c32324dd61c61f385f702720812c36c04302b95c9e2009726a3cb0a248f254b980a652e2c34c81d10d20c92ad8c17b06d656c410e586180d603cac26cd1f07263402c1ac01300360242c0cc74d0cc904262fe83ef02125b9ac08c023002a0332c03d84d22695f7621784290a955f560978f0eaf5f5604c0880ceaf2b003c0af5073a0e6407407d8fa2ae0b0d2c0278348ab03006400780cea6ff009400b80caa60b102410e4b3d80825152175c409043d028e59e83a301464c149bf83f92f5e2cf4a85972905d661b40fc8a8f1516347c59b979518da3504c2c8d3d2b0218446a1875f0b2e3d3c3c08f44a6ff61b4bd782eb01464c1420a8d1f2f2a2eb4b82840326fe02d4b9180d7129a207c92e87f90c226184c0a8d42af5f0ebc59e550b882a542ab52c605099e17742a94b3d81462cf418293052faa0bacbd7983930da2cdcb52985918d95f56c3682eb175a5c8c40f87f9016a5ebcbca810d09ea34da175c2eb30da32c2bd7cb3d30da4c14175926d2cc2172c06b8cb124e631b4c0c8bacad4b2a3c54597431a792cf6b52986d16795d7ebda80912e57011c2655705af2a3dbc5d656a5b0da028c982841505d65a9493985cb24ba5c141fc979aae0b2a2c5478307306a5dd439c972aad4b0bac68f840301464c1420a965b1a861d7c6588bad26fe02d4b91894d103e1efc3fc97dd30c1542ebfd80ed00da089a98bd81d008a0d1a982d3170746542cc3680a3262e104418282eb2d4a3064051830508220fe40fb932f2e520bac98283f903ee028c20883052e0a09acbfd97951ac60b8a982c40908220c143e08b3715162a3cc048d4106925dac340975f0f421d543b58591260a350ab52cc1919625a9459b537f90324dfab52c409175a5c8c40c92572dea08746a181692d49542ec36931718322a2c54780a308220c14bd78bad03ee0fe4a85932f30115ebe20482eb19625f54b91579b829654acafc5317b0e2347c98b9871300e61ccc348c1907225ca459b8c6d2f2a35040b89309104e20a492c88132f5e073409185232e2a5754bcd5873875e4c5ac38c3ad262d61be40c9722967b61bc04c8b3d1e794dfeb918baca62f61b460c986d26fe347cc378b3718da05c40439316b0df347c59b839718d9))) (q (ReplayFast.packedGroup 6 0x56763b38584a61f4c3c23584771cfd4c3e74a84651d094906920846508de3a1a920ce9908f639fa91fd68b1d9d48de0e89358a44b1e943d1823908521a34332521b8ce2147c24e8438a3df3a74b458e94a3c33ae4b458ea8a39f3a6c74484671ae9470e336866b1d1d46a603791aaa2474ed4a0450f98c4e15c2879c68924b543ae0af960102c942fe3e383ad28fd42de1fa820ea0e3156434e8760a0371b2415686de9f8b0cec9bc4fc38d2e5b227bbd7d305120a0c87f4f37880e608498349ef825e5d54c2741678ff64964466816724dd21f6307840f045521ee01986730879092601d8679049120f603680430aa918f61ac839b10f620f447f863c907b21f443d892511fe65f2389c3d707a20e122c0c5812b1d1b3e31f874485434c3c9e0400d8d8e1dc4351877d0eee003400b800f002a20f4028804713de65b496993d11eee5c6c3898707054253cc36799210a8927be3bb877d3302003441e8051008e1dc43bf8053001e1a8c4f787211e6e0d347bb844f08be4adc0f5876b15d62bb48f0997709063f1418f8f649eef3ddc7e1921b08da48b27e1c4710906484a7bbcfb51f5a11a47d04f379e6e3ed40e08f229e6f070c0de90be93df448c13f82791ec920f6006800f0d461df43bb8721258e406c90991ef08ea486a006c7770efa003441e872113de3e4c7da84751f5927be4f7848308fa47e24f7d1ff08f248b241ec7770efa1dc43639981001a27bc22584490c0a20f47da9241243653f422f91cf21f209fc0db83590e2a3cdc2759985330646c4018929c907b1ddc3be9981001a27bc41e848303863cde363844b08921814cc0877f0ee21ddc3908715242648dccc2845f29fa660c87991c9329e441c13f929c907b1b1c22584490c0a66043b887771f8a3e84a7e845f1eee3cdc0dd806506b21c8438a8709330a3f0ccc1869b1eca0c7c13c839b107a503a4f7c9ef08d211c43908fac93df3ed4236998a801b1df43bb800d13de1c8480dd01b23fe1184916501b889e11a4cbf49ef801a1df43bb89ef23de486c23a872132fd27be351845a801b48fccc486c70892112ccc087710eee529ca2a94a101325edc8e19071244a406c02a806d035e43ac1ac800d2a8646a401b827925390036cc0835904661ddc80d86050d8e1dc43be86eb001a09e48d483bb0e42661a006c1af244a003412b91a9006e4a72006c1af0a2e0c441fb81532b3a42dc4f781110019662691f95070eee529c27a9212a35324f48d4523f8efa1ddccc48721245a1c2426a923eb3171c8491659898eee11a43909164b30f13342ee95b6b30b1b1c35184cd2b1e4b542498763267d660e15e94b68b5306e42ad85a8ae9f0af4ba759818eee1dfc89d533d8d424cf2cbfd1f908c6484acbec7450c7e537acbdd101222e09ec79e5979855a3d22cbbd21b08be4fa487c8359239d65d630284ceb2e717fc2a54f6184863d943d38f60b2e30fd4c605199b2565ae28c8d1911ebe3dfc13c8f70a3234664142827f232146668cc827b237165be302854aa3c3441c91b831f23c165b69b4876b27d15e5600d9794ab0b17f41f79584b2d70fc4c8e841eb2d36474b0059658bfe6592cb3c601276618bacb2c54b0baa18cacb1d4130c315dee207977ab2c305c420082b6a4b717fc2d5925ab0ef17f430b92a324dd4d362de934ca79323cc3fd92592dce5ab40569876843b612c9e4821cb2bf53049e496f4a68f0bf49a3559d860a0e84ace595d8d4a115acadc0e924c96566ae387432b99655e1f38204b2ab101cb78595384a2094c007864927a124c64988760ab5b17ecad642b587560ad2b6bc2892dad5a1e0189686a6e707dc9b9574188025d02ca8c3f530015eae0a097aaab17101cac5569b87f25a6ab84c5ff2e11569e01d95a6acdf0f9cb37594f8062441aa9ec2832a794c2e039930aab1b1024ac6541980c65062a4bc073292d4ad603d92b4b08307dc19d98411eb95efe1fc97852f7e0d3aca6d94d1a661684597594d8b4a167c599594b8806334a97dd2fb0c356526ca485a50b4231c2ca4caf50b3e2bc2ca3cf8908ee3ebaca2c3493287514c1a3594187da1ebac9fc3eb040d64f60c993e4b27755dc6024ab395662a742c98a98b27316d495b57df875e5f7a559c5990b3e2aca139c23b04e5532e09f94cab26f15043f959358a7e0d2a4edc0e113b564ce94795d2b26301e49b0592f82460792c96c07b256d64ae00c800f019564a63598664b24f01342245925a58a1612c91d92318e2164c63959238b3e166463e571fae3e111ac85d1fb1f12642c7d759218bba173c2a7591fadde1872c8ec3cd07860d22c8dc0b92ab964660108013019d645e08d815eb22b029c1f05913894a2a4a183c50f060d644604481ccacd307e4b34590faa260af42655909af0a49228fdd90923f6119c90a590db2123e24c85c4651f2d6426239847f23d1641e2f685eb1a71641634386eca65b4cb4a3b5903afda4d4aa65c5132995637e27e98deb2034b6c22292ff0d120d32c7fd8f7088d63f633f844ab1f763ec599859b1a7d63ee2d08593166963e695187aeae3f014cb8f58f787f20554026820eb1eb057cc0e58f38f0e0d3ac78c3af03dd63be1fc97bf06960d2411c9784b1db182426358eb816e2d22a3ac449002a1992183c30728e9532e18394caad0b1924b425807b00e4402077c011001e) (q (ReplayFast.packedGroup 6 0x39b222cc00b054252e402283bb235601ac036806f08b2119471344598bb20f4c1ec8e891cae36d46f69241277a478473542a1a35601ac00582a108b25ad449187092d7a11846dc84df1d5d5af66da84df1d195ad640392da92474c3c49144598542002c22c86810d1a4c3c74d445980160ee415080450bc6174412a82bd099a4b6c22c930f1d361df4384878f1d463a7c3da8ea4abef3a549d1cdb709b23a7a6dfc4d51b7d0a8604c800b05424e8ca0ac7211d354e8e8d5806d001637c40378e5900d636dc2ec83d307b2478473681e327454786117839105020d641c280e317910a868d581af062201b403791e108de1194afb83912d6a0a841e583d91bea50546f656b587960f6472e8e57282b077ca0a42a186b20a0415055f787960f649d181e303be39aca0ad3a506954e8e00585d10bbe4904cbe951301365ad28f0d1ab00d61c843878dbb09be3b124a1cdfb09be36a2496ce9b12473a242308eaa8c8b12042348e9a8c873a6475b846b23c1116622c86431d321184754464388ea118c74a44599cfe3a142348e868017002c8db86428017116462f842b0f4a178c1ef85d90ba208e43228e890d1a52e496d95133252250472f8ec92d7a201c761800b0ce23b1c29f89231d6d201e2f185d12d7a660c266400b8c8a317c22c8e890bb210ac11c85d10f4a178c1ef868d12823b24c948e5f2a264b6ca5c800b1d6e248c4038ec692470c44a91833d1bb639cc0df8942900f0c442ef873927f60cec73980891285002e3228c5f08b23a2434689351b3a00b491286ab1d8a5b0476186c9047264a472f82330bb210ac2e887a50bc60f7c4a08ec92a26145c34794b906225d5429f8ddb1d8e1c9c3a28923125a1f3c40380890015191622c8485090e1914493828b0506246c95e8e56923710ac3d285e307be17642e8823900a652dc34694b9244a4b6ca8982a53252250418886ab0932145ccc48e551cce398ca8a93df1cca246c39395f69bf301f497c492788561e942f183df0bb2174411c8927296e1a34a5c922525b6544c152992912820c4434786ab0932145ca0a8df91d763b5429f8ed30e4e1d1449188ff27464b5c6fd4df9a44a1a3c35d92db093252dc152890d1216245c47f93df1bf25af47564df98bb210ac11c85d10f4a178c1ef868d12825b048bc8eb927464b5c6fc5415b312398c364989b2515249e74389271d1e661472b93e900fa4da41a992f90aae15d47468e910d225052cc2c69700b61aec48588ff281e0d4c96b99851bda0d9474849278856113c3d287a304721a2c3c699290cca66447358e570d1e662a322c4590cd2191474288e38e363a2a322d4b92a261d44ccb464388b2317c6ba8d6d2972544c321866b0ea235ea321c4591ada544c28b92db093252e418894b7054a317c6ba88e30c861914cd98d71090235cc29f8d7b0e8a249c48c86df336d66ce471864508b235b491282390d1a64a46b495130a2e1a3ca5c831118be35d4cd9891b122e24a448686bb05021d146b5833d1af5238e11c84591ada1a34c948d69046648943558d790bb210ac2e887a50bc60f7c4a08d7d0d1e52e4188951300a6317c6ba99bb1ae25b04cd98d7712362464364887f11c61c9c6bd95232a2a35ac29f8d5d05020d6c1cd81c11ae566ee11995130a2e489434794b9062212046b9853f1af61c9c3a289230f9e1b24cdbd6bd1aed66ce91286ab1af24b6c24c94b7054a5b049ef8d7688b3116423f8239336611dc8db87a30f4a10ac33286ab1af217642e885e307be25046be99b71ae166e638d8d76b36f1ed4cdac7231afd66ce22c847708f611fc21883d307b21a2ccd98d7132423ac40228071012e11749f681e31be6375c6ca8e6f272e396acd9c68b0d0e1924336842107a60f641a894cf00aa01ec03e80711abe35a46b98d771af6356c34b870f1af21b2416999b11afa1e041c29984b36308cc39383650c8e535e422826888b3317c22c91b71ae9317e11c86813115116623e84791d563adc22c87811d921c3c76287230f6a3b2a22cd2d71ce60f4c1ec8df7036e365472f838504fe0d64cc28ec90d3e116413f8aed128616ec1888c5f29ae1d0c76359858f461abccc24d95a7d236549b459af80b206dca8d59ada52a51c2cd5c033290d64a63d287a3085664a2cd4c6f919c115e62bc99a0b34f1b4c0028900b26b544c2a09934b34b5a9ccd1d295333166863d186b107061db2a8cc04f2a31667ea3e9712b33b1194a38599b9ae212046b959998cda11fc9e559978cd219ac76796c11d61622e3d287a30856622accac4993327012c15e9352b3231e942f183df0bb217447488e7f08562502a8eced32a3a377acc7c7230f41663629f9512b31724549e7567d805a19a4b3e538f894a10ea22cc00f009e376c22c938eb313396c72b96c11cc1253e02d894eaa3711fca8d598780b610ac3d287a30472489433286670d16661ccc5998d0eda15d4cc4598da98637facc4c69700b6530c35f8ded1bfa37d4cc4890cb317661c3d18df71d923a2476381b70eda00cc04785750fda3adccc4d2ad2e25661e3d199871d923a243b6847d0aea3adacc3c7a3090e11fc7488e87330b15d43b6598188e611fc73f597f9d6e11cc6b95921b2423a1c23b8ea8b2fb39c42378e6cb2ef1624a28592188f6120474258219c4a120470f57558d1a4f0ab64c66b0d75) (ReplayFast.packedGroup 6 0x3dc0ed800b11c635b41418e570e1e1c6c7468e8b2d9a242c98e93d328123a449628dec91c7238c34a81db0b2203dc3d189431bfe1a2ca918e67867a61ac3a94dff8e36076c34a80f71bfe3b3cb6a8d769bff076c07b86951bfe399c9e78d7a9ccf1e9cb6a99b49bff076c3878dff1c4b618ccda4dff801637fc76996cd121a4ab4b3e84df1b4654346e04dff8d2a5b524a1cd6b0e365aec4a196d51cf1250e2c8800b0bc617443459523296a61ac6e884cf12863632471c6950e42076c2c880f70016178c2e8828b050235b46b499b90e36238c3459523296a61ac6ae84cf1ab2250e29084a51a89238e6b683910b2235ec28f8e251abe1b7e962879c81ef1c8400580450dbe1a2ca91809b04aa389c07b866d128637441408dcf0e36469c15e8ddd1bbe360cb6680392a2103de005872103b6011436f809b1c4e1a5473588e30502395c8d394231d1a5b34485931d2812137c6f680f71b69250e005872103b6389c34a943e90db07042ac886d0fad1b7e39086df1c4d228603681d131891b7e0ed85910bbe17442a5804500161a548e188a11d1e250ca048dfd295e22840ed800b0d2a16442ef85d10a96470c7478943281237f40228e7905023994962871b234e3b3ca1186df1da5250e005889f11464ab448983751bc2626c73c82811cca1c6c8d38ecf2d9a3b4a450d1c30d2a076c00591231142076c8e185910bbe17442a589431b5338241408e0c92871a5402281db0016250c6d4989b287a371a6d4c045295d250ea578dec9143076c8e186950b22177c2e8854b0016250c6d49409114223a46ff851f0a463a446e9872720e20d4c1ae980d1cd61924a7f4dff8ab6176422785910bbe16140058d489b53176422781db0b22177c2e8854b2386250c2c28045001636a4a578dff1bda156428f8d489b53076c2c891c312861c843ce46dfa386011400583cb07b25b3426f86c9121a245c6d481d10696095c1288649054a0af49ff86df1b0212946da4da987a60f641c48da905ca5cda4a1c69503b6002c35892c51cce50248d393ff1285399e34a800b276938960dd94b083b7076c71248d5921a242c48992ad263a1fbc46a41db8f5250440ed800b333a669c3bc8e7b05160a046be91a91ccd669e3e38c64b33b1ea4a08800b07960f4c20f8e0d18ca0a2c1408d632352382246ac69500664f2ccd796930876141424885f311a9666602e802f331706f4047598191fe1e943d189ff0cca1ac43548e571d1a1be4a9f51e18bc617642e885df0e364782a08c1db1c6e1e040ed87211d6e3afc34a87751d7a3a1c75b800b330250446ec8d73001617442ef9523067655642a58ebd33120a0c72e82f3282d66266388743189d5046743800b0ba2177c022809b0a963af4cc094111bb166063369988b1370114a08c33b03ba48dec1a816285433b2c3d3871b1d85076e15092371c261e34390941103b6626c28b9519330238c2cc2c00b0d7166062928dcab137626c33687212822076ca70878d0d3a108c00585d10bbe6604a7f8553330a35ec6ae9989913251c2cc0c66d001619243438083330235ec7678e6527964a54b5859818cda1c9c35c890d255a666421e8439334e35dac4dc7212822076ca70878d0d3a108c00585d10bbe3b1c6ba86770e4e626c4489981330a154ca7f86490d0e020c7618e5f04661f3c3648ec50e161e9c765598598e2021c59c59818a2e1494a8c8ddab13719dc00594712796376c28b9518a823389c005869d0cda1ae4485931d120a379a91bc69d0e42002c75b8e870cda48dc6fa93b5120948de74387211d6e0a8491b8d73006619b40059411313610ec38d870f255a3ae475d890d2d9950462ec844f0eaa177c2c2869d282231cc485875f11fe4f0462d83791cb9626e2f185d90ba2177c1418e5d01061c6c32491e19d7252d48f042a18eaa1c8415087230f3d0a8615087a8ad831d644804e7d89b622223d4c7211c4d0a86b6087a90cda1a740058e7d05161ae4485931d120a6614391870f054235fa73ec7231cfa1ed43878e768f53626c3da8e3d0d3a002ca08890b263a2414c4d87b5330a13ac21187170c5a66043d45985a9c2379a3d4c00b282224343368d511aee1ea43c28d7ab3031a74a08890b263a243433684232d261d5c37889010f8e27cac4dd89b33021c2c71659818e1e3b5ac4dc00b07960f4c3e0841f18c95d563e18c6cad831c8c74987b514171c3c74647a98d921c9c4808235046e282c3db87a8a46f0114743866d0d3a002c2e885df0136152c75e86b9121a242c956931d333a24146ec8df5067648daa7fc04f29fd5aee73a828b1aed5aae0ef80988f531ea43d596ab0c2d4f3e1418e64a78f09fc9e751e1894a3662760ce931d824f1c76e49239c5a137c6d642a18f6a35e2005c2a123c24b6c00589232d7611b42338e84ad7735c42308d6c92471c84491400b8542478496d800b124635bc73f84790e423a528f0c9232d7652e4a8982a1001647849fa8e191ac611c471256bbad76248ab5ece191ac6119c70956bba652178c2e8871b2e9e133a994c5e30ba2132416384c6a3c30f2c2e883d90bbe1d44b5d854e9247248c7134df1b30235bc2328d6c9247002c1508e1908e6358a22cd3291ae211cc74a42a1801601148d582a1077652e422c8e9b24820264037806d1be239640358db70bb20f4c1ec81e323c2))))) (q (q (q (ReplayFast.packedGroup 6 0x3ab207bc2ed1d0a017474a8c5f1d5619b400583df1d5e03dcb6643df85da017474a8c5f1d560f7c73788971d0a19b400580f70c750f7e02e8e9518be3aac1ef8eb105da0a947428d53001618fc72d93e900fa0d4c1bd8eb30f564dc475747ab8d261c9c33684210d925b34486890b0f6e245c9568901125e4f7c11a8005046e1d8424d84a30f5620ec21e463f80ba3a541768e8518be3aac336800b0c7e03de48692ad0fae03da31fc6970d710f7e02e8e9518be3aac215800b0f4a178c3d183df0bb2174411c868b2a4664a44a0863f0d531e34733463f9d66396c1e983d91cde0e1c140931a85db3a1402e8e9518be3aac336932900160f2c1ec823905da365c3ed8ead0fae4ab4486863f1d621a2ca9196772ac264a498b8e5b2d6235c231fce850cda1f5c956890d08421ce431f8e6f2d9a3abc354889785160a046b891a71cb51f6e3d299048c7f3a1433687d7255a24343d38eb50ef63acc34986b885db017474a8c5f1d563a14005804b26f20954188868b1d620bb419d863f1bad0bb602e8e9518be3aac02582550d163ac41638ead1d0a19b4210932900160bb4354c6a90f4e3ad43ed87791d651f6eb1287270d26242c3d4c7a9186a278c36987ce8f531b5436e8a010f9d1aa67588e850ba2177c754854b0a3e31dc36e8c368c7f19b4a3887db255a18fca4042ed809609549bc83cb07b239bcb9f828b1ae2238c6c640f7857a365a02ec05d01ee387a034c4df1b71019e95487d680bb0bb4384806705da017407b93290f4a244403484d70d52664c6c58283230e3562354c3dd07a636c46c08281057a36cc9bc984101a101a66ce804b057a4d4c26b8dba80cf0bb4033805d00161e9426b88970e1a24443d48ec31d9636ec72f86730fae0ba40348891263a4cf42ab86ff0d523b2448293bf1bee3adc4a1878d0f4e3b1a4a1ce5f07a60f64739838704fe35d40ec98168f53019c00587a892230b9c450c6ad0dfd225e07b886da6520a823d4c69529050bb626a8e2c80cf03dc742806705da1c2474442a18f4a0a82176c0f71d0a01742ec83d309aa135c7468db505da395c14082831cd635b4022891d31925ada0edc6ff1d19017607b805d26521e940ed82a11d15076e07b805d1d0a4ca40058c6f0dba128461982bd1b21019e26a8e8c80bb03dc994800b03b624443d4868103b619cc033803d024603dc005889710da145cc35843d0f1a224444d8e6f263a1fc402e8d71008a11743be8df3120a3aca02ec05d331521b63d187530f121dc43c583111d523acc737852110d9225e09185d10bbe154c4a18eb08f53076c033803d024603dc994800b0ba2177c3d4868b0aa6225c34a88a12efa3ac2450d487252a4bd244bceab1d8e12742928c768f53076c033803d01ee4ca400594b50f52244475547a98ce61a5435e890d255a521c3eb8d9683b703dc99487a503b63ab4150c6870f51076e0338123001608e40ed986b05421a2c44b88a10a4231c2450c7a50f463adc36289ff0cc9225e2f185d90ba2177c34a94432d3e3ae41638d988543019c09181db30d6002c63885210a4a3af20edc06701ee4ca400581db112e22841508ddb0a4a31c2150c12307961744056849f042e31dc5b28525027204bc7638c5115e60ebc15048a180ce03dc994889700165a7cb5399ad1bb5225e3458789112e5a7c45094b51b3d22863d287a8912f1e9476187a9857e1bb20edc0f72652002c637800b09de16dc63a406781ee4ca400588a100ce127c63740679142076c3d480f72652002c488806729fe0cec3439559057a367a033d5231bb6225c6e3851700ce36146bb99a51d85361600582c71ab236146ce4ddb9d9e0b1c6d14dc78cda19dc7634897912e002c488c49d18dd22860ed80f72652002cb5f8ead114224446cb4d8d857a4e026c2d9a328091ea60ed804f01ee4ca400587a91b0a365c63784a528163ab26c2c0f7058e2444756494398e2147c3d38ea90f1e3ad2488c0f72652002c15e8c6f0dba30ca471c14b01a122862528c6e8faf00e49c747a98f52127424f87d7112f1a04a5a8d9f0e0213546d047d7893e12740058c71086e1f5c6ce853d2d4d019e005883d00ce1f5e1638e2a80cf36346ce8d8500ce530c26a87d71b160bb46d047d789ae36023d4c0f70d474ca40058c6e854339e450287a50f460f4c1ec82390d02199435386a3070e399476c835b18b9076e07b93290016375c637849d093e37741638d8281ef002c0ed80f70f521a5415095231c2619b49889443121623fc98e94091b8e1f5c6f192c51b9e01a41338265267a0d4c16585570ae61be46ef47d78b22113c2ec85df0eaa15642d4c58518e50a863d4869501ee076c2c8800b0f4617442ef82390a96470c2d48e8f0d7e242c488931d10fe50246f682a10a46374c4508d6d33124f4cb49831106763a442ab85971cd666041cd8649274d0a862c885df0ba2152c15045a98f5203dc0ed836f0d2a002c2d4851f0a4235ec6f088a1262237f4485931d281116a60ed85910bbe17442a580f70543002c63840f783b61644390800b0f4603dc4718e891aea0174150868b2a4661ac6ed875325a206fc290833d03d61f5c7398ec904fe4b1472f42a18e42238c74480f71aea00cc0ed800b1d8e147cb898891112e226c98e92cf0fe24f4c2d48ec91bee4b1472f96891ce61dec15048e38d2a) (q (ReplayFast.packedGroup 6 0x55dc531490f885a10a4b3384c90da202b4471d7bd2d59235628f85212f3d226621491488fe710b4214842f0c0a152c3f984c90e721b440568108912f49643fd842924de612c39c81230a46154454c4895885610a4241847123cd21b699f80f2907711fc33688d486ef4fdc23b889886e70ddc1b94807826a04b45b347db98a62d7c0978aea8f6f01bc9fe47a980b21ea23d5c8ff263a51aca0747a9806206dc142808e8d6b1494a38832112651ace30193450d53183c31946a38e4646c2320c6730fad015e02b916722b211ac8a6463f8c7e43242ae91548c7f156c2ac90ce889b135c827437b875207a202ec5bb0aa1015e02b915b08de452a02bc48108d2453a005c03f0879001602e8e1f00160014a5c87512a25002e002800b00ae1a34a7f85d10bbe153ca8940f7a81237aa02bc00b0e42663a005c00529720f2c1ec993500ba0014912868f2972002c19e844d06f63ac433586b906f6017400294b9067a3ac4226922500ae1ac4759866b0e4e0c4448689250e8a145c07b437b800a015c3d284290f461a3499994b9067a014cb46879306f63b3476b87a71da50dee00292db0932014cb46844d244a015c358868f296e0a94005863f22f219a41bd463f80160014a5c833d00a65a343c992db09321134a5b82a50f6a3b74768866b0f551136002922500ae1a9c7134057800a52e419e80570f2611349de8d7f33721e9c6bd444d800a52e419e87810f2a389c1c8859100ba4894218844d0d6a665c493828312351136387805688730e8c97642ed89ae36fa150d7912b15076ea7f93fa81ef201c22640679d361354762405d89d6015eb5a80058c7e4af402e863f18be001402b84eb265203fc0808dbb3326367202ec05d000a015c275932900161e9433480671cae0a0cb58863b12160b2c47f80f709423644a5a99930c9236d4a5f81da81ef015c27586a280cf015c02e8005001666ac956890d2d6203dc1458e550d524edc34880671cc503de005800500ba015ca3e99aa80bb03dc02b805d1d16127c6cf800509d64ca407f99931b79017631f8c5f000a015c2759329001631bc1508ec305064af47304005800a017462f8d6f2a860a9473f868100ae13ac994800b054252d474e8d930ce612743eb889512324f7c3848e9e800b017470c805709d64ca400291b7054235da07bc05709d621b2002d1b70009019e732870d0f4e39a2002c0670856015c275932900161e943d182391aea35e46b686690d56108424e86650d1635ec1768d5901ee4edc486890b255a24bca43921b28e210e40028d731aba5c7432086b31ad20af49bc833b1ad60a043d446b38d564fa403e8353256e155c2ba87611af903de07b8d7485db19a49fb92ad121a1ae407bc6971bf235a2033c0570016019c6ba8d6d0d2203dc6ac82ed27ed03de02b84eb2652664c26c8d5a80cf03dc03342eda55a0bb2033c067008a095415e804504aa0a94334805700161acc6c884a10f575b3448793de8d67011412a82a50d2219a402b800b093a0dee9ef891705db24349db4067808a015c364800b1d1219cc24e80f704aa52d415280671b3903de03894ce80af015c07b805d282a015c62f8e2680af03dc02b8a0b00ae03dc176837a87bf01b42aa437b80ba0dec1ef870f1af10f7ea1b8e2c85db015c07b82ed00ba0dee3878e9e85db015c07b82ed00160f7c354870f1da600cc210866906f6398c11986970506016cb5896d5121a242c75d92ad11fe1e04b61940f1daa1b4ca2b437ba7d20d4c1bd8ed50d261c9c35c890b125e1d842ab93688c770a0c02d8fc287bf015c07b82ed0cd20f7c38786b700160f4c1ec8e77051618ec8928d95070a37ec7318c5b06ba661a1efc05701ee1c3c73b828b08560f7a31dc6b30d5e398c4a78ed487bf3aec00587a50f4608e41ef868b2a4619946ef868f28490f7e75d999f1da5015e07b87ab0c7e18ec34882ed0cd2002c3db87db255a20ec02b85911c1a0a2c49380332d861b7461982f718c9015e176866900ba002c11c889705161af4485891311fe1fbc02b8e8f0d1664a4cc893c71cad015e334800b00661f5cb6180571d7a1a2c8f04057801600ccb6184990516070c44796892a36015c1ef8da3332637021efc2390d16548c1ef48979cd639c473c888f2a46374241dc0f70f5620ec39c86b7331d20ee07b82ed0c7e1eac348863b0f6e1f6c95686c90cd2002c2c88e0d0516249c4fc89fd2e3a21ea3edc6910cd2002ca4047b785da19a400594811ada0bb433486d100164ab43eb8d59296a1a2c71247ab8c7e18ec34882ed0cd2002c3d5890d12164ab447f86a9257a1edc6b68d7b0fae51c46ac87db1ab91ede35492ad05da19a400587b7297e395c73287d728e2362c6e787db857a3f123dbc2ed0dde4ab441d86a90cd2002c3ed889704660a0c3db9476912f395c6d887d700ee4d5c6c5483b8cd2002c1ee83d305960bbca3b8e570fae00cc6c599952d851f6e3348e650fb60b2ca3b46a98f461a2ca9186a88fb73a3c6e087d700ee4d5c6d147b785964ab434886c90e721edc3c0877b0f4e3b023dbd2ad0cd21edc39389fd12011ede7488dc30fae01dc9ab8da48f570bb433499848c7f017470c463b80ba46dc02286ef00160f742ec83d323525edc04a8e591b6e0bbc03682d3045e038c5f743dfb252373a176c71b1c5503de99480f70542) (ReplayFast.packedGroup 6 0x2a844c3812d0fe52ade5508987156e04d43f94da5885210bcc664d9d87e236726d1d12f1e7a11cc89a4d9f88ce3d1a550ca8f13ae2a843e383b10cae193c00f801705ea0bdc5158a1125a6025412a808b0fea1e2438a996923223d8452c4d9d860a0e7c1a54d97860a0e7c20583849b2b103caf54ab3a54a187a552c9ab152602ec510497d954a04bc4be49b588524524014801702be00e44da8525212d298e7a8827b2255275e31489d714dd292e275861c946b625c957881893af0ec4525831115d618a4327842b0cc22a8451a970f15321d4c3a1913722da2accc9e970d14c6275c3e1928d2df624fcae34a3595d618a455085ef0762292c188864f002e26ac01c87c1146a0fcc12c8657003e005c17a89ff012a4b4c6c84a35b00251fc4eb82f7146a03a46cb8a2094972bac3148aa114de292c2f783f11b2a26ac85f82f7146a28840728d9789ee493a6cac62914de292c1f883b10c9e052cafc87c72c060f34a5a83469b23609ccbd4d8f81c262fa6c6c8f324b2571a6c5c4fb0c3936160b481b1045e035c0824d81894a14941044d7fa5e2185a575caeb0f8a1c8431b4d538bb618ca513c279144d31be24884f12b192bae5758c5f8c5229ba629c0e51f952d9e3a987a095e71244c8d4aeb8c52195c327801f002e009417a82f713fe28d496980f304aa0394ba84aab8c1a161a54ec40f2a51289e1ad89f0940306342c349fd8c1e278e3018632929f1054b2d494194ee10cc53f49338b964922314c017003e02543144925a82614a244bd1fb08e2121c23e91ea912b118c2378f8a8c5310a4314889708e2118c44a846f0e423e2a48dc47b1f31225e3148895112e10ac214848708fa1c848f54897885610a431488951f0a11ec3908f988c5318a444b842908561c848fd4899a28245342338f44912f10ac214990d1f5e1c84314c42b085218a47c48f9708c23e8a314c42b085218a4236847923d118a6215842923e2119c90346258b6a4e2224ec49d0072189430189aa8c4b18943e291650856455c3148039093a188c216842f0bce183c4eb84d709aa5642359c6012ccd18a63e28e3c8c4b00e424e8623135613fc549979d1442494431287231c79189624e86031282007c216842f0c4a179c359860f20a2038c4eb462383ee26aa24ec42b0852188a01cc42b0852127401c8623912e18a43118e231c2e11844924629885638642328461144e389a311c899112e10b421786251236188c31485e6923710ac5008a2700ad1896216842f0c4a18ac2f34899912e10ac8ab89e308c624948b84897913210ac2148e13229244f47088469112e450201cc49d0856007c00b842913fa289c01c913d228611cc04a8f3e88bb007c00b8092807312744fe8a27003e2a74233846308ca459c7a38aeb226a00e405696e727da1fec411908f11e6252c30f926f06421fca01cc49d153a11944fe8a2722b6118c8b384671e8e2bac89a91770052007c00b80251fe200e457993ed08ba024c84790cd035e044448d88f30c3e1fcc555989d129e2ada48dc91b30ea24cc92c891b24de19dc21f4af3894a1c5c8b94aeb803e005c0f18092953b127421589fd144e453c23f8f41003e005c04a4a278856289c8a5871d22ad289e513801f002e119c54e80951ea12a7651384630f1e1c748ac4a278852452438e913e93fb1274215842913c627f43c78a01227a11a48a04a0188ea11848a649fd885610a44fe913d08d6450a4fec46108ee453a4f1c42b085245242309156912b2254215842913c527e623f983c93c7278c7c284691f0d278e23a84631f29225623e8894929f181432e86570c9e10b43308429129e133c39c97670dd6289a4a7c42d085210bc3028553099e048c368894f30952356c999674846f235477c4235846a08dc3ff492787e242fa492c9251c3a387c44b91648a3b147444448d5816e559a44cc8d5113210a4312862b1c26384493e490f8246612a46ac429227d225e314862324f91fce0518a58893b243c550849d0bfa235454c8927112e23cc30e84eb0fe613bc549494fa51e5ab2493c49d085245044a788f30ff6496449396e72d5a1814c89494f921e366c55048d5921e2a8424e85fd085223548a0931f12371fec92c984b0a4a49ba46ac42911aa45243e38a6e921f246c549860109fe243a4a1c73902465e7a48dc49d07de07fc00b8429004a126405b96df019a208c4a5926f0e72246c54c87c520262354813491b885210bccb9449d87de07fc00b8429004a164448d8a93019a02dcb6f87fb104623cc4a58d9b2d5a2a8424e862d0c52188c6c7892f9b1249f224ec4292026369c24e89412045249e214842f0ff64964c25926f02461ce42a949258c5a38ec4a0491b8bfa2494275891b125e2504550861b30ee249c47986050ff62a64292984a928318b431086271c7a49f2497c4eb0ba6249c550862d1c75249e2fe8429085e186cc3b88f30e721fecc2581230a4a154c54c491b923624962fe8429121e180455093c90c35246e48d8aa10c5a226248dc4eb07de10a430f987711e223cc39c92570ff64964c2596e72d5a048c05686d12d4a2a64c4e984f149625dc2da83af153a246c4eb972714c60c141a583f114dd246e1f784eb0c3e23cc3fd98770e72612c091842924b25ab436896e7015a5a9454c984f12ee16d454e842d099e172c478894d24da))) (q (ReplayFast.packedGroup 6 0x5c00f80930c121f1c07c83f50c9e00a401289c305ea258c139825513fe1fd41d68163249127fe6ed89fe93871c8435949658f8e034c12c80f90bde198435984eb002e009406789651386298e30e8a21afd623c24b2c3f50052005c6ca8163216d244604396f681f31f1c07c465da59609ec14491d2823b298c88a40f98c0e4a7c0fb80f924fa1984069865d003e009417a82a312220fd40fb840f0c22654481c811d07c1258e4b1926712c9282614582871ec927c63e399508cc3288400b864f04aa1acc4f880d72cc2195c00f93d12e1a0ec433049f1802e193c12a8a2105ea36ea330c657003e005c330876d1412440488989f1144f0254c134a098cae19843b6842b144e455489c912904f2282422889fe944f007c00b89f1144e371604a997a944f289c1438721224136eeb8686570052007c00b8661004a09cc0799661208240fc3b6904f144e0ec48214a218f8e0bd4069891184b21f0c32b865d0cc2193cc528911085645fc8ab84df20a126ae0f984092c251c4692c87b12d5a0fb44c846b3944226ac35980170852009406584cb1b6a034c12c801f002e13f404a87109b6b034c552c7c304b1288606982590f861acc51089aa95271f843d84a21885a10a4c7683f50c1218a40698259003e49249f684f30e2310ac2148dbb0e2238724d5c0d304b21acc216842914421f0c2f783ed007226acc7686d10f6225244f3c8cd124717bc376c4f70c391ace069825909ee10ac00f801708521acc376920b23ea02547d3846712451bb638a865d0c9e1bb4359842b0852482c8fa922f08ca248e5498a21002e009406793648d67248c00f80170d6602546dd4923802e193c12a9107003e0254069825913ce1f0c17a871f25de3eb413d91c890db248c70c422d880e1be4072958281f308b407c46b395261b7451040f9885603e406982590d661c8c3e18ea48d6703e406982590d661c8c3e18dc48d67137c4888e2c81f3244421580f91d5e3a54034822d8cba193c32b8661004a08b207cc65d0c9e195c330802501f208b617a886c81f324441768db481a71f2435980d3081e007c01282f50459034e57586b30b7a117430186270c02007c00b802505ee0bd406980f9232d24be23584851f091ace5758e170c421acc012801709fe033417b84eb0b7a11744978da51549385e70b8df19be22444215914b208a389626c91529c2f5bcc00f802501e137c64888df109ae13548264df1a08e244426f915e9b6b244421595f69b4b10ac21496bd1b4a49f2554caeb0052005c2de85b702bd27c6504875f13e11ace17b8aeb03ee2aa493e86212a9e005c01280cf0d66197417a82a3003e0fd49248029085a502cb0b82731b6a106400f8017012a1fd44ff84f51b7536d600b81f715d600a4aec81e1065e16dc0b14aa9aa9e005c01285d905ee18d427f80ce9223197432b8df11222096455486031b6a385c71287c10c6938963868e1712220964554860303ee36d493e842b08523a4c7528eb508c229ba70bc91104b22aa430181f71b6a49f470b8e2514dd39663e286349caf127412c4db59cae244412c860d1c2e00a400f860f034a2bac3108aa9085610a42db8a6f13a625c46e0817321c2439c23b89411b6a43a272bc91104b218345434e558bea141409a99589c4b10ac00f801708521c1c0498dd69c47104c1154aa99552244412c84ff0e0a1aca6fdc5b715d52aa66fd891104b2005c0128a77134e033405b892f09f229ba502d40724f525f6c0d842b135e2aa4549897d08a242224f3ca050dba279a70bc91104b238462de8aea925f2bac7f686270c42361c49749118bde24446fd87c30dde13dc97e861d1c4629dc70b88f11c223d4c95780d7312d388e97e840913a525064a08a6e9c3b47e490984671f59385e2018a5e9c231bbc47888f3129a4abc3de87b9077a29dc54384912dba13826ffc40325f924463e189109bf7197432b8df185ea1bfa6edc42b085202247c98df11f412446387870d1bf61c1421484cb09321974327842b23f248d490986730e1248cc6ed86951bfe4a5c48894b52d5e47226ffc03f296a441a6fdc42d085213ac38298ed0f8600e427989aa9bef1e9c7904df38bde1ec41f68a1c9be311947dd4ddf885a10a4cba4ddb885610a48fc921308ca48ca6d2c42b085236926ebcdf1239d373e40d821e9b8f181cbee4dc3860a60726e0ca8708a229ba6ddc42b085236ecb2084651b7f11cc7c34dbd885610a48a5913f08ce3d0a6ddc42b0852479c4fc92089b6b10b421487070e0263b26d8d4930c313696b4e8d60954300e44d34a8f8be2493a52cc27b220d28f6302855294571014caf4a118826062ca784a018ea216ecb9249d7829a16ec6d2442f885610bc2da8611140126eec3895a90a55261e04681ce8fe73d0479f84651e8d13263a1909284b30964547430f899e1c6c26442598fe6275c52c8a3d13760fd40fb865d0c9e00a400f80170cc2009417a82f7083a10641518a2b04b228441218e0507c20c3caa389870122021c79c49d78fe62964550864f0052007c00b802505ea0bdc1398a2b04b22844121910121060e64c13898703be275a6d3c6d1099d28f617b8a2b016a0bd451e82950bfa1fcc52c83e71542082440f8855055e090c50847f386221fca55bc3f10f8e3652550caa11b4e181c55b4da78246518c5474aa19376) (q (ReplayFast.packedGroup 6 0x141ee83cb07b236a4263896300d2193c4be8387138635946b98d7b08f635b434494530e2e24d41a38d5d1aee356416489b4938700141ee85e3079617642e883d90bbe121c23f8e4b1d7a3a1c34494530e2e24d41a38dd91d720b246cc89b5863a0ab4616497d9ce2121c6b5464f9ad2121c72e4387800a0f641e58739069236a41e983871aca35cc18f846f0c9e35bc22f83851abe0d646254387800a0f641e58739069236a424384731c963a6401886cb29ea0e1c418845f11fe4f846fa49638de60004403cda9334e38f2263ce3d0e461bccc108e3d00021bcc39187190bb217443188da918ea36a42f185d11c3e258cc6f883d100e131a4b1cde71c12383432d8e2a900f011cbd180988de738f438f8e268d9739c418f8ebc8caf383418f8e308c8b3a8418f8e6c870f0f641e983871ce239743228ebe8c9f35f40028d651ad60f4c1ec8d69070e191613c968286c700141b18e451c9e0c846e64363a64e0c7c1918dd0852f1a9cc064067800a394418e8de2801306cc58e8ad902f62c8a000ce3d0e4638f440380010f0e0bb2000c0011c7a019c322880706c60024704805b0722001414b9533121a242c48992d911fe1fbca3b83ff0ef639446ab8031048e23ec04782fd314e21c41b581b90f263afa14bc80700ce191400083631c12193c3658657100e019c704869704664b6414b89008d9738f4322841d14d9195e033880700020d8c3ac8008852f38f4033870d0c8a201c00083631c121a5c00286bf121623fca3b86f3052e3abc7268d550062091c47d80ff07ca54f21b1c00505060a2472040098002201c3228e3d00ce1c3400280091c9a398c337805b04cd002600088070c8a38f4002865700b60d8c004877b1ca1195e0338e0886c71a44002805b281e23fc485962500121e1c72740098cde099a000c0170cae201c3228e3d00ce1c340028d711ad235e46b28d51083a1a5c337827d29321354486890b1ade4ab496c88ff12ee356c03b8963015a02844be800100ca091c47d8d5f08be35f400482631a2e0b2c9aa819f0e324adc6bb86592be6525c0268d6c80130f94004823306c60bf4b6086cb0d9254ba4bec0051aca09f434b9499121a4b644b180770cde50347e14963800a35946ac82450e3235da32bc8070c8a38f4033870d000a0f742ec83d312c60bbc7048e0524ba09f432b497785a601847e14963800a0f2c2ec83d300d64c0420e8de7045638247028065285619bc13e82cb1f85201e4038e268c8b38f440389630f263aac75b847509061914744892d1ae9258e71e89630bb2177c3bd879300d26484754804708de52bccbb8e9492c738f423584810f2601a4c908e99125b011ca5342ed800a19bc3358e4e80d3666c24284871d51019e71e870d100e4af40338807257a24b400282ed220e3a547578963051235c4490806892c71be426f8c4305ca36e2176c807257a24b44b1897712fa543417649a7800a39341448d7892fb13546bc81011b4125de00285e30bb217442ef8d6f1c8e3a7c14486f909b2310c1728db692c7248417693a2924301bc49082e5283524b64b192bd261e24b24b1d2bd12c625c6023945492c711647558d7508da3a6a4a0c697294520e60718bd680cf019c75548078f2238f23edc6893251195e62180391799193e48695328c530f0c92446238a1616ac2a54203825e080a26ec3ef0176576a24ec3d5078e0d1a159c243056511768638f3d03624212217c8070fb510ae215842f18fe166c63e442f8b42165c640442b95ea2be42c98af684b363ec12c442980264e4a12ccd411a86165c59b4039ab164954983402989ba5252012c41303160e84a78401f919222ba00bc029002e29bc31484291549005e0148025002e2a1c2da8c5e802f00a401c845d14fe10bc4e98409093a09642f581f7004a195c327842b003e005cbe4859314be0adcb7883a902d2158c3aa838b1c3245348ab94bb0f1e27dc04a937c885f00a4012842f150e127412c80390bd6164c30d88f111e6253492c957714be49b42e592732b8e291222ec9d7004910b628285eb0c2e23c44a688d10f761ee42b283bd1cf910a62de8024807310a40128e111549009601c8aa5003e005c01285d10bb2024c6d28962804b2bac00f8017004a10b42ff86010c4e180c2d88963012625f42768dbc804b2bac00f80250c42183c0788df0885b49f40fb845d1bf636945548a990c465a8c4bb40398072395a214c029154100e62148591007200a44b889a70b3616845438a7f0e62371c522873907d217bc3d78949119a1bb2214c0390c2600a400f8017085225c44d384f7085a181c304809314de250404485011f0d10b601489710856007c00b842d012629bc6e080891e8110b601485ef0c3623cc92c88f124ae00e44d381f70856007c00b842d085226d493e8e3d107228746f982730da229dcc76871d0126375c5374839929a00a41798838936b00a430897c313a526be3aa96ec932323c44a6958a92cb02dc7ed4963805229ba41cd58b14651c4614288388d6717442ec863481f3102c07c4661873e4ba2069d12922fa0b4c827402985ee034c12c87c301a60964014937f0cc21acc2758039132217bc1f6861d11e6496438895d30f5e1b444d78ddf0f8e26d2139c7c32ba503e61cf94f0805336d401489651292233406982590bde292c35940298cc2) (ReplayFast.packedGroup 6 0x19bc142941e85870b0c9a941dba58e194c24b40fda5aa003ca334057a5b6125425984b92a2652e407e805725b6125425984b92a2652e40ed814725c2163496d84b3097216a20edd51325b61774a5c875127f5015e00b92db0926125425984b709721774a89851729720c44029868d047215540ed80970056472c0d7810f060e532c9fd95490e963fac8a88057229e422433280350d1e50d49db41db80de01b40ed8071223643248a880570cb6453a2aad2db0bba544c30280532972155449e84b3229601ac2bc40fd8bbe4ec418392e100e201ac8a58feb01fa41122efd51325b6125425984b92972163496b830725c216a603b91968b1b452c7f581011e8115e682287091c491556adb809683b701c4897809b03b5131e33586cf28e5116608c81d50aee5b3c03d93610826545c030845387464ba21c3c04f29790d8e34996c885db011412b4069912654b2033c0671e82118c79f406788fa11c489e40618a820754a48400b8a824b9a000c06106c600043798067001638f43918e090f0a383471880691c3e01dc2428d6329ba4fb46f393971b95018600086f300ce002c71e878505da1de46d48e091c1a36b471b869700c224549a0436380021bcc033880681ef17bc549406780ce000400583d307b20e1c000845908a6019c71e86f300164af43c2800507b20f2c1a383631996131c2bc807901ee4dc437c89a6898f00141ec83cb068e07946f38b211ac606c46e540f7800a03dc7368e491d423a8c6ea87db2c4903de176800526da243496c80f71aca35ac9898d5c81ef1be407b951d1ced116671e8001001600141e583d9285a11643c2834888b338f400086f30016019c22c8785257a1adc002937d1c3238147098657298d116695e83d307b201442a0844b0c921164973801b02324b0c3bc838888b300140d78e191c0a5b5c6b1445380ce38f400086f300164af4229872308b1114e1e983d9070f01bc99b806281ef1e9445040699c3211ac70f4067a57a0b9c172886c80ab011c223400b802e015407b800b070e01a411d86f30d6e000471e87a50f46114c3ce86b1258a65b433284c70d0a1a5438680671bd639dc73a9409275e5b32229c01704761e943d1868932524ccc22984c7800a39b41438e4888a700140338e451cee0a246b5892109be36ca033c005050e0a2c7268d651242137c6d74063a91a0e24137405580d24af400b80f700160e1c034823b0de6000400287a50bc61e8c2ec85d10bbe019c7238695098e15542c686b10cca241c333836326da0144485931d28125a4c2298de91aca0154031934f070604640e88daf2eea4b022c6c5df0bc600142ec85d11c8e131c2d4455580d203dc03385df0bc600142ec85d11c8e131c00086f300160e1c35b83cb07b215543aa85851a0e650c3ce455580d2019c002800100160e1c11d87a507960f6472886b1120e0d2462744c7800a155c2ac855b1ca266846f440678002002c1c3800507960f642639453068e313c00b800100d20e1c3d187a50476002c26386890cca514c2ef85d90d62161407b80670aaa156463945559cda0c746ea406780ce39ea263c0010de619bc03480f700160e1c263864506c61a549b680511216244c98e87ef2812383418f96871bfa35ec03c8554898f00141ec83cb00020d241c38e3d0f8e33e207bc00b070e1bcc000800507960f647258e710cde0a1c2638e9926da243496c93131bb2514c1a486cb189d002e1c380690de6000471e80f71d0e4af40028e4b007e39c4143866f0f463a64a63936d06221b2c48692ad0016145c3a986831d72521c3918ea881ef0e1c03486f3000238f426386430cde03dc7358e7f050e1a549b6890d1216244c96c931d0fde4c4ca0496871ba637b441e8d6c81ef19bc2c68e6d0d2a03dc1448d6b0d721a54486890b255a4c7444794091ba220f46f540f78d2a19bc1b7936d288635ac486890b1ba2193c98e80f68b1b19bc143858d0e2e25f41b78ea10fae00fc33787a3255a4b6400582470a2e0c443a986831d3a521c3918e9492fb19bc3d18d6f1af6531c9b68311121a4ab496c800b29f24c6428b87530d061b746bb47178e2e38623ebc90d2d1e1dbc7514717850e53142c6866f0d2a531c9b68311121a242c956931d0016502428b87d7167a1c5a3ebc64f1bcd1c5e3d18de11b061d4c3eb86831bb9193e08c81d1008650ca321c0051c09131e95e8068870f01a437987171c7a00043798069098e0e1c002866b0c9e392c14392bd0c85258e34892dd2515190e35b8e990d2a65fc32194a31d321adccbf80051c96178c2ec85d10bbe091459e8d988c9f131c002848708de120495e8e491ade3a54143968b1d3a1c2c74f86912516243496c8245167a364a263d2bd32f90e1e11d83871ce265f473c847b32521a247354387898e0e1c11d864f08de120423d897d12c626d44e1992923de49024e1c6890d063a2a4daceb1247e3a3a4bec47b090211bc11d897d325226d43448eb10e1e3b4a4daca0b324125f600b87a50f4649047508e9f0d124cca4b1c64f08de001434892bd24823a847249453050e375494587dba5ba4c4a327cebd0c9e1c5e95e92408c9f005c0028e4b050e19bc11d87a50f461a24a2986651bb21a3ca5244c78476121c239847f1d7a3a643ed8e86870f08ec6b98d7b08de11ec6b787db1ad901a637980011c7a)))) (q (q (ReplayFast.packedGroup 6 0x1b8e4b98659003a180427f9463258e1b8c09c89589b43427c13d90a0944f03c401384c90f9255d42ea85b70c6e17fc32f86590ca200543318a2702ba153427f8906944f13243e485b70c6e08f4aba85db0bb208fc1fa83e12ada19643318a270eda1064390879e9b2711242a6489984760074013823f034a5ccc0d445258f8a27f2264c651002a03c403385b70896009c0b186630ea6007404984c90a4a02244b6452584723cfc787937b1e9a149452744c9802a009c0b186510cc61d4c4b98a47152a04d42644067802a007404987c50cbe1964328823b0cc608e431b84ff14aa241c0338d9313f5019e03388989b33183c00e802328b235ce115841501e5033e1fd80ce81e316f46b987c10c6e03c400a801d012a1c8411d82391af9364e3908d7c9ae71f146b94d7d9eee5f4c890827b221535ce07885bd0c6e35c611d8239222a44ac13e872122ed27ae39087a081e308e44f58d7301e226343e28d711407445489d831d140503c66b987c50b7a180c00e80230d5226f407880e320a135ce2de80230f8218dc6b9898d0c0627d41fa82f709fe5d2a6b9c9f503fe16f43e086370ca2005400e802305ee13fc52a8721012a27ec0658d6f0892225c7714d71876227d252cc75f2b61295632c801d258d28663af8d6c94070c7cbcf49998bfe16dc31749619e2e3c5478884651e3a1e543c48f13063e3c82470c99901125f52371c6e311c242c423c90ac91c3119c23690ae8dc73c5c78a84611e311b0e31f914d22de158c8654615a1b61b0c8d1419383264f9a26ec0e501c627121efc31d26260704470438594b20e141ef896113c90f7e4f28a41002a008c06583df14310e1652c8651047a198c11f82390dc60e1430a8d891fca361c7f489f50816289c1f0898d07e227ac2fe831f063a3fd4084976709ba3f6c3a986d10f86280c2a48a0d09fe132a513c1f71ae118561c286e3002a008c06589f507bf07dc20583f5083e4a0c3e08000870b1b8c52c823b002a08fc11c80231482032c06781f70c12185420583f528c60e1494183df304e383230ac0150476007411f823905f210449b18615144e440230ac0150046032c11d801d0472090c513823b002a08f400e823900463834c03997b100e1c8438f891f03b244c431b913b2266185452a4a41847608e47f28fe704f23fa2371ca590476005411c86e31fca3f9c520827d04f63fc477194a70e421c24c4f4a4194b21b8c00a801d075202444af8a411dc51b8e1d386e313e9290604489fa8dc7007411c86e3148235cc79c4a41847208ec87f828322161c5438f878b221a44543d391108dc7005401180cb074e1b8c1fc8243148135ce1d4891e8dc7005401180cb074e033c30481f70cb2194411d801d0cc608fc11c92491ae60be420886e31c0a382413d8d6303ba247a6b9c3a713e9296652c8d7d017235cc52c89f49ae735bc1fa8d729afb29644f24d7b802a00740494d73815a35bcb708a0294b335ec52c4d7188160fd49414a599ae208ec11c8d7d1ae6040452c87210e363ddc8b982ad2215296611d823914b244726bec015003a02526b9c23b04725f4c79c871532f135c66b989619afa25840438d709b07106c9414d71847608e400a801d01225f4c6b887091ea21dfc7a587b51e9d35f61d28a189af7005400e82390476289a6b9c23b002a007411c8dc49ae308ec11c871f2fa535be4f280b5131935b617e960a9abf357c79690df037a42026afcd5f1e3206dc8534d5f836606c47bd4d5d821623f430e4d5b912a3e12066c019001e03326abca0125b65f7a6aac30507420d2a6a8d5750ea5352e2fa8884840717ec09782030866207c40e88b11192341e25485c50a51332e20a93a8946b28d4b6f4c7d89ea114427342b782e6166c15b4c73882a29fa412d7c3104a1bb2637c8fd0215317e2cd861a989717e4616c1f318dd2b661fa86032a962b649244b23a4ba60dc3654b1d8a26065c2c44af78042006c4494af58b36366a575c4d309aa22144a887b895b321f4505971085f70becbeb4aa98bd61f0c3f0c7e12b8d2a961d781e8954311442b34a998ff64964c434a938a9e5a542a548eb8c1e23aa543c6f925f929fe30793a9002e08aa53bc6032af929be3fd9259309649e43d74a5fb2b64c1a4ddc5f7027226ea525c1731a952916018827b00b649a4a074009863a0022519c76b032660fa50ec66d00b60a0ca9a951a94170284024801693ff49741e182148cb7194c1d183050caa192432d49f780761af4a10890d026a52a24ebc0772599274e8b1904f01fe3d3a103c1032496081a4e1c4cb26d6441a4dac5eb0c35269e282856692fb0f641e58005068e1d4a1a0d56f0b6e4e7a162c04b058a0d04b1846ad8d5a0b9c1b98270802f005c92f4921802e5dea483c01728e9228600b99089127005cc77486d802e5efa403c0172ec51f6e00b97848e8f005c3a347d7802e5ff23a5c01728891c5e00b98a88df7005cc0446f3802e5d0a373c0172ee91b8e00b948a87b7005c1ed46cf802e49da365c0172e0d1a1600b97008d07005cada4665802e1b8a32dc0172e41195e00b86fa8c9f005cb8d4645802e59b22efc0172571177600b86e68b53005c95d458d802e4d0a2bcc0170cc900ae00b802a8aab11e4af944b78d2e016c3378285006212dca078555011e0e54a6a95328aab19bc9ad44b78d2e) (q (ReplayFast.packedGroup 6 0x45f40698ddf06a212643248448806b00bc40291751c6a38dc34694b51fee00d4a89853b277a3d3c239915500ae15c44eb80fb209d1346038916308d6455201ac02f100a45d401a8283044500d6029868d04aa38d412b8db9296a3fdca8a9181005e20148ba9095006a088e9de8f4e806b19ac02d80350d7e099c485891306a623fc3f78265011e03ec16581af0362413c86782232db500be4029175212a38d48b78e471e9e121c017915509a244e47268e572226014ca8a8de3230244a433582832805395e4029175005e4554726916f1c8e3d3c24390950cde0a2472b94032251395e40291751c8e3d3c144802f22aa134489c909522de06fc24392ab03ce2bc2726c6970d2244a46fc917c89a300bc8aa880522ea45bc7238f4f090e425414584d1222612dca5583df22521a441a9917d05ce4aca268c80522ea45bc7238f4f051600bc8aa8487212a38d46f1912928f21342017d09522de391c7a7880522ea121c0179139051651e4ccc402f900a45d434a909522de391c7a781bf090e00bc71a8e4d2226014ca8a91810cd6148c93f94b30506433c89480791b6539360df96d69c8f45bc7239113125a455440291750d2a393433790951ca244e49da880522ea1a540239409295e433a728c2872955393e95e91289c9b011c402917508de529c8aa4e4b921a376a723d16f100a45d4723846f1c91391e8b78e471c9346dc8aa4e47900a45d434a868d296a3fdc02390952f6e46a404a904f225201b41199419219d38ee0798223322938c695e9154900b20143c791850e2a1e248bc87a723012016402904f1c7638c47a74e45a09e38c649e8e309c77201471d8721209e458c26b84b89c7720148278e3b219e01ec7184e2d9c5a1c1c720c4df22f938ee84a916f037e201403f816903ce45bc71591131c7644a413d8af10e42120c8b14e3ba09e01f4718c72122aa38b626b91629c57413cba780fb1fed2016402806b00ea3d3c89484d51c4b38948894e198f4e4612402c805222638647a78e25ae9e3fdc08087d29c33014cbdb4805900a4f6489449fb8f1644e2402c2ab0fa71c848b1463b9c3244e226ace1f1e9e09ec018867f001e01cc03b90cf22aa5aa48b793f52776112c84a91810a2e06c4088880489871c548bc44b9a5aa4552155c1f522ea387c7a7827b055600c402d867f1c6a38dc4fd81011fee013405084c30896112401584b90a1e179c3e992eb22aa46bc3f58831011e37f48b793f50a7e4254ad39180855711b4241915522de54e497593db27ea1e548be8557219e4254c70913883eb38947fb81f51e9e01ac026809483eb38947fb80a103ea45e413e866f01ae38cc01884852d6218ec486890b05964b6447f88fb048e0aac153953d09aa455403b93569c4b387c0808f4e9c3f011cbdb4e1d88fa38663ca916e9c2f1e248c04e11a73653148c0878922dd026e34a827d0502444c89c80450772026ca5791792302433c28f94092962227c0da92ad212a190419d8ff7057a52b2706c6952d4e510c4859095263a20f4a0490ce9c0b04043888ff7141642526fec1bf0372425450590ce9bf717e424885c89beb003c9664df38f3600343d04df189fe4d7a6f6c449089612ec25985330bcd37ae2f385710c4216fa6f4c03308fa5002250c013001e06a209dc4a10cea091409d901a9bcf571c5ab4af5acde4a9457a44d9843e187426c95fc9b9b01946e646fb87461bea50ac4f7142925f63d1897c934f164c4d34de3800a549a1c3c005070d36561f88d94912b11c444a4de1851666ba6efc66927bd27e623b89f89bbb0e549a34ddb8d224a2a6ecc00529d518be2ff862e83270ea40c94b1d8c222c7257bc01315ed198620586608c4717fc311468183a65462124c32304910f6e1e783da85db1a0417646e58dca5cba6b2c0051ac920061f588009bab0fbcc434dd387fe419a1afc3ff06bd0da6201836886e30ffc1b84dd187ce49d26e6c2812985371eb9c97ae8df7104437d4dc5ae6a5c7a450c3f91141370615f990e9b7b08e4b4c4dbb87da5c626dcc0052e7536de20397e68d9f0e8c3674db5880e498a6d9c00529d136be2dd95b6945b5ca4c7f4a01800a3d7239bc3a931310f6e1ee83da861b0c3439b4995afbe52dc500423f886223e211ec23d1c7a38ec11f83e104720fd41f88995145a106c5014da9a50244a26d2c7fb151f23cc3764a1581ca2a3a4cec99d016a28526d0c3e72dbd366e28a955e9af714cc9984d698b665f8a6a9c41920852a5698380e11035293e7b5827d1f31291e1d49878944f35f43c88d90940f1f0cabb49b18e821cf4323497f8b32366a164c71b059125e6044848c92e7174c6a9434f869e1e341a347738f021dcc1a6496784fa35a24b0c7c52dfd060617e818092bf05a42b3462f8c1a16ac3174201816a08024acc5a1136923862f787c332811b8e37c80e92be1132628289ba81e3194400a80270cc603c42648a270ea6058c6bd844b0dc655e44af895911c2291a4afc4c9002a009c0788a2702c655e43e486510cc61d4c6bd86e30896293c5038a95136202340968f211e46257c3d385911e3e1c6c31b4959826a25642d1808912bf196400e82391e3616c495b896092b308ec11c89fb0e86368479046e38ca20054225802702c6198c3a9823b0472259c4bf897312be1d0c371897908663e3c8de827b2341) (ReplayFast.packedGroup 6 0x141c08b96ea81a744a48be80d329dd07d6017914729f2126408085551fee45e402482c301fe413a054c0372252016c017914701061c4484a827f072200cc03f96890f52023c8b790cf035e04649ed91550e42458c4e98e05002a2264a198557113e4cf2041c037225209fc01791470066119c23e915522de4f6c8678789036e0d6494e91808103119cccc40378e4200dc9ec89d2806f4f64827806f0972137c8d3917c80633904827402f806e45d40178f4f1c3e3912017c03722ea020c867802f29f64552017c02f006e45d401891132a0244e471a80510106433c6ec912904fe04649fa916f038608e471b847103ea413c0398a0b002e3fdc054802d010222743f5855711fe4f041a981ad044a151ca8941f5806e38b48ba4083805e00dc8ba93f522de00c48899501227238d40419155127644a41c380751c55020e017803722ea4fd401891132a0201fc0b481ed22de44e40e1867f00a24b54a7e946728a6112c00d91292302145c13f863d06224dac929815c806300dc8ba803122aa53f4894808309aa4b52041d04f006e45d407f87d2806300dc8ba803104f6020a018c03722ea00c4041d12927b238b48274031805e00dc8ba93f522de11c40fa80310cfe014471a8e372d521a84867808322c6541cb4684b31fee112c8bc85470cea0914156967b106229140d788ff06a603eca9f904f05960894b6d4083806200bc01b917527ea020c8b741f5805e00dc8ba81e18cfe054e028844881075aa486784d7209e01cc1554037805e0144a2991810cd6088c04181e1006e3d3c0a99113006253d496c890d03ea56ec8bc8ddb22fa0b9c9b6826685cf11cc133cdf922a907d60a99113010600bca299181044600dc7a7803129ea4b64486883712520c7c28b8541098e121c8b74153805e514c04183910d6e544c2a0879c806f0784017805100de00dc889868d2a26095c0a98096806f07d48b781e10106088c01794532302099c0179453230253d401b8b3d1fed099e96c890d121238c20fac1e1285a00ba0f0c02f28a64604041866b225207d42a095132226099c6e684b7219e3d3c0e881e084cf00bc0fa85412a26444c89480830446514c8c082671e9e11cc018915529ea116441890cf11fe4f82133d129005e07d42a0808303be078486793e1107e4b6413341e180a2112c328811900da07840154267805e07d40ef85412a26444c02895bb22f24bfc11182451fee024c25f84d083eb020c1c886b7005e514c3ce4083805e44e404180352225020e041913883c3014497f93732619020e0f0912905ce3d3c0179453230201440fa80830a8256ec8bc87931c31020e111802f00a245bc25a90cf255657d4041807906f21924972844b0c2214e4ace41f5835e5b5c1d493e922a907861738f4f0062088c0179453230219ac02d81f5035e07848b78487273a54ca0fac2e71e9e016c0188223005e514c8c0866b0d6e07d48b784872a66099c48683530f2e4b6420e9485048d07d622682e71e9e00bc0288e351c6e150497f844b0c9207d4239848522aa458ca8792b683eb00bc02885412b7645e497f82e71e9e016c34b82231c6a38dc57881f5067212fc25984bb02363fdc6f5824522aa20c43d58119219d07d68b181f513a511361738f4f044600bc00d844d22aa01dc03d90cf096a45bc19c89d2896b121c0dc8af0867301442a0800b25fe057c19c84bf09760852226c01b00b61a5c0188223005e514c8c0866b08e62bc42269163096a413c03990cf03721eac8b788312a62002a25ac4df0e1e45f2173c02f0577077404c4223805e088c89c803522260a2413e8f4f0f6e44a201ac68d29fd00be4029175006a44e4017822385160a0425a402f8446455415d90cf05ce00d489c880522ea425401791812eda4e5c25acf4f12e244a2017c22322aa00d489c802f100a45d484a93a50a7e3d3ca898473333220cc88942bb85760b9e017880522ea19bc3359113331a460215dc035227220148ba909504464554017976d27623d3a111c035227200bc4029175212a38d411191131bc6544c894853f23024e5c15cd2d7219d088e1118035227220148ba90950cde4c4c14394a2844700d489c802f100a45d484a8e350d2a1a5c3489155225245f46f1951726d2469c1739113219e155c7a792b3262601640d8811106a65b1a01ac80522ea00d402bc6951c9a455201ace351c6e00d489480572226014c34682bb1bc636cc12a915500ea0ae482786ad1c81015e01a9129005e088c7a7880522ea0a2402b4223808e078ca114057805e015c3c6918080af00d4894802f100a45d484a95a71062202402b822308e6455495593e926d24f748674057a12a569c96c890d100a52648ba4035900a45d484a8035222609f425a8f4f00b6015c008800f009a3fdc29d91812b4e20c447f826501f60b2c079904e8a771e340174057806a444c402917504fa015c33790950a76460449595a68a7700bc344853f089511360fa844c896b4ef40174057806a444c0178223100a45d413e825b00b611cc242915522c6015c008800f009a4be47fb84b5106223fc13282cb01e6034a25ac02f212a569c12291812d2e45e202bc02f1c6a38dcb46917900ae0a941568ff7126a12fc324951f2b0212d429d8571256d015eb469179100a45d413e90950076096c47d8831106a23fc48c82650e1e))) (q (ReplayFast.packedGroup 6 0x20630784ff1cb101a628585ab0b11017ea5b804f0aa1015e30385a910d500fe9f49924807b1f14abe403787020dfc1f04031847200ac14f858d299a4b4a017c11100be1f3200bc02f228e005c8ba803108ca11fc8aa8f4f006e4af48db8da8806f005c8ba802f228e00c423f8f4f08ca455401b91b7222500de01b9139006200bc8a3801722ea11948aa805708fe3d3c038847b22de4af489493ed212a4c4c41888ff29be0ae201bc01722ea00bc8a3803108fe3d3c23d8036806724cc1154031805e451c00b91750cda38d471b80311e9e00cc01f828b05060a2489c9129222600f403491790d72243495696c30c8212647fb804b057a56046d940698d0e0afca0582530022003c19b832d04ea0b8c32982a306e609ba01fc08101064554034802f228e00c47a78033002e45d44868913255a1fbcb618499011e3fdc04b9163290e03fc8bc904f2a7245f4348802f228e005c8ba866d007e664c161951b222601244fb9094812f00c47a7808322aa005c8ba802f228e00cc48692ad2d8612640478ff712261fbc034803f2a36025c48588ff0e1e4af406940979c6a38dc03b835101421964966850103b637f487c916e811f005c8ba802f228e2434956864127ee45e438d9162810701a4017914700623d3c019801722ea0dbcb53916f0a7a458c3c9878d230a46043d3871b22f101a60188f4f002e45d401791471c6644e4041806922aa0dbc41d96a68107005ca3c917480d301a48b19139005e451c0188f4f0066005c8ba866d01fe378482790cf2a7245f434886bf06ee24347fb92ad010645bca969689212a44a411d8a0a810700c47a7801722ea00bc8a38577224a4da432c9129141628740de909480d344e4017914700623d3c019801722ea38cc040890d122601a495691552d8612643f78de1219e140496b87c50f3d02060179147002e45d4336936d0d7e015c8aa406986de20ea02bc0171c9a45d201fc05b00b244a495590ce807b005c02b9174806300fc01e9155006245bc00b9175005e38348a34031802e45d40189129007a45548d491130d2a01bc9f69095277a394489c403f802e45d401f9113050e44e401b80312252005c8ba803f22260a1c89c87b7212a00f48aa8695005e451c4478891263a502498090ce807f00c48d49128807b00c47274037a77a45ba018c0312226005c8ba8037050244e40179147236e4ef48aa809b22dd00de01b917900620ee488940378062444c724802f228e005c8ba86970cda1af448692ad0c823fdc48588ff2a7e5394072904e8063005c8ba827d006e24340184037802e45d413e802f228e00fc96c88fb255a5b0c01b86dd22f100de00b917504fa1a5c01791470cda1c1438d917d22c6511c4bb8ff72936413a018c02f2d8a451a00bc0171e9e01a484a82bb007a444c01b9129227209e403490950062005c7a7883d29da433a034c037225200f48898031005e451c034913904f23842034c7910f1646148c087a7098500f6034916f0f2a005c7a7806922de53848678081212a04440179147007a00c489c81b30d6a385a040c0171e9e01a4b55916e80d3164401b9129002e3d3c49e91550d420bb41888031005e451c034806d219e18fc2c59409113e200c9f990952a0244e41c583591a4501a600b91ab1e9d00c600b8f4f005e451c018916f08c624f48aa4031802e3d3c0349113008a00c48aa80710d4a64e404b4031802e3d3c0349113008a00bc8a3846122c61c1cbdb803080d31e5489c80171e9e00dc894802f228e090413c878901325aac8c0834d0b76425418f93f0802f00bc8a3801722723874384917d0e2a45e4364802f228e19cc01b91290d36020400b913900b600cc11984211c6601a4a80911304f6020c8c0851f2e2637a42628891113606e447f87cf0fbe0994a07872b048e0b44c5388711ad9020e00b89fa80d300dc8948081005e451c38a91790ce6425402d806904f63892040c63b002f00dc894805b005e451c0198e3304fe020c8898081002e20fc42192ad0fde228cb44808f22de06bc0de81b7212a433c08c93db0a8645548c0933d0cee10ec9e584910be6146c5024081805e451c23c87d2802f00dc894827f00b600bc8a38033002e224444d931d0fe25a24047916f035e06dc05490cf27b6455499e85572615005e00b9155010253ec86740818106444c01b912904fe00bc8a394df0d3645f438091790c825d3c7fb40178106444c01b912904fe016c0179147006638d471b89032a7e4f0486782cb06a6005c45287f12d120204047916f212a06bc02781190a86460433b93cb0a2e058c198833f013a02a601b912904fe016c38480d2813b01cc71d96da802f00dc894827f27820d54a9f89030106444c99e84c300b600bc8a38033046638cc339887b087614142f98491002e230c3f687e32d1215a200bc491219e08e40179147084238cc28284350be6230c3f1856906ea425408b804f0fa202740738017209d020e01b912904fe016c0179147006638cc33d80830e22425405487ed0fd64ab496c88ff263a53e4b699319048e53d42f98313063607d48b1822329ee4554a9f93c1267a0a541ab850509224e42111c2a5005e451ca7c84992da64c7447f8037225219ec11984211c66413c069870322f2190415386d71fee560496a91550d4254fc99e87cf059e1414445872e822f) (q (ReplayFast.packedGroup 6 0x193a31dc4090c765bd235fc7c92ade183c2fe81f1046e10842138423084a1afc4ef89d512ba02242ce8885114e13d424546bf884e109444288272f850dee1bd8a7c8d7b388c52e46b58f8a10721bdc1f1084a109c1bd8a750bf617244118ef886f716dc35a89d1081208dc54281f1084e10942fe83ef110a172441388232dea25bcb939305040a29740b4812306f51ad62db860f12c108de2d88236803f17cc254801f0a51198e30687cb0bb313fc31a4571884e108c21280e30bb112ee2fd86b4846f08dc30684bb046e1834b0d85f914da180c4d284f90d6912ee4b08a74846f183411b87c913c508de21084bb093208dc2b887c922e24524ab68545088e45dc02384871ea115c611b84bb1352235417b8a1e846f18343e089e30ae21f0425d84990842109435e970d2ada177411b8421084626a44d9895b0112168c33146bd8932177435a86bd13151ad62108425046d12ee30684bb0f8218cc3008603135a07c4ab68aa30bd2109c21284d10b92209c41197c32e061ad2291c365271912ee3e4860d084245c48a486332ada18dc25d844525fe2a8c34490970a46460a35ec409043d1ae6301961a8d6b2764b86897a8c9f109c211864e80d3183403446ad854600ac221854c8d53013493546a189fe18da34ac0010bcd1a3627a821e8cdb22a4336468788ae4b34324800f08911a1622486228d071a0c2d1859d15611a0e4c085951305194621384250ca10e061fd9251017a492406183808cf7111c222800f299d19de21084272b8e1d0c99246639e8a4504331914c8ceb4e242c3876706a1087e071821e8ce71344a90466d8842108c044848a8ccb53642944663808e01c4049465f884a299451b80e92b1255f4558465d9bea111a32dc1f11109196630183fb24a20e149244657860a2aba328c8872b15193e26888d30acd191630080808c87183c3018634843f108c21292c9043d1906a8184a88c6307cc21384250b2e352c318463f884e108c3af856a8c7b038cb6c463b90521f8c2bc463191a615e22efca750bf213422eec5fd0bf226b22ecd553118116a6abf88c28af3109c21181730acd15c627586368adf1844ad24531810e0e640e7452d8a5a17042984555814617bc25c8c408a870b8c117453f89722c4229ec0ed045d14ee30f88fd2cc914d66f38b4c845b12e42e1822c8a3f12d49528da089bb0ffcaef44d78bf21f0c6c544d5a9823c2c6b644d1884a109c44244c7ab8e25244668958898b44b489a8465225d130e3078331045512f625e97348973101c27b8a86896f5c0c2d08ab2896b17b46c5445981463422226c02b02ba058c05e98c088770fec10a441d8b7a1aa21f0c3e1083a2b2409c8b38883b04b409a8bb088330e4c1cc8b2887c32e4c590812f1a09015e1918056870f1c9c86a4057a676091a00ac01500ad0e1600a8a0a87030054639437f802a29fa1bbc0150cb50dd600a8b2286e7005456c436f802a24821afc01531150d5e00a88a086ab00544364339802a1f6a19bc0150e8d0cc600a87d6865b00543a5431b802a1c5a176c0150df50b9e00a86f285c7005437342d1802a1b3a167c0150d950b0e00a8684857f005433242bb802a195a15cc0150c9d0aae00a96a0854f005432242a3802a177a13ac0150bb9099e00a85a884830054341423d802a15e2015c015005508ee03293c480a7014ca8a42398486468a111c4912f5107d62e5822a82bf58d40af91d104f63eda0afc28904fa3dc208bc2432bc103c6a20820e81cf45dc13e912a813b3bdc1568fc0813719749659193050646d2041ca270239009e30685b112c1008e38682ee803b11447ac4015804e1f1c01382f705ea197c32c8651047600543318023003a629404e83850106032c073809b133a5d1c509409b9b0e026c20c8a4081cf0e1411d89c1138a262407889c88107009c00e86630ca2197c17a8659314a02741fa84dd047608e4820903f010609e46a9409d85ee0bd44f489bd03e6279414a83ed01c20e146d58dad13da0d7c40c9723131a0fd49418419260e374c821401d804e039c00e809d1419007601382f7070a103c0fc82f50476005400e82390046045c065809b133a284c12e8e092506106c04a8d90822f103c0fc823b002a045a073c027081e07e417b82f501cd045e1fa9951250617643218e09045609eca578d6281cf005401187c31c7a4a0c1fa80cb01cd03c605a825d1fcd039e1c2823b0f8644ac11e8ff91ade09744ce40678bde566cae34027804e1f0c013806713ea35c4067c4f722c9009e0138a8a80cf009c11d8015003a08e438f8067141a02546be40678e461c7c11d823909ee5d4c4fa402781e2019c06789cf12da005400e80270b62024c5358a83034a022486240cf80ce045c30180f10c1e3964307860303ee197c32c8651002a0074013866309fe1c8452a80e71b32033c483809314d6375c2f3856f0a6a1452033c0f100cd045e07889a312da005400e802700ce024c53585b70112057cbea8a7a81e303c4b1189a30ca2005411c87c50b7a5f7c31b8a7b089629ac27f872114aa29ccc088433016e4034807846f2015034e2ff80d2819f180c00a80232492033c9d040e7802a0074013802309fe589a069c60f2e1216e4391863081536144665409d8f923654078409b9b12360c5204097816a3fe2047d3310bcd020e6d58dad2505) (ReplayFast.packedGroup 6 0x1bec1fa954728c6299409186648df729f42d48a428d7f08dc35f89e103e61bec55a85a9293e295a37dc2372e1e2a3235fc2370d7e527c9308a570cee2ad40a682130de758bc1e280bf2f560cb401583c30b761b9ebe782268daf105417182268cef17d433b46bf846e1f0430486bf151916a62108427084a17d43a185a88d7f08dc210842708460fd4b8792732a8e492455a8a5714d2048c1f4874305fa14b446288cf11a21fa42b3856506ba0ca2332c421084e10942f5866486f708dc1bd898512b617bc11b89850d7e1f0c36546bf8ebe1afc4b546cf8d7a257235fc63112dd1af6213842503e65252318c3f52bb90dee31886bd02e605e41bd899f0bde1f0c36587550d7d1b2e21384230aca12ec3f183bd2c411afe4d2898b074e104c0b485dd87120f14aee437b8aae18c435e85dd02e605e41bd816913a2297420982270f8617bc2138423084a52544eb8e1486f70fd40b9816906f64924303863b8af227721bdc12302d205cc3e1837b28c22774b9489c70c7623d44098531137d0dee211842501ae13dc1bd861e8d7b1af43e186308d7b18c421184270ace1f8c47a863b8bde186a318c5dd046e26e43188ab484cf099c9f14631846e18c431d89e08c7f100c3af81790c7e0e5417e95b88c6308dc54682370c62494c5148607253e518c05f82670d7a235c42f83f5046e1f1c17a9595141e28ec53480e509bb0a5426e46bd846e109c21185670aca05a40bc875528c229a403a83a7071518c611b86070842109455685f90c6213c4546929f015a12a445586730a023a02318c237155a17e43038421084a13c4546929f28c602b42a084a911563884339437587ea103c1ba45dd8c6217d428b8557046e108421385dd014619cc52b88c5026a14a2350c3312da1196e0518a568c6318c428b85570bb918c62f58427084a1f0ca4a45dd846e16fc7104579881e07d4a3145718bd6108421390b702461f0c29494130c2d129e211842509ee039430c837b916e138a00fc421084e109400f42378af20dec2108427046e129c0f885f70ce623142b885dd0b2a193c25d85290a4e05a43af812302721ce443e89cb1b3a271a2eec4d111a615e41bd89d510fa05a4327863f0b2e2984acb8974894f08dc2bc837b0d96129c31889a90b2a196c10c85dd0cdb13fc9a6465b935215e4212898b0d9e5c4446b80d70fca5ea2318c4a70c021b2c11b86bf0cb615e41bd8421084e0dcca3181230ae227542ca86bd0a52257433688ca8ae31b2c32d81f30ae1129e36582370d7e15e41bd84a7152226b42ca860306e61af44ec863112f5129e36582370af20dec21084270d4207cc25388ab115e234446486cf0c060dcca3189d50246165429446cf8af20dec21384231352262c2ca895f10f9129e32d85790842109425346a18d96196c2bc8421084a19cc45584a7894e12a436e80ad2a9e0bdc4c7423786f608dc36789b70bea08dc2bc837313be07cc30194630246553c05686bf0cb60dec2108427084a230c46088c9116214a425485910d422a9a367c65b0af20dec11b8423084a07c42fb84d11172138437c82f514711afe3e485788cb70dec2fa85790f9213ac11b84f515361afc11b8a9b0c6e16442bc860313524d3432d46bd8af20dec21084270846518c1fa81232a8e1af235fc6350c1e18dc2c8857906f610842138423269a196c2ee946307ea048caca86bd8a52231446886730aca07cc3af89ca8bbb262c4ad81f30bb9196e2bc837b03e2196c25d864f08160e9caca875502d2622232dc421084e10940f888c3097623243af8529025e25aa2bcc37b046e109c211842514da2a142ca857912de1af44e8860f2b2e2974201875f0aca234c3f189530f761f0435f84eb0c8618d44d285e90cb51afe11b8a850af225bc35e89d12b2e29741bd8a6d0b2a109c211875f0aca1f8c4a9981511ae1f9421284e30df2035c6658a308d7b15e44b786bf03e608dc542837b14da165421084270846109436588850c9e19cc45386bc8d9717d41bd46bf89ea29b235ec16902f623142458a5d0a5201fc1d4992e8bbf05a406b965c8af308dc5428579134a07c41bd85f7025e10845368595084e14a42ef88c48ce7109c2efc425111115e61bd8237150a29b42ca8421084e177c2bc88d3118e197e2fa85288af308dc542837b14da165421384230af2159c4e8816902f2183c35e45df8c060dec09181352e2a290a2eec1730c9d12ee21384230ce50dee1bd84bb14fa269411b8a850b6e29b421285dd13a207cc3e2863701c65ea427f85df117117762db852489770dec3e484bb0c1e0dccab789b28977197c1bd87c9084e108c25d89d513ba262cb9483f52e1e271caca895d139616740bc8403143221dc2b344bb8f921afc9a684eb0bba180c1fa970f2c06565425d8a968bbb13ac21184250bba038c27145dd83e622e426884ff0bb91afe1bd87c90d961afcb1c89b28d7f197c35f817308121f241fa86372b2a16442db857914ca236c3f1875f10f2254c3df8a190df229444938a368d7f1f24b1c89808d0717e4327465f8f920dec11b89b715620dcc2db89df0d9618da25dc40d0cbd0dee35f837b0d064d3427586cb09fe12ec4ec46cb881213ac10f46bf86f6183c34187c9269a55d420e84eb0c0212ec551468386f607c411b86bf15622a5c4c086830c76277443e81690bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c52b8d951519087e11b81d31372181c10f8385a8c62a32167d261017e031419686e6843f08dc0e982cf13c210244dc83bd029a05640a28385043e2ab21c2c23703a626144dc80c501921342167c23703a626e41de820b02b2295c0a6898502ae051400f8591014a2ae431f8a690b5209dcb2c80c5089a2ab4bce8a2884ef08dc211842501ae0b8c13b8a3a814b082c0ab80a5070a0b3c03b856e8b5308dc3e095951519134611b8a2914ae108c5079379010e090c88280711e710ef611b81d31372181c94f8a8c856b1844153822e83a717bc3e181d284db4c0c2b541d3856a074c27989a883a70ad413689b70c3a23c495781d301ae25342d482b5084e1094ac58889132e07ccbe2898a84db187447892af0bba1bbc0e980d7129a0ad42d4801f0846155c26883bd03e6262cac595770f76265c4cf87550aba062c943826d04d64adc6f744d189a223ca2d4c2b512b6007c2d289a8818b02fc062802a89b3084c1e1965a894f108421387432b8e4c8c29742b5803e0ad425385990b26166c4ba8a972e1e29b2253c7c30bde109c2128a8509b2129c95084211c1e12fc2d444d9950a17bc2108427084a2a9c27d84d711e223cc44488ad1c1e13642548983015a5c3c97f90b68b5313dc70d44d98b4a2a6a253c889076f23c449142b5856a1f0c2f78427084a0edcb8782132f420f0c1f187392cb61ebc49f888903e627421dbc2b50f86007c2c883b7094e0634b2d965f07860ff420a84d900ee03cc05082150b9a4e243aa87bb13ce255a26cc7c3084e108c212858b0eaa1eec4a88e151a95129e2cf8591094e49cc2e585cd13aa1f0c2f78427084a07cc204888512a2209cb8544a7894e07cc4ea44a78f8617bc2138425111224fcae38a48876f0ad43e185ef084e109454b8a7d2e1a27740f9888911e20b9e279861c856b007c15a85a505ce16842d28a9685cf1f0c2f78427084a0b9c0f98409111222144788951104e1362173ca6d094e2752052c6110a16181c0fb822924ba27fc15383d301490ad63e185ef084e109427b861d11e2222471c87c712dd007e00f82b50b521f0c2f783b70c76194436786510bde1f0c308896f081e2a741ba983701ae260433b896905ce25ec27d861711e24abc0e946518f8617bc2138425292a16d4710463b876e17bc3e18427084a1af432f94950bde186c47b88a90842108c31d865131ba275231dc1230c7610842118e0f1c421504c6e8a968cbf17bc3e184210846186c47b88a931ba29b21dbc7c30cbe2a9c2f78427084a52541db80f70dba289417b8a848cbf17bc21084230cbe260c30d88f71152637454d465f8cbe277ca4f8a530cee1bcc558465f8bde1af232dc4092c9d18ee21084270bd624944da45a9856a007c11b8ab90cbe18ec33289e103e616a44c28237141e0e6432d45a9846e5c3c05185a88ccb0e444f8465f846e197c33289e0843f13c410f4665881208dc3468a9e8cbf08dc308866502462a34b86840f06ea26141158ab502d2197cc0981c88cbf1084213865e8ccb08dc54686518c2210842118a9d081e42dc050822b06de01348a085772279193e1c2822a8bbb108c21284e0897706342da814b1549129e308837486f7144c0cb814328bd0ad611b89b90bde269411b89b905ea129c4cb42778df2562c45d84e883a7108c21284e2803f177400f89a50976262c1bd81d308460ad4365899f0eaa0ec40c59661071603e413b899b0cee26cc17285bb132e3a5c32845dd803e08dc3e189b88977007c4d281d306f607cc32784bb076205a40bd8755133e102c2ee41d3803e08dc2f789b8803f0dec332801f03a61a0c38b8421084a29d427d87c30c2e12c44798a1b115a0fecb0684a88d07074c31dc23715190ad621384230ebe5eb4abb41d3803e1c5c11b8421084a42dc05681d3155a0ad42efc4f109510ad611b970f156a108421388ab115e253446485270e721d0c52b82b51b3a1f04abb8a6883a7007c85b970f0e2e074c38b863b09ee109c21285df0d0627622efd4630b96108c2128579081e177c92e463ba16e02b421084270846109427d84a9115622bc45688d11112232447989a703e6149c30b81690e721d0c3e08579056a271a0e9c0ad0842109c2118425154613ec25488ab11a222242b381f302d218ea00fc717084210940918149029a052c38281d3015a083400f8703154613ec25488ad28611c0e381801f846e2ad455684f1003d1c1611b8a8d029a29d4091871714fa10842138529118e23cc3e184fb0c2d074e0a5814d046e074c5568aa30e0a29320e9c14b029a048c38b82370842109c0e98ab514ae14a43a188c9128a57542b8c2f71451074e94f85cb029a1c5c213842509f6074c2b8868383e636c22b8c57113b9074e207822b02d2074c0ea868332a21c8c7534717846e17bc2fc8aac8e23149c99195d48d7f0cb42bc45a9846e2ad42d48a568ccb0dec35f86650e2207cc21284270bde2214479970f0c3213f453647118cca5c3c4e886f3829a084c93086f28e0b1f0c33b46658d7e1994304870513ba494c9308a2314fa518c94f813d017e0cb436b87c324ce28da382c6bf0c12527c93087038bde108438185a90e86383c9358e2e8e0710842138a4328c6048c29484f732c5199633286be8df75f34478466583e618242f7864f02f6527c21284270bde2214479861b0f82) (ReplayFast.packedGroup 6 0x2b424784cc887b2eac77c881f11621d1433b8ce084070a546dd4039816e13e42d1820280072eac0018c17007233841798caf024b6284b91411585e63382001c00309fe2eac30787c51be2109c2c88d3f1a6a5c0c0978089103220744a68813038e05a4ac584f519c242ec7d684150a7a4fb2001cbab1a76007c77c8823129649bc39c80b711c61b4c36c881d1026207c4588819255e25342fe81f1150213c42488dfb09c212a4281872911ca1f3c218851b112234fc44185ff0a96000c09281150b2261f421e474581ca02dc27887168e7f04bc10e472f81323d1238bd24d2dcd020607380810e2e0fd4aa780ad05ea03d439f92530e5e2fd45f280e5052a584443087e70602307a39fc73f0e5f038c3e59595034e40b4a37808909ea1cba39fcc2317ea5d7417b8be48e5f0bacaa281048e57206c17547178102305c20480e30e2d032637580c92b791c5e69a80892f4d19deb9886768d3b34ecbce86768cb3547c97f93a08103039c301860f06e61a7420a88eb199608ac075865906ae32bc67f80810f82190c27584ff2ade34ec69f80b909221d0caae408186e6180cbce80811a751a7607383730c1e180c670869d0f82190c27584ff1a6a34ec24885f92eba32bc21d80ad30e622e4456956f095210cc69f469d86e61a749338cae8d7f0fe4261469d86e6494c35e8d3a85ab17f4a6040e785aa039c6a142d581ce2cd435f80e70d3a0b52283c01f0e4e1cfc47288e711d21f643b085070fa91a7636587170ced138637a87b90d3a138238bc01f0bde0fb43e1892311e649643d886d50f5e23d440988f7109a1fe416584f715021c5c67f8c6b010e0e64121966502160a3414880af0166037c34b89b11a6a21143ee85a5322205b413447178bde1f0c1f6892311e649643d787b10db61b5447a881311ee2134478894d2f3a34ec635801f010e0c4439c84f715021c1468e84031bfe1eec37a875911ca24a43a285a10a760e5c0e682ad06ca0a32382d64907f20c141d195bf30722bdc19c870385c66172373c5a532211b3e95289228d7f039c35f82f30d971f0c2f784b919c11afe3e18bab2ca632ba327c4fd17650da617e95a081cf0bd416a80e719e2193c5a282f706d11af6c3988bb2b150da666283ed198a0a541fa8407156e1f1c68a98d132a2565464083911a5e021c12182fd04ba0a34423888106d2394a327cb451782028c68a85fd2982206442d961d0c9d1a36479892281cf0bd40734683ae463be465e468185ee2c22073c2d501ce2c643e182f724ce2c22073c2f7156e17bc3e3868107ea5654c6887c3222a13dc71c861d22ca23cc39080e7188e30e462a8c61080e6352073c0872fee039a340cab709ee1f0c2f7861d11e61fec34097232cde3262340c7c30bde12e45c5467389ee08b216ac2d50ce6350a33bc2f3195d19ce16a8c170ccb1f0c32fc4f70ca317bc53142d585aa0bd46788c2b2bda193e17b8cc485ab0bd416a463b860a568a2d4cb5917ea28545f242d58c9e0b5458c87c30b510b5632782d50f860bdc1fa87c72b2a069c31d90d1104e05c492c8cd7194a318413980e1010e34a48288f5111da2472327c2d507ea2b945fa87c317a6021c3e395951ea262dc60642d585ee193c16a8acf16322c242eed8672e450b5617b864f0bde1f0c3e382d5034e18ec868882702e21fec5d0965719490b563e3840b074e56542ee83c507c60fc4aaa82d510322e2ca608cce8c9f2b945ac8be50f8659542d28c1e8c7f038420289108c774c1c9848cd68bbb10246458c3901c2021cb7b84fd196d16a6c3283b685ab10240f9930701c20a54ac9875505a915c6aff826f00f251822b7c2430726467a268c0f932621982261c6032a96492402484a6895f1f14ab744a78826130c05093a881d3124498380e90df24992226c6030d69109e2db8960884b180427f96f2884717bcae98421a546362a02fc2512ac2017a1dec7c92b290dbe288823c83a71a24222401f83a60dbc00f85f1084e1094b358a8e86df1f0c0e942dd8f321b1c186823c84ef0cdc3cc86c705ba08f211bc7670ec608f20e9c237151a007c2fe81d2843f110c0ae420d881e0e94b30818b2a8e07941e282f500d6018cb7441d3846e1094213801f03e2222440c96430ae1007e0e98237003e1f1c546401f846e074c1068985046e074c5468425084e08dc0e9801f13c207cc10f8ab51a9621744dc83f52c06551c2068a6914760bdc5148a0f01c21372106c1d3046e007c4f0821f156a083452b8a8d084a109c11b81d3003e27840f9821f156a352c41389b907f24c24aca8a68841b17d42108427026a1d0c29788c503e619ca00fc23703a62a340e982371372083410f8ab5003e1644210840f216e4a7c2e5925d045604641b789850b2e2ae4b318a6904ee1f046ca995114ae4b9c34082f705ea283cbff8a2914760974121918884ef048c2fa823703a626e42538a5702aa09da1b7c23703a626e410690b7081e4a7c2e5822b02324974b0181490f8209da106c23703a6087c55a89b9003e0dbc091820d151a103c2fa83851572165c4c292732c06295c3e084a6870b103c308864f15390dbe11b81d313720dbc556860907090dbe0e98237015a087c55a83bd14522a3411b81d3137202f4061801f06de1afc55c859713090ef62fa82370842109436e84af1162251cae995d50f82)) (q (ReplayFast.packedGroup 6 0x336a0cbc611082a4974115819705c521de2f7884509ee187447992592b8e12e41798cde8143494c1fd821310ee02845fd84218bde305460982998842571a050c299014121ee28586051b5d061e0c3802a90f3061c09e81e890ef60cc0a594cb2bf202f401581910b6a2a92422c3fb0c0e16b421d80a52491146605e80ab0b9e10ea0c0c39503010286438965f0b6a0634050877b108902863ee85b52cbe063430885192fca07b4c5d813d0056028421d85cd294e161a438c5b50fba597c0c6983f163a4e2403b85cd0056028421d4519a4a612ec43684d90bde0e44b2f96630b6a035c0c688710a321dd4c1f938900ee17349ab843a90e3346466e8c6704ba0b6228cc51905fa1af4669451989f61af466f84910e86019cae38edb2b6624fc28c888890db33ec35e8cc8908b07b40f480432f6d0b6637c82d92b1520ee1f3972c906b006c00781629067010c91b483181721caa40dc1290a79202633b890a900b1c6c8b24803818600aa0e4c13503911fc614f983911251cd639a811f0a291f561d194d28fa3021c1cc81cc89af3be495284d68533105414c83fb0fba00cc36b82e3065a3c2492e4033830604f401944a98f8e580a08bc4a905ea045a198c04703dd045e08b8003095219b419847cf84ba449a198c33103fe045c00184a90b7a4d341d887c905ee1c8406887d10f421e7c9f787d501ea1f3c7e547d58f92183cacb8d950eda19246a8433189520bd408b8003095219b408b800309521f543f88b8b17720bdc19847f18f920ec42de83f52a9e55e4aa3813d05ee1faeac096b92c291f563078373081e2e2c5dc87c92c0a55d4b0083f3177a2e5c3ea8b7a8953000c08b84a90fd51a7627f95bc895312a42de8df0895334ec2548c1708121a743e087f11a7616f430196230c6633fc31b85d509d612441798caf0172557439c8743270e34fa3f8cbab0fdf0fbcb9644a99a7617e42de860f082a497406b849109e21a743e089fd2e122eac69f83ef016e34d421984a9116a1ff441181072ae2082403f8cff024663c23f6c43309511fae08b80030fd62eac1f78ce10b7a1f14cd480e5146a34ec30096ff09fe107460b93072bda209c65787fb0dd65b9c05695bc8fd7045c00186030b7a1f1420e863701ea1f3ccd492f68fd305440f447e78dae175409e945c8fbb0fecc6547db8f0a07ba3ecc0c525411f4e1d889f08d974a24ae34117822e0bd4167464f8a7a1d1a167cd43022e000c32787c3059e197c60b42cf8bde10543e184f70dda23cc92c82f3195e5944ca08bab0e72527c67f95c71a7e16ec0a6962f270e143c167464f9a86045c69d84fb05e632bc3e185a98bde187495195d2822f16a4365800307621f1c32780a319e234541f4811718560bdc66282950fa617745e047d3814634541fa95471a5e0bf44d54117814634541f482f732a233145e082952e4602d408b8c808c9f000c3e987c30c9e0bdc3ec8c8b2ca213f467347d98bde1f6c27e87d88fb7307c98388270ff6595c65b47d98c3a5944478986517c9193e2f782f70fb22d645c5930724ae23c4327861c8fb31f1c1d8970f07ea4a84aca949f26f244543ec82710caa19243a998308fb344ec8958279188e2f4c63080e130851f4e3e1840f07621f1cc0083c520ba2adcca882f722761f4cb29867319151f4e5d08b9707262da23e7c0e301ca2fd22d4c0030b521b2a341c5cb2e9116a63e987cf05ee16a46788d4d17823314341978f040516a63e885a901c613dc54a871717151f5ec338ef88f9f1f1c1d8970f07ea580c1e682f72f3663443e78cf11a9a34546628d4f0fab1d0cbac47cf8f8617bc89d87cf222a1f5427d8cbd18f2090c68647d5a2ca187439088f122ee495c1439307188d1f4e3e383b1081e0bdc6ca980132a20f14068905d0fa23fa43e98d1519020e4c69747d38f8e1f443e18ff88fa31f4405c80b716f51f4665e80b517711b2e3658d428f9f2fd4611893917c91cae27880e30e551f36983882b0fca61ca3dbc0990fe90c0605683008f571d2c3d443818c060e02017c0892ff1007e00f802e8f53007c4d84763803e66c23b0c01f2e3904ae00f812a8e97007c3ee4747803e239a394c01f1201191e00f86468d03007c4724677803e1f3a29ec01f0fb1146e00f87d086635d745bd411585360cc2040c3fb0985000e040800305ea2cd2040c003166a039c58c8081084a2b940708115159e0bac41387fb2e461a02040cb1901022cfa08ac37307ea2b940f9840501c21f2c37c8081167e494c58483ed052a36d4a9d961110c220b4aca821b06c22caa040d75d0d01000e040800305ea0452272d43903490456073811509ca10942fe82f70a36038c17588270ff65304b9197033096326466081230ea2109c2db85d527f5146e5fa8c1f17ca03940448f6e89cb039c08a82f50a7a33ac2728c23260e209c3fd82f70d05139627282f70a3514f677c80b71032495c27297c31df22064957987317e913963e5860f1b2a0bdcab780d102c213947ed451b816a32f2272c12d025e344208ac0e705ea045221ec5f50e865f5a08ac115084a2d645c582f72bda2dea08acbb905ee2decbae82f51715000e04080e71756000c3e0843d1a7613fc31b85b71a7e34d4b8180891032207c3fc92af1a6a2eac08a8caf016a5f0208ac4ff0c0234d437584f5022a039437c810509ca) (q (ReplayFast.packedGroup 6 0x337243dcfed22ba457c8ad910712c6091243bc3e9270521b63bd87930b15210e23f8a1c901b058484b46cd8d9a1e62401ca091f751fce97199108e6f172c9d947338b4a25e2049c50b0e5e1c2c049472f808e010c2a6470b80da01c4ad246e5a69e161a33ed2bd2aca0e2a2aac0210026628c15a4519846e162225cd80709720a04a7344b9a21609e4890429b81ca36d211bd4fb0b0907060db8f0e835706ac7878f3d03823d120d0c74d1b250676066891e82cf0bdc0034163a7de2d9a077d8c301de058a067c7330cf9030613581a127cd02ae01584210155026e14d8518800f1f0c003409185fa04b4bcb404f890e11ec7c340078122033c060809b009e001a067c2f30339030604880ce81370bcc04d40a187de059a04dc5ef0122067405085b50a7e026c44140a1800e02442f7888b0972028432b80c10eaa08da25cc86d0a7d0c869528ef8833b03d418d905081230bcc0488007033a21ec6ab42378bde13dc46d416792a2059c4ab419d8142001c2f780910b6a220c0c9819d046e0304372423789fa187c478894d0eaa22aa0cec8830b3e222a050c0a109ee17bc30e88f111e61fec45684b906410246003819d014217bc29f84f70c2608dc2aa8091010e1c8c7a146fb9322186a372c0f506364122190ccdf17060c8466e433792b24a94b81419d866e1bac24c80070bde184c152994d110613f437287930f1e06742aa982526fa022c97995130fe51b968ac91690e161c748b591670d22377c3348917121a5b3435d808b0e5d0cde27b8613000e653419b8501101a456489f878f22b611fc04c8f428a23346c68c84331a2d0c6e07180e517d906762da809881ab1d3c36387a081231844048819d111102461fb8091123e6314021831a818f459c8a094c7229903069c48511031a162c45086eb075e03043cd879f0e9e1b1496a823d001e1b942258707248d03060c6858b11424e2406385110dd6532c06a864908aa112c43b80f301825f1a06ac3af06a21bec06a83cd0499031e1fb824b018e053c18d46fb8dd608f496386e5001e1c2c4214337888a1a246e2407b8a16161403d93aa819f184c28080ce809f18440fc85ad0ea2142c9fd860532de23bc0008547066e013a373d7bb1ea5147624884ef09c50dbe32f8b50864317c40f880b7092256b428e88f8845b142c2d69672800f13dc11680a1000e08de2f7861d11e6209492c87fb16a2135c6ea8605182508b627b8007046e16d41164237814217bc003823711ae0c842cf82be8643209460a4237a2b20bcc2f788d70b3e209437d422db29a196c461404f892a0a9c006c5ad045a62d2003c0070a1618440fc85ad2ce6003433a938901aa1d5420a804f11a5003600382f30019013e30283370459003605085ad0a1618440fc80010dce181437583370bce1254b9e83c3079e08b4c5a82a70886031c006854d009e0b22116c5ad0ece08da006c443018e132a003c4f7000e02842f7800d11ae0bcc2da87230a7e026e04480991ea1003605085ef0c26001c2808321031a0bcc46b800d0c3a23c44a6836f0e6e0f5497e87bb0dde1d5437293890b161e7c3cb8511257a239403884551b7a026c1168c4086df1c8c003400d8d8e1b14006870727121b941b74321800e653415fc72322e1001e05080070b6a058445b908b0f0a1e4c8b09131064233f45c8812f163d001e05085ef0c3a23cc92c87fb11ae184446081af031a239c20a8007100648b415f859f11a9239e050965b1181001e2f7861d11e649643fd88f1129a235c10c83fd082a1eec40187550dd61c7c2c588d51b824af42cf9107238a001c13e92269183653446048a39a662e94c388cf88ceb063430886749087112c923480d845a336a003d0ed0aae48ac2c588a3257a001c8e2880d108608ea472d2c725aa1954324876711c71d4c3cb48b782c2459445b909691a717bc42288da8dcf17bc28585ad2ce6211446983d50c3a23c447988f5129a1fec40987bb0eaa62d40b486e71df2612c598812d19f51b9e5c88b9b158e0e5437348db8c3a0f54b7748d599fa2ea4b738dd111a9235e6998ba5313a33e246ad107015a5f6a469cd3109ae2e92461cbfb182a131c56e48c182c242348ac88b789fa0f82457c8af116e11946cf48b7a29e11fc7a048afa27a450c2398f3e91570f543dd44c59b46011c262487790ee030401548a7a38a0d648ee48a3a1da162c9158365257a47120c9ca33257a064a32bc3a30cad227e44f958691431734a68489fab5e5e821c7c305071d21de43b802a913b0bcc07a489b98de187a44cc00528391ba6b2089f91b7e479a1eac40732950c6ea1483d531e6127215fc6e90636162428882bf0ea61b143cb4543882a150a366c6490ea50cde36686e4846f142c19b8237088265ba43bc58d2899211627e98e8900719cc11f45138042144caaf41878322061a37dc67317e5108605e88028143197c05042998df6187211fc5ef1992337c14c8cdc814302844229253182617b46c588f324b222b4210850b0c0e5ca42d6843b17f602b41f487af0e7208fc2a54421a4a630542108bfb24a6304c56e8a2d1822022421980991e7d21b62d09170908b21dc929884530660bcc436484590ee2112444c06b045121160cb9253108a17bc4368889111712e466f4889a4a6222425c8cdc911313dc3098a2d0a0244fc21988838972) (ReplayFast.packedGroup 6 0x23c44a6957711e6496427d81f7032a17b4127859b1132230c20983050746092c997983905da5c141a58349033e224a058c0070462045c0ca84fb0b3608fc25884fb096a23c44a692af0922138425a88f324b223d440988f70ff213ec2cd85ed142e0fa407b87af0da61ea46188087073214c40e68131024e05dc3a580b10209092e27d8882847f12c4648419b832a001c11881170b3613ec26b98e6832b08c41258007022e166c25a88f1129a55dc15b823f000e045c1fd81f70bda093c2cd83a3060a607c12682d108260a7415c9315033606542c684212cd2174421d42d183ee0b4427742b785e6138c669423f85e6001c2f68117096a23d440988f1129a23dc3fc88f324b24abc27d83fb0b360adc664823f145e181c1f480f70f5e124427086d30f52310404383990a6207340918127026205dc10b874b015a041606e8104856f001c31d81168497001c1188117056e17b42cd861b11e22534abb88f51026161412584d71735092e01884d716c100c620983a3060a09341fb81f9053a0ae4a788195033605a49748087038e048cadf83470ea225f412580312cd116162f6859b0c3623c44a695770b0a147c5cd85850a3e104c2d48b608c77166c27145a98b0a147c2cd83e901ee1b4c2f6861b11e649643d7873d0db2268427d88f5102623dc3fc88f1255e253404383990a620734093813102d205dc113849109c2035c3a38105016214f22c2c4d7172114261d1863a856f17b426b82b6846308c428442498ebe5712118c007022e0bdc2c284fb0bda166c30d88f5102623dc3fc83f50f8e2adcca8916522e263443ca83910f1a1c3c38d8781222a45dc8c1917f22f6005c118866f0d221b243ab86470e521f7c48686bb0dfa021c12481ce8b0b17b40038117049e166c30d88f1129a55dc27d82f711de23dc3fc83f50f8e0e9ca3f89010dfa2f5c20399550f7a1d542c28bd9060a03e4330842900f24d84c0e45858c3623cc92c83e90b0a1eba284c4fb0a9616a4284854b05ee0bd42cd872d0df62adc49c8b6e8e5b12c447d46fb8bda186c478894d080e1ef42f6861b11e6496449c83e90f5e16145ae45a98bda166c190861a8b0b185c47a881311ee213404385310732357419182d30519152e00381168a1317b40038117049e0bdc06887c711f1141e66b930917e913be5f684e38bda13bc44544378b361bea15bcbab16a2093e20482b680f71b14bc3400780f6241c59887c3000d06663938761126103063b5841103ee0fe41d18377060a5dbc3ea80c1265e08f40cc82ed2e7e093c0158349033f0a7c19f4007920e2114483807b000e138c0cf8d19080617bc0b38cab086e1874c8f88f311ea1d5492c881332821ce42838d390b42142406b8c670a3b021c44d4509882a5fa40b4836718cd141e28586070e6216b4435854b02ae519c1d9879c833f3d4c0cf876b108a035c6338087113635742c898b5320d138e03d8907096f304c4228650886f241c0b3807b19561f0cb298ba6886b530467d4367810e0e5c0e6436196aa53045ff425b90722dda0e4cb052ca22b2a03dc7c300f5044e1ca81c880f713ec0b3807b120e22aa03dc4ef1206001c25b81130b520bd40b38c9d02ce0bd42f6861d11e223cc47b88f5255e21bc92c87f91152204c6ff84030dde647c3aa807b195a096c1cb8c3084b7285c12d80871861096e2d087590eba1d544638611082a17b42ab81cd039e05a40b6817506c23614099822f01621d2c06b86f10a0e10d4452851d086e241203dc2f50c22105428585ad2df21614c5a807b192212442278169072a0fa417e84e306ce1ebc06b825b0e720bbc14f80148227059c25b800705ea044a25bd6631205044e2f68557096e145c24884b50b5223c44798a17193a2dcc4a692af0ff64964b358dff08060fbc3dd84e130961ec439686f102261422484c8b12e61240e3e18902920f0bd400349038bda362c4818167000e23cc92c82f52ba62f72481ca21096924062d48bc291fb104499c48ef8b522f6a44cc4b117b91ee66bf87b884e759d405d939481d31ed400b409781d22b52003c7c30bde09cc339809702ce001c477882517e1025e00387c704e6059c3398c8901a2025c5c34839a9823252139c4ef000e059c44c84b511e64964478925711fa23bc139883891df0fd447748fdaf3a23ee26b8b6c91df103c30888ee91f3239c7fc48ef86ea417cbdd9353156e08ac9ac820e91cf02e4c7542bf857e4562460cad70b4a2fba372c6e50b0922662f688c0907320e41758bd68e6702dc05c8b6c825304a40e3464f89fa1cca055c58d01550196032864e81230f9c048433f867e2262472c6032b9d236e2c989b491af165c72a458f8806163a46ac167022d234e035891e86ef10441bb476387de2a623b0c6710ec110b62c9842c8947128c6c0464f8d3e1d8a2c7c17914310f7e14383de868317fc1a040f78f8603da217c1af085d0e76143839c800f2114003452d825a087221bc1690a4e14b428181b10b1e113c2454435886e10d432748c3aba6327245bc3ed2cea02ec40f88552c5522ae59885a9160112de2f7861d11e61fec25b8b730b522e9a25bc4b7116e34e2284c5091155001e00387c3110523062038a86916f0fbcb3a984f1959171e3a1839505fa04d42e348ab8db21d1a445cd7f2b15222664380b919b9220e3398c870b52)))) (q (q (ReplayFast.packedGroup 6 0x45c3e185930961093655b949f170617c43e19653190e093446a8cd307aa1d7cc8f836789fa336a073c4f30c3a1d8c479403191de00c455b8b0d013a1f0c0738b7f06ce333c2cd965505ee320a1b3c8ef02ce594c64140e791de1f0c58683f50c12240408b929f0b3602b427b853b187900c64778cc91622027458886130bde1f0c1b380e70b36045462f8cd311e623d44639259102614a40188c408a530e8c18284130f8617bc0fc8c8731b6595447080f717061ce436883f90c125a6c57b95bf0bc6337c09185050a5210c426788fb01890d9e5888167190e18443e185ef2ca61bb45c188f711ea1cc43fc881319be168449080d706ce08a2490c02f19b50d9e32b8cd302d20d9c6204919816e02d464a40c7818e4422350c6a1122f60aca30407580ea5962489c5f103e214142c9842d15d61592488c5932ca9229e45390ec920f230c30b4905b0aa0d32461c8f111e6253492c957711863462481c79929926472480c385120d23eec1d9658870b1824a3183850429178e2f1964a91f355dc59348ef8f8619ca086c08909fa043246cca07198d0c1e47985a50c35047e1838147023e4fea15cc04126cd0a76abb8b7081430284abb424d87ee0ebc0fc8413060a2844126829d057122de0a595f92e2a030c05e85cb065a08a4c3081e48fb722ac9cc87da9157527cc8195f88c3313dc30c48a58c0a1d8a44dcb2d0ebe2d1244cc2fd07fe629c9eb4893880a5662394c2c30f311ab630286ac8de31bc437a872885634dbc158488b8506414a443c17b305e5d02441c18531290a3e1f487430bea0a3c28285952b990bee1f4925905f51fb636895bc83d716ec1d481ea85af123c2188da6851f1d0cbb8426184c20b5c348828e809f013c3f64839878a51a23f8c3c5024106b6009800f035910de3f8843705020a2c7b84437a3a209fc7db404f9072013c21b483988ea12042418f8a8fe3478c7bf828323711fbe846907f03723c3a3f6d9471f451bf637e8be68fbf2f9c37e8c028faf046499a430386062364c0a47bd87524172185c30b028256aa089c58f02f2165c0894761880e587a3aecc5705fa318a3acc25526f91cb600d800f31e91bf61218bd48df7165c4f746d9a6065d02369c4912c511a061218c628cf3104c82e463d8a0a221cc0a463b831a17062da81ec89df04fc0a7802a89ab1f2c53b44b5a6ba5cc21a5c0e501c62b5a139cabb02f62b12054c6030079025e05482f7015209cc17a80968213183caba4097812e2c1458a829509dd025e04b80d10696135425a85c115822b5c36e860f156e0424aba8b0d0e862c5a25acabf15aa183c55b957502c212d22e0c0991dc61b7445b8ac901162af226ac40909aa1fbc56044d589aa1f5c55f40978f96180c1fa83732afa565408b80970b825d7456b45c189aa2c3c589817b09f21144248863c89df13bcbdc8aca89df0dcc277409795f613c404b40a981520bcc2e0423f847e5c9a2e0cb3104e602a458885f90f8a1f3456e860f092213c4c3988b90ff622b477c8ac70c0610ecab780ad165e1fb459945a98e8626ea2c2c3ef14dd02a6139858516622c0405c973109e21cac45a8add0ffa02a22c6c2fd14b116165988b112eba2c02277d5ed15c109ce59b82f704e5138eb3a8909103d09ce59b82f5166e138c5738273156e2c92139cb0b16360a5459b8b4107ca1b74277827315a113be58583e506220a541fa8631165a101c57c98d105fa02e41218e012a5d138e5858b1b1682135698397ef040502ee05d95e12ce912d657e9893160d10de8f9922708fa3e9221ad90b112e356a1b0cac7166604e458f434b817202dc55f433faf3a2cc202bc67900ad096e0bc8173181109261248b95026a2eda124c12d025e342a08ac59b08061d7c08a85c12de102762f7809c822b55dc0bc8248813b1f0c04e811507f207dc0588007022e166c62f824f11e223cc47a894d24b2204cabb825b156e346418283a308260d2c65599410e7256fc1a4833f2e0a10dc3f88cdc869700c4633425b800e304c604892705ee2fc45f0995532821d5439c80f90cc264c46ce41158162001c08b8c5f11e22534abb811519f618c467a411598be23c44a69577022a34641fa82f70f8e634462e98b11941045662f88f1129a096c3188cab0c6204541cc8c66822b166c1f480f70daa317c47992590f5e18c453888f1129a55dc47a881311ee213408a82cb18ce090c04387d1051a0a440bb869729ae1ea208acc5f0c6223c44a6811484b70bdc1798115ab16337204ec5ef0f86152c62f88f324b21fec478894d069602c404e8ab7174e55dc9378d190e720454b918caa813b152c62f88f324b21fec478894d0b3602c41b087c7086a2e54abb83e9173e03dc3d782f7074e1b4439c825b013a1d54caa82f5170d027606887992aa22ebc04c8089013a3d9221ac2f72e46096a1b0c435174d0d2e3e1854b016217bc62f834b11e223cc92b894d0ff60d841278c1307e21424abb8c0886c359e41b0434b849e2d52192c3f12b290c0e0bc875f24f50b4612e90fe8227602c08942b78e8658f2058c7c3016104561fb81f908260e8c18295bf2e0a0d2414e824d067e0ae408a424b82f2135211fc82d12ae6052118c0ad1b09067e1cf948e83371e4c3c8918c832b0c0c3404115822a4c52082c3bf064902c60cd80b107f2001c1188117096a) (q (ReplayFast.packedGroup 6 0x2ec4bb38cb4823b23cc3fd8c370183595c5b04083929a281a011c02306220bcc26b40238f86020c3e18022805307cc30d88f124ae102497d96f105d600a49824023818217bc18884d7124e008c4128adc822b1b1c28440c18f8603042d281150046197c60840c1818217bc30d88f324b223c492b996103e6045418884d70812093c97d96f1260a0bac3aa869902d205ac06b81952e525274c2e8339023a327452d8d1b07da23840cc80f6832b1d5418887d524b21fec64e8b9b032a5b9c15496ac823b1044135838e81830454011823517ba17bc30d88f324b2650439c8023293a5ca41fc81f70c3623c4468831109ae30541328c0508220c141d180c1023a305c14f833904d6572c2298169135d0996011949d0246186c47a881308065bc40d48089182108d608a85ef0c3623cc3fd802317ba595c5a841a9af32073a0cac69924b249bc393925907de5ab49378235110219c436481948337035c28e415b87d64e54c9f41478852607208fd32b319d047618288fd000a0d2208ac311124e135a011c7c30622135c17980230107027418884d7124e2c0404e833e8047047418884d7124e1d4420a81f900460e8c0ad8265022a247417282e11402020a08ac31109ae1054113831109ae047420a8751124e008c1d1815b04ca52bcb9c8147023e06a403c819b296e020e0418114833718142a88159061d051e08e831109ae10543a8892700460e8c0ad94af04ca1e4c3ca82df0229008e3a88415028e0d5418283773072066c01582e3044e497414f837b08561cdc13a844100461c7c28487650f35008e3a884390f424b14011442b8e321c54394437b8e461c8438797650f310d563a88147082a056c13282e306f5051e302850f028e047c1aa855286f7105411384150ea2056cb9c837b296e0d54bbb811f005601e4177870d0ded0deeb9c841502b61814b94830f819649742eb830e82b71814221815b2562154c25093f884eb175c39b99372fc1066e302844302b6066c2a9850d04e9045608a8c6a86ab52dc2a0834c856b642c21a8897112a246a132c751082a07e430885ad023e000417182b525bd066e221815b2fda5a9208ec11d013a0c4426b892705e60cfc580411d8132066c18884d7124e184c08e86110b7e63ec8b8411d83360c4426b89271ea2099420a81f924ba08ac17282e106aa280408e42df882a07e47a8917705060a24895911505be28021aad94922e24b5c3ca91570a7645da132c31109ae066c04c861304ca045c2df856122e109967a8913b082a0b2c308925d05ca0ba4895917f04fe016c34d826511fe242c27b9165100a1c848bd8ddb22ed066e18884d705e6249c26583f906f6045c38287230e3e1c64215811531f6542c3c9831109ae1c14b24837b082a00041aa819b01d603b4170880686ab115c9f4864904aa46320cdc31109ae61743bd87870f260dec08b9649082a1db4a5b819b06aa01e430a8657051248ec90a856321e9195e7d98f2f0ac63e5a08acc59022a2bba215c31109ae132c1fc950b0622135c265964905e61c7c391870506f6045c30987310856195c3ce85290eb1195eb24874f0eb110ae309842b09ee195c7d19773011255249f488a715d91cc61bd85be8caf316c08a8af089971c7c18884d70996195c18283a330720bcc20a87230e325d7c398982526fa0b94a5b876d8e6e4972398c613085616fc15f45618b361582265c71f0622135c17987310132105443d87230e321db446097390196132cade94b724ba0b946be487b8622135c17989270c261cc404c841508561c8c38687190eda2304b9c80cb099622dca5b879310f63d140808fee916f4c3445b878503562bba460c22704564d9cade48b7ae724c3406589048edb128411595bd009a1cda398c31109ae10540fc82cb0c22065c92e87230e3e1c3438c82e505c21db43989825140235f23b6c8d32e551cc627b8f4322b6457c8ae911d265a376a382c305082a07e41fc870505db4cbc17641c18f120d320d9c1b303811c26abb8afe8ac3164c2cc8b38857f13dc15f453b88e6319215ac49505690dee20a837b2c920b8cc2e82b48a531934324876c8a131b14384871529e608f2283c6c504e913ce95986e489af1f0c3398306866f027459a43078f860c1c126c24d00620cdc17b84b10cca2f5c3e18b4b2ca213f45f744bbb142590a258c3f1075e052c254952b216d0cde3e1865f00622fb2126c7c3049a0c1e2f78031104a2fa2126c7c30062093432f8ad6849b00c4126865f013a0fc42f784b116960cdc5f98605060e230430d44b18f8e0fc4b2484b117ea0454aca8bea896307dc2f787c7075a0fc4398816717e62f5c2d0895911e6496447087390962102c182876b25d253c41a48dd90f3112c60b387c7075a0fc45f584032de21d54481841e860f0cdc5f988f111e6495c28487630a0e04545f5424d8f86093458840298ac200a2126c031049a2fb404e8b830bde0cdc66f8605049e338466d8763060d09365f697290499066636a8198849b17bc66f84090b420c6cb22406380c6365a018c03111de093466482f711de00c41268cc92e1a333c2078c8309622dfcb2b8819129a0ec43e39801078a1ef446c44b191de00c412687d31991093655b824d19ba0ebc25888b7097512c61268cdd190e12c425dc4d7170512c61268cdd09f60fe410984bb19be) (ReplayFast.packedGroup 6 0x23cc18f831d30b5020e2f5830711b6276c478808317f10a8e06387c705460aa608b85b522e10a8eb2a88db11e6496405080250cbe14d214fd559295a07ba14cc3b10b810a5e5a9989d183908160718222818f081406380a1004a0a5c6558bdd192217b40f984fb0c3a23c4479925907d2571c3d78cad0e7216ec9c385032b850a5e2118205014212da0efc3e50486077a082c105055d0a2e45688c71a0d09960a6958727c6013444f420d80fe07aa102c3b701420814bf58bdc840b031c01280a1124623c492b97c311e64964478894d0c122fec2f795c73282305439c814d0b765e842a785511822305c281843109fa64ec1d484510b3223dc45488f111a21594b19848883bf0e4c1934185830a0c2a0a8c02504c9031e050836f018e04862f88824818f594c5ee40a1818e054405080c7022e18440c693ad09b213dc2f787550ed6647c201812119390546b868116818f031c0a884f701425c3c0a685bb041a17bc461861c832b16ec0a68607270e15343a6992682a3028437980c789ee054406382970be20a2c0ca83e70a3e187447888f3129a1fecabb82051942048c0ef428b852e031c0a8828a852f0a64063d651014216ec0a8829707621f1cc0083e3018e108c5d7429782a2108c5d3415189ee0a7c0a885f10c3a23cc1d887c705ea44ecc3a803082a30a7c2f8861d11e64964478894d052e028430280250b7621dc3d785850e72175428781512aee19cc64e8c870316150a14fc29709ee0a660128b6f01422dcc1f485bb07621f1c0638b74852f0a5c14c965109d600941d887c705ea00c4c6b8a02853313dc14b80a1081e16ec1d887c705ea600401883c507c61ef40638b9d16c60e4c89d40c78bde16646f980c70c2d0a5e27b80a1004a0a5c1f296510b7617bc30e88f311ee49643fc87b132821b4439c8151174a16645b082512c9a090c35180ad13850a5eb288b9085170094655851f192109fe11582270baa03b407582a30d5a079c009809482831b5c0a081e882a30544221805c83eb1244aae40a1814209fc0fa87d319be499c656427f89ee07d40508033129e045c01285ef04fe0fa40f2861d11e223cc4a692592aee1ec469386dd194509fe64b979d1a1507d60fa827f04aa045c050965f2cb60f0cba485cd2cc65c341ea80310c4a1d5436587ba84ff07d4050894f022e164c20a85eb03ca12a4422890683cb49b40c583a903ca172c0a49847042108361d498aa83eb028401981f52e1a0be20fac0a1022e0954019d2610066060c381832c8067105436b822b027a00cc2ea87f083cb49b40c587e683331b2cabb40a183ca5c340cc80a103e907960cc80a103ea17c4012965309ee1bb46608c9711e223cc1f3894d0ff655dc1028ca30246062c1d2966103ca035c03f8d5c83eb594c656419981422de40fa8ba881430664c4e803105160834050818b2cc209fc3aa811711b64a9c489428b804a5c34132d6531921028601280a12ca63262050c0250b2659540508c8e841b009408b89111921066613280310bd60834b8681990fc109964a781170bd6253c0cc861b11e64964478894d04ca59840c5828a84ff0e9413f428b89ee10b43aa83a904ff0b941c54265804a571c1324275aaee2e6a132d577171d095601882359b1a236a106cb7324ce2e0a0fad26705ea2e220efc7c704190766121974c8333164c08b40678b26019a0cac2f500610096188802509ad06262f285e2829f2d24b878bdc804b009432f8023029e12c45ee8423293e304a0b5c14b07f207dc182841105da35520a7c65f02d6249c0a7416b924e0094b298b50829f00945ee413f91ce463c5f04121aca62e6a08ec4f70531031e39c98f8818303044018f82818303048f2919e81830a1450491b4804b10541888023004a527cafc814b24e6596c2e581f524ba4d4c9cc804b31ee0ebcc8181ef0f0a1e248a4911522ee4df4aa494c722ad009601180c1060a062c01283a1308a49b4b3085d501d613bc0f481e502421b5c02287728183008c0c480c7032a1054b2d82f5022e0ebc4ca85ef046a1d3c0609541227645c488a8593023a0a1c13c9177052e44aa063c13f029e05aa060c31100461054b2d8117132a06540c483af0e721d3c3c19541018e030409f816b83a21b5a060c31100461054b2d82f5022e0ebc0c48195132a1ce43c1874f2a82031c3b780170e920aec2f781e9093a060c171872305de443c9f480c10b26156408e914f050e44ba060d1330c36459c14380c0818f011ca28816b2266459c8848287018d05ae2cc816a832b062401184152cb60bd408b859103b251442f782270c3603b447987fb11e2253401181df075e02548c380c1069a06543c287892ec213120c4c023082a596c17a8117075e26542f7826504ea07bc0f6813f029e0624171802b03320a7c12a913b1ea245c488a8285324509d62c8861b11e223cc060894d0ff6065413a878f22763d4413f82850d8a1b1c89591152a4a4f4213ad37d304a52dc9f488ae832b0654b738ba484cb008c20a965b05ea045c2f783af03f209940f781ed027e053c1a1833503120b8c015925d053e4d42132c5910f0a1e2430d913b1ea245dc14580c082d7164c0b542558e1a1c7c36f82ee846b0d34022819984aa5324294879c832b55dc64f80b51739030647987fb11e225340608a07185d047608e86ec82d7))) (q (ReplayFast.packedGroup 6 0xe546ff86f50f5234cc0449911039e05b40ba81311b0a02bc3a540ed89ee1f0c7a9819b18d1039e3e184c707d213dc07b86d514f217bc30d88f324b21ebc47a881311ee21346348399010e14c43e882430a3a04c4093817705220a3406e86970f55008e3e1865a802b090c7aa8f650f263d6a003c0650046001c0588b1e800f13dc1f485ef00ca00c43e1861d11e649643d795c70e72005408b80070cca0bd430481f716662b744358611000205140ab92df0a861254153401591e2253400a806500621f0c17a88f8802b00c417a84f700ca039c08b83e90bde00c43e1861d0ca223cc56e92591ea61ebcae380ed01d61ce400a8b3281cf00c407384fd05ea019459740e780620bd403385ef0f8618744799259043e01940118b0101ce2cbc57798b30132090c0458f38843f019401887c305ea63620f5c2e330ba0a9a073c0230f8608d458f40b185ea00c2033c2f30061019601887c3055100c63e180b10062019c18380e7016201942078067013a06bc477803106221f0c2f784c707d2248c5c488f30c0a49643d7873903d62e2c2d685550a1621ac10f996e83d701943e388ef01ce02c401885ef07d21f0c49188f324b21ebc39e87390f6219c436888f71152019c2638b8909ee264c207859b056e0e9c5c2808908a2122c32784310d6e08c43cc83990eaa09543dc40e781620194033809d11de00c43e183f50c12518c94f824d11da02fc08b86a11bba1f1c3188f51010e30fa032c06500ce23bc05880310f862e0c2f8966f0ff623cc1b3861c80cb039c033809d0c1206bc47780b100621f0c67083c70c22142c2f783e911aa0d9c643861d0b5a23c447988f52ce6024c66d894d24b2204c1ea8cd309e6169404487bb0f5e1ec41ca8f6d039a1d0436a806481cf019c2cd81eb01ce02c401887c31bba23bc5178367190e636c669861f0bde03dc20988f311ee1b4436d86d524b222a43d78cdb0e721cf4228864f31ba10c41188399064f09543dc875b10120d8a12ac6f11c9508c603380890f86166c30f88f5102623dc3fc809d01620c9c0e78123147a5a942ea823083d7019c0d788ef078d039e1f1806791de02c401887c300ce017c58c800703d6093456085f1313a2c5c30280e7162507ae033842b00bf1f0c46a805e80cf23bc3e1806703d60ddc560965305ee2bea0f5c0b100ce23bc01883110f8607ac12a8b1732e20bdc3e38afb26f262c457441eb8fa602c2033c7c311de0edc0338ac10be214fa033c7c300ce0edc05888ef00622e0c2f886ed11e223cc4a687fb2aee655c66d8cd302461664228818b30ea16ec1d481eb0cfa476a1dbc8ef00ce0edc588406791de02c4033803084ab1f0c12a80b080cf0d9c0338cde885723bc588433783161b02126d70d04990c1e367966e816323bc332830708562b5c3e184c717e602740588bed15ae0bdc5eb8bc531660cda215c8ef0cca1f0c02f82f717d9108e3e18add15ea2fea1dbc7c3076d0f8e929809c878f0c1c3e18b11098e337a033c7c300cd0ede95f805e871f0f1ca2643858f86001c0b3805e86f71f0c02f8b012caa2b1a1bbc7c305ee017a1b7c2f709610da614f910086ab1be4c3988bb30290d36c718caa82c7058c294879e8687155c2288f5b1eaa441c7ac878107661c3c96b92bd259a03b494343278b361fcc193433f852a578219cc25d0726401a19bc243010e0cd604c8f38842f4de4aac8216865b359ca568e3e864f166430c42778dc20b0cc248276864303945f9431f88ae563c32a86cc86270e4c1b4430fa6f25564108430bb0d2655a177c2fd052a090c1c9886285db090c14a83ff05fa0e4caf787a710c502ee14a80ba852f097414b42eb9692090c5a34077a59a552403b822685cf14142d442e18e86536a16fc4330e861c420cac1952c5d0aee3da8564856f37745c04235846a2cca154c2f300bd0a8e69c8d1b1a7e1244ac442978802221a13cc007066d02ee1f580ba84e317dcc11424d87ea24020a7c5f5056d048627b8096823b0fd41c240c7860e3342060c1af004502c6188824c81431264058409d835e0272041c3e90b8d015e0fd8512807700ec02b405f8182017c06380832e1e0284090811d09ee0c8430e412180be028406380832e1e2ddc08e84f7196618742dd83b10f8e23ccae48df2823b17c42f68b768143028409080c081430474050805f17bd047604180c10be2181408e80e7022d047606383b1010616ec06085f112fe23cc92c83ef0f5e1ce43e38df2818317bc041805f014220940a7405faca603040638083004a16ec3e3970f17262d8c02f98b0818317bc063808307621f1c2dd8df30e7265044a488cd05cd020e05080830182197c5f140c1818217ac41240c1810602840128bd9018e0ec43e3811d07ea0bd4aca8bd717b663445e1825d072646ecb9b82710d8a030208ec0a1004a2f642f58b491b4a61c2041c0c704f2020c25483fd0bde0472041c0c704f20fd41d880830142009460087c72b2a63445e8856f181509e604180a104f2594c32884fd176109e6b298b568107031c05080250762020c2c8859f0b260a5c1fa811709521f1c17a840b22766344bff9115225609e46278c43179a0fb4189829513550a5e05080830b3e17ac0128825052e2ff2041c0c70142009415183f509521f1c17a840b31a20aa41d885eb0a0a020c46d913b222a) (q (ReplayFast.packedGroup 6 0x1f4c03a8d1f0ebe02bc65880b1852a0a6a057c00724a60d5469e4075800e00c43e984130316598493683a901ae172cc5180af19620a546da8755066e0e2403a83c526ae0852057c00707f6494c95f843b249234f46a08421024617e4c3985050e8601ac45c81ed118e58fa00ac3b103160054b3040a58d7a34aa049c1f307d20bf41da974080630c442ab803101260fd4b8787cb2a8e16f49a683b10e42058a049c0310f8a16f4472863701ea175427f81950cb2029418d8093015e02c466f40af89d61d0c0578c8719ba22240fa40af8bea30b469886f90b2a1c3c83c409389fe1964052860307f6494492481230125029607a8c111826305418d802e812703d40f9831b0126337c66d80a519b9024e0f980b1012634c43a180ae812714140f98093104e4c1a058cc4b1a7102be05684eb0a0a17d42ca828f0a5641ac17088cb057a1c8424d87f918ce416483a8289020d02962ca84910bf2141417040a1ac5e084c0a68185018a063c0f3806f107100c600383e9062200c41fa970f05ee1f1c25483b12b2a0ff4c6880a117ee30a45f38c0f17aa1bf43a183931c860bba050c00701421d0c6778d2d01c2019a050c0a1000e33646468c4902f60bf43af839303be58641b540a1800e0fa40708067194e009414a8f671a564a84056809d85265d32012c007004900c60038c1919c607cc0708405006232c414a80671a3e0ea4050962f1a8214143a18f671a7a1824a2d821502460f141e1809d0bea1d0c46382fb1a960b5c29740a1800e306400380ad19c600c4658829507d262140038851317a0aba04ec82710ba5d5a018c00719c60fec10992531a8200c469e40938bea1d0c46392591a9614bc24d843c80cf10140f983e902f60bf43af97412be2209c41588290ffe217c43982cd06e1019641388291a96017e3f184db0ad500c62fa8c2c805f10cc2ca906a8053001c6248c8d2bce3362012c681194d008e14a8db4802b49b42e5929f2a1a245c19b877903d900362dd8022800f1f0c00380670049001e01882f5000e019c00687c302a1001e00680071721003600a87c300ca00a4006805f022e00bc30287630d1900be02f88d50f866274183802e80bf1f0c2cd859900ce594c581402f8f86594c583400d8052019400a8591000e1f0c2f783e9005e045c000805f0b4216945d886050a16248c41288f3001a2d4a02fc7c3000217bc2c880071592167c27e8acd0c3a1994302850b11e62aec006d25903f218443d792df0e72124c549800c805f001c2cd8599159100a60328015000e1f0c04e8385022e1664014851f00ce04840e44029813a001c56440238752028200ac7c30126005403280230be2186c47888f3129a1fecb37802900be029408b88a5005d02963e196570e1100a63e185f10c3623cc3fd966f11e22534003837b11f22352011c093002a00c417a8065000e00c43e183e90bde186c47888f3129a49643d78739173609d45639961022e09e45a8850b0b5a065c221996e802b02c4018841100ca00542f887c30c3623cc3fd966f000e0decc3a88d502ce00a42118b2f00ee11448ab914d0f2644ba00ac065000e0fa404987c30bde2b1c07b861b11e649643d787410e7a019c5b986d5002a045c011966316a100560038b730f86186c47b88a9002902860c587e90281024e00385ef00621f0c30d88f30ff6024cb37995730e20194b918b0705e20d82049c00700622aa417a8ba880bf0bc4018402f80be152a003c0a10126001c060802f0b36169408b824d19f100be01882f50f86001c017809d00620bcc04980c1035e32449c184f7124603dc47b86d10ff233e462698b301320224b3280ad055a270c3918f64805f024c00380c1006200bc2d082f519f900be050800700620bcc04980c10f8602bc08b824d147e33f464893830bde256427b80f711e623dc47a86db0daa49643fc881332821cec0528cf3080637fcb7886f50e8e33e4044802f0352037c06e81331035029604980a1000e030412684f70f8602947a940af80620bd43e1800700620bcc04980c1147e33f4648938312b213dc07b88f711ea10b436d86d50ff2204c3ad87570e8e3134043851d2cca037c06e80b30a7a05bc09440a581ae147462640a18126001c060866501622fea049c03105ea001c04e860900621f0c2f783e9012616442cd85a5022e02842858923104a23cc92c87af0e7265bc2a78c110886051430881eb0a8502860d7994c812700c4003809d05e60fa42f78609035e07dc3e1861b11e649643d78739015e000405084f701ce045c2d6850b10d61844cb78157028a029496f809305c612cc83940e7800e00c404e82f3015e0fa407b85ef0f86186c47992590f5e028427b873d0e8223d440988f71152030407386d5002b13dc04e81af0f8662cc04c801518ca27cc0448451064e123200ac399010e0052073c1af19520224c59809918620e64298832306850286003803105e602bc3e180a1022e16b415f40a1800e06bc018809d05e60fa407b85ef0f86186c47992590f5e1cf43a088f711521fe447892af129a1b4426386090142093c4e68bdd18221b5427e845131ba10c407380ad0166133c21f848f1122138433b40e7821a3042057c3e90bde1f0c30d88f324b21ebc47a881311ee1fe407b84c7006229e465686d50046305420a84f701ce045c30880ed1a36) (ReplayFast.packedGroup 6 0x93e0038d3c849b001c64d4241800e343a11ec007164908e60038d12846b001c5684231800e329a110c00717cd087e0038cbe8437001c6584213800e330a100c00715f107d60038c5683d7001c62441e5800e30ea0efc00717a9073e0038c628393001c63641a9800e2df20cdc007175906660038bb4832b001c5dd418f800e2e620c3c00718fd06160038b6a82ef001c63d4175800e31d20b7c00719d905b60038b8c82d7001c6784167800e338a0b1c0071a8d05460038ce8829b001c65c414b8ebe5ec20a4c3eb040103c6007801b01e210ea0a2c60324e6012a0a0c8290fc60482099c60f275259c41bf4131a4e600ca094c7a30f4a08f2093c12716ba02e45b24127816a02dc61a41218a0a165455040a5800e029466c41078b76606207bc6032e2903060038ca70ebe331203ec7430b2a1322025c015022e16d408680c1009601f2060c5b5029a5e8428582132c5e041c1e280bf01ee075cb0486ad0eea01c4c1f407d80fa005408b80c1129e0be2060c015022e01f4060410d802a045c2da804b000e01f400a81171962340469e810d04ca3502086c6dd2ac610f2018c015022e597c018965a8183001c6a08c191a0232c400387432f86209c43381930182347a083d26103ce516c05f8186818b1824062802b071e085207bc607029a142cb1785af0e5e227c43c81e903220312076c4bf2a3d037e0038cb1317a340204dc0070fbd01f617b8032807b16d40c3802b307e07b422a845a80670bcc00a811700661d543b5803d089a01960038ce31a3e1f3c636404f8b9a19d201ec015022e16d401e804b8c1a1ae201ec015022e00cc3b587dd07f6084c2da80f5013600f43ba941700c900f60038015022e061c07a81ed2e6e61340274033802a045c43880f5002a045c3ee85b50136061c450803d002a045c43887dd0136061cc1f85b51142591c1fd9249006601f403881ed0326084c92984470a02012c3c580648097001c69b804b18d902ae0038d3680cb001c6718d011832347c6a08c6d04ba03843a19062809f001c6718c191a3e31b407097b28097022c0274033829204f40554015802a00cc0a5804b081a527c93982f1075642dcb0085cb01421f6c92e404b800e00ccb11814b002a0ebc03295f9293e49cc2e580a1082a49749a99399115607bc025878905ca1fd463640a180ca00ccafc949f323256041d7801502d6052cb5c985e806700540199607006616f46f880330142180c00a8cfb05e6324435a8bfb021a33e2050c033002a581c03280330f8a23942ea85bd0c6e13fc0ca84eb0c061ad407b80a118222f7460a8c130b2a141407640a18aae041c28287430bea037c073859501da34643af80a0820f34cc07182a2814305ec28287430bea037c0738595014215a207bc06500661f1447285d50b7a18dc27f819509d6180c35a8557075203dc187810717962f74609824300b9041e0838d391a6632b4086c4b50409041e28287430bea037c073859501da319c228823881db17d416f40e795e634c206fc1f3195632a424895370409028607186d88067001c00a803305ea3402019c01505ea00ca02ed7312e2e4762019c007002a0194658805d1a3e028469e8033183205ec06f87390e8635042dd93871a6e140c3af80e308a209b4ba040df800e017468f801500ca32c40508d3d006630640719741104e219c060c1df18d9028600386dd017231b41598857111a5cc202ec00700ca32c40608d3d18da090c05087390e8635040a698b300ba34dc22084f5220e24d4b1740a1800e00540f28c1908120ea406f80a1127e495c95788d101c608840b480e7029a6242073c0071a82141469b84510b2a0aec63e40a1800e01946588015018234f4636824303ca30641d4855701c6039c0a685bb316634dc045845124c202840f7838d01d9039e003801503ca30643e080e300ca32c40608d3d18da090c1d485571a8210f436880e71a6e022c228926101da03de22b86a5063d03b67ac97b720ad039e0038c1901c631b412894ad2ac2631c69b808b1e0d037e003801500ca32c40608d3d0c12079460c84090752104406f893f24ae25343dd875531a6220c06280e3315e555a06fc00700ca32c400a80c11a7a31b412181e5183210241f487af2b8e170c6a085bb316634dc07197a909ea22fc3f29107105e2554351987b0441030600386dd017224244a395d5087a1ce46a0814d1a6e017427c8431095631b445a8859056502ce9b58253295a55449bc99530a52404477a9009108640aa032c2f3002b00540599623005e03041b983f52e1e2fa466681f30a0a58142058cc702f61d7c071821b00ca57c2060c0b32c460054664802f8166155c2de802f06e60fd4aa795792c0a4d341d8813d08160bdc27f87ea805f02cc30186b50166588c00a80c1005e2fec3718cf2818302cc00a96230b7a3244bae8df119f500be1d480b30b7a180cb11801507f6090492992bf2492063c97f81ed305a2fec0708cfd19f600bc67c40b3802a02cc06380a3800e028a059c015018202cc3e9836f000e33dc60180e12e8220ac42f82f71936137462b40ddae8a1eba060c6310167001c00a80a3015f001c6804075a8b208ac018c3c32e910056018844d000e01d4671800700ea00c4b87840f19de005466c96030f82066200ac3f500620054aa340a5800e029203ac0070062))))) (q (q (q (ReplayFast.packedGroup 6 0x657a0a0c14d025a612c40e8813028207941cc8986828304b4c25881924ae05342c8859d05224c14984821b02d208c49f283a7257a4f9a01cc03902820534027812d0b3a022414886112cc608c410d83952ad2103cc0241418c1e12bc0be860f00720c440d781610b22013c096896101a205042d18cac82fb183c01c8591009e04b418881af10fa55d43e4816902c218cc30080d1013206ac1c88141011255a20a0c965196500e6027817d028216c42db81a9022e00e4275971101ae21f40b4864503d60814be5821280731f2430786350c0207ac10280390427048461b4205824230d20f5c121186506a60f88caf195a19142fe814f19561b4c4624121825a04820bec04f025a0c440d7908d02c2050430784ae8283013c09681e502430e64043955b3095013e0d481411692183c0be831103d6013c55f8b730f9618cc2ff8b7516f205842d18089026a026478d404f83d606a40a08b490242597c02786b4824306a40a08b49040a1f04b84812116e508165bd8141169206a4acb817d053a254492c95c701a62de20f5cb73035207ac2d8812083d705045a48109035105f65b98b6f02822d240d4814b8f9236520a0cb73035207ac5bd821902822afc9a682f509fe2db46258b7682832d245bd8173024259e4071882b10521fe43f287e3028205f45bb820516e2052c5ba4205835213fc3e581210b6e0e9c13b8b75060256f20bed873042505065bd8b49035259e441587e5084e2dd41028b7682432de45bd850503521f2c0a08b4910fa10946ca816916ee2dbc2f98b750e8616542198527118a2344090414196f205f40a0821385ea2db20f5c1a90f96183417a85b116da5bfc3e68b768283050455f414788160e9c1f8830509a2051ca78414183521f2c5ae81a916ea07ac5bb86012afa2dec0b98141112507ae5ba84ed0c7d05f60d4934d05ea13ac5b68b5d16ea0384202808b2ded041630687cb0c021762052c2f50149031e0c2800703bd02ce40f881d10aa21a408240a58f8e0bdc05983f5014a61fc05983f50f8e0294aa382bf05ee0b840f580c704860e4c1fa98d107624402052c0b3000e0b7c17b82e107ea07ac16b80870146031cc6882431e72029448e80e3207d05aeaa383a5078a19e2059c2f7014602cc17081eb018e090c0b680b507d605ac15f839302fa0b5c1d885b506d105f6096988f02f905ae52383a7042502ce3e382f705c2028c0b680b32b2a0e9c1e282130cf217f425d82de81670afc06381eb072605ac3af840305ee0b84121816d016a17f412582d701660ec42b78ffd233a64acb07829323361dc4b5c87f485270ec417b81eb0e721d0c14982d90e2a1e9c8cc919085b30ec4c4142259b224bbc9be407b877601ec6c8421382da07ac16b80870146031c096839902df421479e811db06a61b2062c733016a2e1a058c45d1e4a06f483f40a79b9235840d88de480530f9414a82432ba20aba00ec39505fa1d0c9484007803a001cb86811d012e18441ba966306e60bdc17a816f05260b8405c86dd00522adc0634029826a00a2052c043008242da00ec2cb000e2a7406b840f0c2208ac1ba811d2cc65c341b983f503ee5eecb9e9789014e083c10a93590ba20cbc20f87c1014a0b6412e8376800f0dcc08b80150c620bd417b801d05ae001c05882e2803b0bd408b863105b605a41b9801d0f8203141da82be818b00743e082f70c62045c1b986f924ce08c46ee8303049a5ca4109401d86e60bd40628225010e0072112c0e503d50076072840f022e005431882db2e720bdc17a973d0b96518c08c96cf06f64a7c350837305c236540639559048600740a840c5b2a20e441fa840f06e6045c00a863105b65ce417b82f52e7a172cba5822528c604641bd80c500f25b3c94f86a120820eac0438f03076e09742288150876f045c318837308a20aca1d5c1cf071a07aa16dd46101ae0bdc17a8631022e00541b982db07560b5c003802305c50b6ea3082f701ae0bd4318811706e60afc11886f9080e0a5416d8861116631f415943ab87561f041db811702f20bdc1b9875f1bba55dc4a987e324f6084cb9492670499084e9338212876f045c0bc82f506e60ed63af8ddd2aee031c4a997290fc649ec14943ab822e05e4a30840f05ea08ac2e5929f122e035c2bc82f706e665441c8838d03d6021c1d681eb05c25564063838f84863c9a1c6c75f0df236d41df934a870b0a543af8db486f718c408b8015081e0fd425088ed28c21a0c115437782ee1af40f54371837a4242001c2f72cc60994001824f2f8620ac3f2836fb0e60bcc0b3436bacc60d8ebe1826480070bdc17980ab0006494c0cd4003814602bc0b380e504aa0b5440c9257255e0d8c132966300061be463e417d85fa04b40be436782ce09741564363a60e059a1b0c47b2536223a1aad1670ab6453a1a1c1730e7d001e003889a866f001c5df4327800e1d7218fc0070df9025e00380968637001c22c4307800e613217dc00714cd0bbe0038ae685c7001c58542e1800e323216fc00717ed0b5e0038b1a859b001c2d342bf800e336215dc00717450ade0038cf68567001c69242ad800e347a154c00718510a9e0038b428547001c696429b800e3502149c00719dd0a460038cc4851f001c5ad4279800e309213ac007181d09b60038c0284cb001c60c4255800e2cda129c0071511) (q (ReplayFast.packedGroup 6 0x21c1c740e981d20dd60cc88290fc6209c60880ab028a2cbc1ab811702e6038c0f980812b220dd469985970a0a352c26d856686eb1f1427f963886af02ac013808083335f0c6084163884602aa040c163033234c41ab849109e2336c94986f930e61af4bae8a5f0fca1f046548c1112aa27f42d880810f7e0dd408b435783320d5c1798ca886af06646988357106230421abcd3109e2058c301860f11d6332c07580e72f3a0d5c3e08cf92ade58b20ccc163000e553c05682f505ee0664215872b19c910ae0b182f7000e0bd40cc87cb0c060684abe815b0dc6045a0b1c0ab014a02ac0b182f72eba0532211c60d0f8216c4b7f441181ca0e32150c2a1309d100e2d888e2819f1e6c067879e87c334c4bbf8d348613048cabc83e0825f165c0978309309d0ff6192815b034e58da1bac75f02b506d622b86550ca606d219bc361176e02d465d41b5a59a006400d8d9a836706d404b40b188ba06cc05842f1872e33ca159c199186657b462142a783920e640574239847208d411e8139054d08e619b8239031d06665f78c1b2eba2f7a0c0c3752d01044e1fe8b9308222b245d28b6307320264043811302b60e9c79e411383322e9415984230f8218dc27f83fd172610445648b63073206045d9811305fa2ec4c5c8109170a0bc4201442388222b245b1808701320ff45c98399033216dc5d883e102c21d0c789878d1e4110465d28199269a0bd417b84ff170a013cbae8bae87fb2e940cc814b05ea0bdc5a98b852bda013a159cba5033210445a982b3174a06642088b5303022ecc2118ac92b2e056cabb895124b2571c1fe4423974a06642088b5303022ecc46b83fc882306045d984112f92056a208cba503321f241d3841115922e94192913b17260e645b1441183322e941d3840b269a58141e283f32aaa013c49f95d309fe2eba0c0c1990b6206045d281990c1a1f2cb7f82f708072ebc5a98831009d06065d281992cc6056cb86860d080606043e0956d0c66180417b8d95175e013c5b18b9307c20d8436e95e6880716c40cc4181974a0664b31815b2e1a2b240c083fd82122ec20c0cba503320604159c14b172500ceb11803282b7345c0ad8b9d000e301c15992531a420bd43e68cd48567056c5ce8c9f1a2e001c60382f52bda33520adcd17056617f41fe8cd50806327cb9180b5052a20640ad92570dba34842129307180d100e17b8d1687fb0bd468b43e3889243cc22343d583fe0f84c2543c7a7c20a0448a4063860a102c03142dfab160b7a1b5c0a3015e0bf41659755060e097494c829b0b7601941b5811680cb142c0329388833f0fc40cf43bdb0e24a3c21e43bb830a07d441d8176876b0fbc0f885f5016e12446fd84f12a0a190441184a286ef16cc0f3416d857609740b642b7804a0ada1b7c2af2ae6213a1b5c2ad02ce1d7c893436381c6039416f432986ca40c2167c0e502cd09fe1b08377043d08be1108007009d088e1368007031d01f61bb80b9000e09e201cc039049900762dd841504fd000e03e86070536028c05787430096095409a85e900060ab417e83e9072a0ca4304824f003a1b7410d8865255e0dba001c0a3015e01f4303829b00961d0c304824f04460b3cb31800304ca086cc0195d48447028c0578607053609540a788cf102e0ed40e4407d87760ab405180af0336088c1278605053661c440c925706d601f416742238b960eec15684990c16066c1f796df1032495c1b181c9014602bc0cd8413044609540968399010e08ac0b49568844708b4167841307de5b7c40c92af031608bc06b8223015501963aa806487770eec1a9819b014602bc17e83bd05360efe183929880fb0a6c057807d01550ef62e58605049e066c1f796df103e1fe405b84f130ae059c20a925d01ae1c5a1ddc2650802066c1f783bb0c0a5cb412743bb814602bc0cd81a905350ede24885de85c30394170425ba19206c4844424b8496096c694417d8bfa05f21dac1350b2e14c21d5c04b033617ec1d588571042590a1d5c2a501be4762059c3e5016608221bdc0a3015d0dde05c80b503290dd61528361016a2eba1b9c3690d090d361b0834d016a2e9a1b4c62300a2496a0ddd42f0c6506e61b481bb21a606e47aa41bb8376070c7934369a1ae46540db8f5a82531b143638128847304bc11c4361816e02e4027432f8a420d82181cd39016e2ea2180c3e703e20a5405a8881103255c2170c2e11e0a418413d905a85c30b8477f827d1df90b86144888a85b70b6c8e0827b23490b6e144828323150b662a087d685af4ddc58f42bf8ab2156c87e429d87865f4210ec21d0dd227e44974293ad22029a148d0cd0362423a125c25b02e2308a0dfcc67072e34620dac7ef036a06c40df90ca836b3d140da8f24843b1ba410e847908c23e6210ecf8b08da47aa109c5cf28c900de01b95e8840b1d441a041ebacb635a44a1991c83430fd41de41418b7a1e8201cc0390282013c0d081eb0b2216c42db8be505ce2f8a0f5c1a117be1f14027812d062206bc31b84ff01a204fc7ed8fef02c21674ab68be483431f1418881af03d616dc2ff956f2ada18dc2ea84ff022e05cc102842915264dd40d0420581a2013c8658fe30b3a59fa0f5c04f03521f1420481eb0c6e13fc41d8cba83d7102409685b1198205cc10e41a9b14261c20a0c039009e0504110417d8812) (ReplayFast.packedGroup 6 0xa611881e506260932010c0210156017c2db80690e72017c01080ab0052044c04084270baa183c9fd819902465612040c029022617f40348739004202ac02f85ff03e234c4b718ef90922207c41185c91162140cae083b680d301a401481130bfa0fbc02f80210156109c27f860f0332209c3fd92592dce1ecc05687ec80d300840148d3102260fbc01080ab00be00a408987c52ade183c60884092e59017e01080ab0052044c0f88d330bee017c60880691a6a02041f780912b2e056c06480dd0f82107431b860109d634c40738491195218f437c82f319b5032601080ab00be3044040860f0192258469840c9804234cc0348d350a0a00a41da8112812300a4089802107de020403480ab00be30443078d3303e22cbcc27882312c20f82040c02100d2017c6088029022634cc05581f101022cbc322970310460f82040c0210b7a02aa034c0210052044c0348ca90102058c2718d30810300840348ca900425e746988021004e02aa034c2f3004200a40898cdb00d2058c3a28d3080d3008466d802902260fbc02f8c111a66627467c806905422cba034c021015600a4089965f075e07ac8c3863a80bf008402f8d350052044c1f7802101561024034957d0c025cb4698406980421f14055405f881200a408980211a66017c1a18b2e80bf008410c805f104e066202fc0211a66017c0ad8029022617dc3fd9643195200a401087fb11460fdc1d083050156044c2de984b2dce568c09196e30f82523ca8986eb09fe659a02fc5050052044c2fb81f10ebe5c9c0bd823f104e20a402f888480af103c30798372e2221f43e582f5064a509a010c05700420204064802902261f2404883d52dce02b40678c931df2340c03480570052044c0108ef91a0613fc04040cf805202d408940918122008401482d50225024602b80c9164203240148113004261c459c809701021f2c27f96e72e4602b458180698dd656f44cc405780ae0084014811300d25c0cb9182f7196901a601481130042032459c96fd05ee2c0a02bc0290226008448780810f920812010c0211032495c064806916420324040814b00ad01a604087c900422074464881924ae0324014811300d259e40488bfd07de103c43e810902d20c240b08d05025e1bec84b827107221e9c20f837107e6313caf282852105024640c925700d259e41d680810296155c3e480c9179a0c94a3683fc80d301a408b8091010216c43e48021103e1fe401481132afa18dc30084eb05ee2464b328c4e8123020440c92af0296009c4938c1b30e62fba034c81924ae045c034930902b501a604085b10f920e9c3b5879f00d2198407c86a705ea5e1a034c76b01021f2440c9257260a05a40348090804302043e580cf2ada0082065c5190f3d0086040881924ae032408b8021012e109402bd7c315bd0086067805701021f2c188881f1162206492b80c900520bdc1d381090b6e59e45ef9731183613fc21382770e6e56f49b58443019664ac48f8021034a575c0dc40cf81021f2c188881d1192032418480cf01aa00a408985fd012e2ce459d84ff0e860ef428284c90da214bc2c8843132cd035602b8081074e0c44064802902c20c2406a8399210903560678117103a23240a78c70819f0c44064802902c20204184805705ee0e9c01385b1012e06040688fe11fba02640e18ee0812318341d385b10ed61624b2388a10bc2033a02bc05702b6020440e88691032495c064809101aa042407497f5183503a64379257004e045cb93858f15bd02460ad82fd019200a408987432532024420c8af081ab02046a28425004e3074b938d4880af00a4089815b01021f2c188881d10d2032424c8097025a024439c80d50f4e203400080c9012e0c4401485ff01d2183492d836906e60574325805681d3377408b40d5903e22c40148113016e12b2064c0810b7a4d343e383b113d60324040934d076200a417b82f50e1e13fc3909561030203447f28ff11fd23fcc14386f9188503263e380810b7a4d341d883f10296580419283cd081a0bdc27f872101aa5dac159879f2c1e12e4c128345008a5e92050c4012e590206014811301025c8c40f8855016a0c6c1f5817503b20292040c2f7029900a606480810c12518c091929f015a0284929814d06360fd43e382f52b2a05440ba815b07260bf401440a18192001c04086092af206843e4925302b655f408b80a10ebe005c29480e90c6e1e043be95d9081a0264bb4937d188630ccaf68bcc81d313fc04040c9815602043228357022e02ac0a28b2f010230440cc8409105220b4439895706ea1f0406487551e6e1efc5258cdb0dde34cc27f84270b6e17542eb96f919f2163c0ad82c30eca1da4c76872508820f6c08a40c9833220b44ab8827182210240558145165e0d5c08b817301c607cc04080e90f7e08fc0ad84230abe1564215842d09d6134c6a58d33084e16dc0649037071e03d2216c42b06ae045c60880e9047e056c0558145165e05cc071808109fe40d407a889d071f1f541c7442b815605141ab811f1822038c215808109fe411a215cc1108120664416895701d21efc1ab81170846157c1ba87c1104e07cc05584eb09a6352cb1d442386ae045c608819901d20dd43e088290fc620ac3f280ab028a2cbc0b980e309ce13a427585c5117a159a1c7ccf919522cbc63298d70132))) (q (ReplayFast.packedGroup 6 0x2741b080d105ea03d40a8813f024e3b7c0a4817789e23f520a4c2f701a21f2c3908fd9013200740d78fcf073a3f1c2de87a11fae514c1768fd0824f054407a836101a213c47ea8721024e3f6209fc0a50146077c20383ba824f0224280821d05660c2404b8fd71fa63f442dc85b30cb9026e17b8057013a0d8406882f50116026c093809901723bc4387827d01ea3bcc7738edf09be4bcc775412781160bdc02b809d06c2034439080b981320b7c776409b80ae026c04e82f706c20bdc068832081370bdc051809b013a0294070805706c2034417a988c813b049c05180a507ea001c02b82f705ea634427880e5013a03d4202903f208e363c6e787210172412c14481e48273001c081810b015a13ac85b9971106603bc8cb4127824e1f2c062809705ee0bd4003954f2f160394044813e824f1f2c062809705ee553c17a800700ae049c5e2985917ad049e056872a818b180c1a1409d83fe5d74117405785ea015c00380f5018a039404e809705ee049c043813f043e04e413c413f864a553a09cd5ed0189049e61a95ed179d015e04e809705ee034402b81270635015e17b80c5013a025c02b8139027e051431f413980ae0bd407a82f701a2314c062405785ee031404e809702720bd4b888333010e03440728ee30292015c40f87f9028a042a02bc2f703ae013c3e5809d012e613c16a8337192a55b402b4149813a031404b808701ca0a540a297f1021504e610f827f032a0fac073812d04860cfc0a4409d85ee04e410f80a3048205dc12180c505ea039404e800707ea63440c1c0f5207d027606282f70272087c051824107ca05dc121829504fe027209cc0c505ee0bd43e5832901a20d1409380e5311a2d9417b80d10f960bd4069971110fa5c340c1840f00ee31dcbdd81172c0243ac07c8c5102723f7a1a2c2f501160d14b88970d081e01dcbdd81172f6e03e47a0434585ee03143e5832901a20bd407a8345027e314a1a2c0c5065b05146c743298c0600bc19640c585ee0bd40528c450f9603145c380072a9e180c5f880f501c60ca40978343802a0cb6acf8116865306bc0438325a7023bea062c1ff064a025c17b82f5018a034418d432585ee0bd406280d1014a0c863e583b1269a16f43908fef0f3e3fc4152821d1fd65594771431b835e02640448ee286170aa4b3c8829102605cc10c807b835e0bdc17a87cb0132022415c8f251e8a07340e381a7085216dc1c88325085e094403d937c85530054097817302b602640448f2484a70bd407a41b383663ec20f1cc1503c6308417a82f717e65d745f141e397a20bdc15484ff269a2b8c0138c2703c6302c1cb82f517e60c841c641e397c60aa427f934d15c6021c0d08b571ede0bd419041dd8d5664b20ebc3ef07da013a00fcd912ad64df200ec01d03ae078c0ee8df1003d04de450959e81b303648a79167047e450a00fc7c500fe514408b86c30eea1dfc1a0801f00aa0362098c04707c5036606c82a505da44f206cd14d04e2450203fd59f0b9a2284ab28aaa80cb18342c3886d0b9a18ca00fc355219900761d483b100ca0be41d783b100ca086c18d81d703c60e4403f804b015e037ca5683ab049e066c05a8253035e17f4059813702720a6c00e82651ede442486180d9003e05ec46e82cc80cb0bcc1d783b1000604c40cd830b06ce059cb9b831b03c60e4405782fd25320a6c0328f8104c901960b38065022e0dac3af912b0ef6005a18dc3b105590c2e1d881c8804311f4010430988fe0082176c47b0041022e0458020810b021401042df89f2008216cc47900410b5e23b8020857f120c01042b98b3a008215ac59500410ace2398020856311c401042a588de0082150c46d00410a2e2358020850b11a4010427588ce0082138c465004108fe2318020846f1184010421d890e0082102c485004107ae240802082c70f9c185415d82c6057206ac30501a9055e34b83c680c70e7c03140938802024a099c157026503c61fd80f083ab075416c402f859600ba0ecc57f0e69070e33f932083770fb415840838bea020a0dcc2d715dd06ce23a8020834b4eac2858236833306640d2903d06b241a20d2c35b0651066681790648303168c01041759e8e456c07f904a82c70afc87a85632475057687492150aba48820adc00709aa06840d3415181c603945e2414f8c1a06ea044c089004105362f9828a82970bd420b412f812e13fc0a2812f06a6025c92980070c060bd433180f50696045c0d390350ebe05ec56a802315ad051627a8020825f025c92980070c060bd4331834b022e068457f8b0f15b60a5437c876110c222cc08ecc7d004103160628361191104560f781ab012d044e0f381b28213001496d951309664b7a07cc451004103a6038993881cf0dec17b80a3049a02d41bd81f5010e60a407280a481bb008404482a5014607fc0d7812d01ba3c3ca1d8ee281bb5ed408e8fda81ab0e8cca2408d811a0082067c21d0041032615a8020815710cc0104091851a5d34428884880fb08841f6829507ea0c4404882750136634403e974d109e3804ab940918442024419287c124ce0292048c0a5044209b404d83e507ea01f4ba6884f129a565416587c105bd01f605692a100f9020682a82b91ff901a60c2818f04860f94a5682cb00fe5cdc0b682bb065a0bb48c9405f80fe029420284eb2ded) (q (ReplayFast.packedGroup 6 0x45c17b831131ae0bd45e28ad717d6090c043817900523c9a017c0250046015c27f934d084a0bd40d0802f00ce2f1456b8b4b04860e6409685fd016a02ca033c02f00460684012812500ae008c013811709fe4d3417a830b158100be01181a1004a015c013811709fe0bdc18898d7084a00bc20285dd00ce05ccb7a8829102601ea033c1a1269a2af402fc243028a441a017c025004606841f4805709fe4d34212802f00732b4c55d8243017100be01181a1074e009402b802705ee13fc18898d7084a5f645a382eb010e0e647aa802982ee443a012c0570046009c08b84ff269a10943e582f705ea00941d381a1009e00a40178ad517860ae4090402f8bfa28ac98388270ff661c4b738b07015a109c2db82770d3900a65eb817d15f5009602b8023004e045c27f934d084a0bdc17a8025190a2f5c57d83950b19009602b8023004e045c27f934d084a0bdc01280e10052019c617402980520e641c98afe80530384202802915fe05cc29680870f5a55ec027402985fa0a5a012cad517862f6c1cc84108047015c17b80a500460c4401c8025013a00bc14a805f2e1a026c060823100520e4c12e8875109a022c146405f814a00bc14a809d004a008c188805705ee0bd4034822101c2094c81f402f804a00e4011805705ee0bd402f809b005e0bd417b805700460c4404e803900be026c03483a5081600941f480a5220201e4027822101c21f1caca83c513565d6c18a8819309501e617a82f700ae008c188809d0072017c04d8069004a0fa405280b9051e03840c1405f813a009401c80230622015c17b82f5010200bc02f8069b1ae52b4af282512ac21c8cbdd808b06c63c3202fc2f7014a008c01c8025013a0fa418882f50f8e0ec403c805f003e02e40344079ae6e09bc03c98ad020e07b202fc2d1046100be052802f022e0c443049463027a1f640c883f5042e01f414c85b501c260b402f807120b2441c14290568103027417a80070ae202040f8816d1c0d020601c970d013a008c1f480a505ee020411880c107fe0bf4af183128103001c04e802500460fa405282f5010205b415d83ff05fa0e4cab998a7108e213c42e828d2e9a03ec26e4081800e029420382f700ae008c18883e9014a009405a82af109e55cc42b88212ae20a8cc5985fd04120bec429884b10b6027401c88011102098417f831903761b6c36a86470116024412f812b01b60ec40408f54813b009401c802307d2029402b82f703ca0a5404e82190136031c0e781f1016a0dba04ec0a505ee079414a80250072008c1f4831105ea077c0f9840501c21f1c1d8809d07ea5c3caa38187064e1d0c440884f10ca0abc19580ad016a048c85b8184804b00e41d88024813b07940c285fd016a2004bc640258f8e029417b8023004a0c7c070809d03ca0a5401c80bb0816551c25483c5030a5d6cc3740bb814a0bdc0118025063e10140f9809d03ca0a541888327314e6212012c0a505ee02740f282950072008c1f4831100ae0864b86809b018e045c012832703e217f405a83ff2ae60c044008819030e0824091875f11320ec4afd409d8072008c052805705ee0bd404e83b1013615c4bc980248137103c00382f705ea026a04ec2f700460c7c052808b065900e602b80390c12518c0528039000e027417780e10402008c17b82e304860fd418880570c12085c17a8099007a03d477e409d8f8e00f404c812305ee00e41fa80230622015c3048217000e029417a80bb013a0e641ca9595039d02ee0038311014a0e441d3807d080a03840e28171056e3ce204ecf55063e038407a8f0080731f1c01182f7007206140f28201016a037201cc09d00460c4412182f700720b8a04ec02307d20c44052805705ee0274c6b910701760cd205cc0b5017102ee08080bb030a02e40f240bb810e0b8c11a80b9ae9a5e3cb91409d80460c4402b82f70e36026401e8f3931665584aac82391e4637dc78f403d8116022410040238146008c05282f503ea08f404380e7024e063c070930710561fe409c4023813a0294017811700ae527c93092a1017e522409e800704da038417b824d00461d541d8803c813b029417b80a3031e5f64126409ba4da59840b597792f76172c9b387232f01015e17a82f7013a034402b8361013602ec052813f0f8e034c16f86dd0406215c44684ab0a02408438a9685203e0c24176827101723bb480e80e9202904fe55b809a824f039c11140d383ca00e41268097076205ac2b88339046102ee04d805705ee027406883610636025cb8882f52f76628c06987cb081e58040b285bd07625e9204dc2f700ae027406882f5013602ec3e58149024e05dc0a0836102a204fc7e683b92a861c920a0c0bb024e05dc0a4809b05ee015c04e836101a20bd4390815101323f34aa0868b0281049e0a482f700ae02741b080d105ea03d40a881271dbd052617b8057013a0d84068808b1dc60bdc0a480bb2a865504345809902831f2c00e81408293022c04d82f700ae02741b080d11dca05dc0a48ffd003a02620bbc2f53059052604d82f700ae02741b080d10176022c77287cb200a0bd4a2591070e1e1c848008fff05021ed47fd980f200502ee04d82f700ae02741b080d105ea029405d80a31fca5534aa894ad1fce3fc41418ee28177061405d81e4827f05441b0870f02ed026e04d82f700ae) (ReplayFast.packedGroup 6 0x37c79c40f381e2021c28081451e8503c600381c88083234c02094af044d03aeb3186030c521f1495a8643017b1c84031407381e24e84aa583c324a201d408c80bd0c1e180c4ff80d700e605a4091830f00d6025c00380891dc63ce479f82f90a4a03ac17482e50b22099c7a581c71022205492c87f9021613ac24f8643144e04ec63b843d18a103c609983fb041e10ec303831701e25fec280919705e603ca099c00700bb086c06f805d049d030e0a4815080eb180c3078074817b4b9c29c813280d701ac036883d123e4e82035c60f28b208ac03583c32ff500de92980070066025c0439251017a030c1fd860324920dfc1e983cf0c1e059409180ad0702130c0fc87c50152190c319956f022e13ac2c89509029a0e5c0bc875f006e072c1d9833b0f2a1e044078fb91ec621bc13e836c829b346466985111a36053445c9872806f3de415e87210a221fd47be817927d200dc1388f2a82cb234c41e822881a7034c063414b829644fa0adc35b002d013e34f804e82a305448fa41598af6563a0a9c7c10c561a520a8d20b04ea3e9a0a5cf4304ea452a0a4c149046e0a847c64149a3da0b647cd40e582a6151c00cc64901ca006496340fda2d23d2410e8021056245cc8a280fd22a1051e79f82d71e8d050678e828b1e2d04fe845908f040a3c3a09ec13f027a0b6416b8f7c827f47547bd830923bd04f67bc820523ad04e616c9142825f43bc16c90e4815702ac89f412b82563ec2096c795038104ae1509216824f4364798827b21b9049691782d91f6d048616b83091f4d041e0838121054a0acc7d841219f36087490b410d8f2e0d042948152820f3edc91c82b1243904160828fb11f1a0bb47db4105820a47f410e9200820b0c240109238820304047cd8fb1047e3e32080c10123fa0ac48f64101804209d490b40f585b20afc8fe40e993ae5162073cb61072e2e6a072c64b0882125a03cc0791e85037606e81af0f8a08e206ec0dd088a1a2402a97350492022416f8fad1f521e9c7d340dd80aa15140448f47088a1a240d7823901ba18b4b9a808900aa3d247a687a71ea1037604484450c92111c0078055258e036e7a282a51e8102067a380811e89030606080db228608dc8a740db85ae0a2c89e40cb8b96173406540d3825a039a063c025033502e605c82548183452c89f827122b502fe0a296f68177028c08640b9855a0e5405740b385e61b5c0cb8dc6814b0ad417340a1814202942ae856320d90296b729032814341bc83d855b207902760558f3e813744bc89882a11e79024e0dc809318b20e546264093a6ee0bc2048cfbb05da3e4a041cfb905da3e42040c2ed1e7d01f65b08bcb18b2319c1f780a080f73ed47dd82a51f41005600a811680f3456c184913e80c7018c79f8f4704e23d02034c0d900a20cc2033cf250ac63d02031c063228609d48a7406385660c2489e405f8c1a4b7a02bc5b50cb9013e11d8365126d00e6007844a805316dcadd40258052038c02b8023020a015c027802900be009401184ff084a0bdc17a807900f6102c03e830507e20e7c0c48063010600e4033872d033e0d242a488de80c7013c17b82f500c664ac034407d961a2b0c2ee8afc80f701e40148057022e013c02f8023084a0bdc17a81a7082e05ec1398b0f0bba2bfa03cc057022e00a40b98023084a0bd420b8057009e017c01184ff084a1f2c17b82f500ce18dc10980f511be4ec48cb4067885264ac272404f80ae008c0828117055200a602f80570046109417a8029069605440438067020a045c04c81a102b63c940bc804e80cf00a402b8023084a017c17a84ff0f960bdc31b8213007202640a880d7232e64ac112841b0f2a56541378d7c809f03945f5402980be009402b802309fe10943e582f705ea00a4097957904a6041410981170072013caec840b034e01ec0338079178501ee5f58bc502f20f02033c123052a0e145fc815932d658440f187392f062172027c3a70046017c014812f00ae1f2c2128025020a045c027808709fe18dc0d38781075a026479a8bf8809f0eb45e3402980ae008c014805f004a015c011842505ea013c03d8bc700ce2d3203dc04f05ea0bdc02b8023084a017c07a855707e20eb403e992b0106018c03d826f010206643aa8573012205e4033903b0df22f12048cad30f9e2b5a041c1a708524d846e1407d85ea015c011842500be03d41d6804f0aae01a40d3807b016a3f3c7e4807d0103019c5e4407d82f20d641ae912715ad01ee5a58385169d013e17b81d705ea015c011842500be155c0128bd917862f5c56a804f010e17f410380ad00d201e65ed8397071901a61f8805f00ae008c27f84250c020bdc17a840b060a051c0c482c30999019e7b79723010e2064c408ad680bf015c3368022807352dca3d82c711bd00be883910f1e7203fc81f4029820a045a012c02300ae13fc9a6842507d200940148067005e04bc01c402f80ce0094014829500ae008c21284ff005e0bdc18898d70f96017c1ff86370b2216dc04181e280bf017c5e44067804a00a414a80570046109401384ff269a00bc0d3811701c21774049806702e6052a033c12f158900a602b8023084a009c27f934d005e069c012811705ee0c44c6b82f50052019c5748b0f048605ec8614067822e0c2c011402980ae008c212802709fe4d3401781a7004a)))) (q (q (ReplayFast.packedGroup 6 0x155c75c8e29010e12cc2f3857b0afa45e487b8365047621044058e8301f642f483b805100e60d42005c2051c52015c00d8081017e155c06285750aee544c8bc90f1220e653c95e80590cde0a248e38365047620fc42092d91016091c741817f062242e4087800a817f01d401cd2cd0072115a040c0bb017e03ac96680398c9200e202bc097017e015a00dc09d018e12cc040814f0ada4b3422b801b31c905060a08f188047008c7cf8205242105560aa8f9f054a3ee20aac2b1043a48820a9d223040a3e82027c727009d020605a80c70a66053a037d331029d00f6040806f061208748a04037806e00f491e830923fd053e0a785e7014a00161e5800482930a4c04b40db9e5a3ca416b8f3080df01bc04040958852044a037d1670042450a036c0db043a0acc8a64069a8a607ba022d1d120fa0b4c9214043808a010c0a9404580de02ec069806d00e205242e680a502c20362021c06f003a02ec0d780950086011403490a5214642a449e82ed215501a62ab8069225a0cbc8994069a26a24f489740458176007404a804303d2064c022806f0aae06bc03493e90b0624f40ab816502b6055425c94e3106e4b3c8b385210599055618e832f050e4c4c41b887f223e055400b415b82ca450c8a083df02b644620b2d08f211a0bb4843415782ae426484e82ed2135055e881910b065e4422034c721003a02ec034406f81a602ec037870b294101bea89892d220a01bc496801d225d01be0e1892d229e02ec023801d2f4a19bc49681d1294201bc86481572235058e28d883f04d105863bb858a82ab0d6c1cd41538176054600680ac8067034c29b40038066000a0a7c153000500c60188002829b0ddc00140298052000a098c131000501960328002826f04dc00141499556000a02fc05f0005050e2018002804f009c001413b91be000a09ac973000504ce0a7800282530f8c001412386e6000a08ec213000504664728002821b129c001410b8c86000a081c645000503de665800281e727f400140f1a4b6000a077d709000503aeb59800281d355f400140e3aada000a070d56f0005037e9d0800281af4e2c00140d38c1a000a063c621000503162d58002817f16e400140bb8b66000a05cc5b1000502d62ff80028167183c00140af89fe000a056c637000502a631a8002814b18cc00140a38c5a000a04ec627000502463018002810f1804001407f8b7a000a03bc0030c1a18bc3bb81a480eb16dc001406b80d601d47d582d71f7101d618482d9246101ce324844a80d7480c7c8820523ed008e14582b31f550016001807500d6008c2de85b702c200141ee84ff012e06741648dcb00e6092203ac0030b7a13fc04b80891ac501ce1b08d8880d7008c00283d9069e000c2de85b72f2a000c9f685b109fe04a4a8480728047174410a80232e5203b4094806a80e74b34031406b8006588c04c8e131ac60c24713404980d6000a011c0030b6e000c2e892490c5a031441a85b1259a000c2e8821501da4924024862d018a4d6441a93ed004a008c031406b89fe025a011c3d307b21df43ca83890126008a02ec00300021f0435940239cda35ac13a8e6a801b1f1400140079aca259c6ba400380460724045800300ea01ac2dd807304ca00340518307000e007403b829f01be4402003c0070246000c03a806b0b76028c0398265001a079c03f82f300ba62cc08c407f83920d9caf48f3a800f01cc132800d055a028c05782fd060e001c06385fd0392612c0b1881901be216c179816706ce36da03bc1c91e7a0bccb9b8367222d01d60398265001a028c1838007039206bc04380d3076605ba039c4090392038c04580be80d7008c12a404bb0a65b9a020d819258d00f610e8021240900de0488fb4806716cc03f4031821a6592006c025001a00c41168117082601dc07c8099007a3d02006c00d05e600c4116818b002a031c08b8167059e1be40a2811d117222fc3fd87fd309600cc085400d801a00c41168015018e00dc05a821a806f5b9c40c885b006e059a006c00d006100ce091820c8063008c001c0a3015e00c40018033000e0a6c0639663022e09641734037ac3a086a019c0a3006202e4001829b055a0bf494c8007033500c605180af0146012c01880c705360ab417e83be8063028c02580c7015e0a6c0c980a5022d000e0518031053602bc0258255026a000c3a180332492424c10883fb058a037c84140338066059c02580af05361d0c12a81c91066021c7a695231e720bcc06f4033809620d412a826505960384077808927d63bea018c0c7015e0a6c0d48264803f4bcc37240078062028c00f860924a60c3c00380310066026401e81188067001c02540318c8a007e003801f006e00cc3018030806f007c00380ba803f0104051806b0082149400f8795015228b403192d701d1007e307804107f2552c07b8143000e055435f80b305f21084c1b82bd00d65ca401b8097003e64749a48089013a31a201bc073000e319c02086bf07f2552c05480371b8e01d2039c0a30083025c0398041011201ac3078007015a03c420984c3094e4ea411583c50416149402680d702d2164408187f7102607341c880ea81e30ecc0498f3c8083001c04b82a700820eccbf980f08083025c00382a700e601040798f3d010e03c2079c8d32cb2247a020c41300e6025c02080f28233) (q (ReplayFast.packedGroup 6 0x16ccae802e80b700bc00480b900ea016c03980c7013a00146f281b480b700bc05c945080b30024060402f801200bc05e805580fe0262017c07f0132051401740338942069c085930c805f00240a5402d85be06fa014c0291e55004602d90e9040a439a004c009017201fc03a802f0036004401680af012e0154058402d800a027406384290896111c32684b3011d00460178005013a031c0518009017201d40088413045600cc01684b30109004601780c7017201fc03a801100b263f2008c07f005e031c03a80ed097a544c01280b90102021c008800f094235ca043c02f014602e403a844b24d614a43cc4081a4ba03dc14e82f880b31284114822b082a5eea017c05700ea544c012807f001a047401787890efa070cc7e854527ea04b404d804d010e024c05484cd0baa0c34283402f80fe009402b8099005e0162004c0752a2602e403f93b9010207e40d383c907ae0d1c6f28dc91c060024705408d885e0122040c1f900ea02e403f8081085263f422380af0041020603f93b90bb60f442e983d700ea1c4c1c4877d0ef21ac404082ab0152029c0244081801e09ac22595bb088e192c37f80af0e4901de78d8f1d054a3c5a022cf2f1e520bb4798402f8112022c57740299e620a2c7964021817201fc03b802f004200a404b402180ea01dc0408061005e037c03f8021074601140ee93b1013e02340a0802901b9027e03a80770102018401780df00424ec402281dd074610bc0448140805f01dc9d8804503ba0204010837d004601d403f83a706f21e3403083532a260134086844b023e199c324864b0dfe0b2c04f8d7d011205d401781410d261aec486890b25b223fcad382631ee9027e6be8aee804301d403f8077010201849d89513013e0134354844b0c9a19243259331001a009416e83830f6e2bbc0a28020813f01d403f8077010201849d880df0052025cc8080dd027d00a6006811d010e040c26684290051011603f800d008900860108f42808b01d403b8725005213040224061aa26075403083f901a902162f3928503b21e62011c02324623ee41509220810302e403b807500fe12840d38103088d01de99b92d7019d01ce06d812f06120814871405f80f2081409c405b85420acc87740599e86014e7a3828b1e81013e0298153009e0a847dd4053a466484c1598fac809f0a2c0a94045885200ee05980a8806b158c7ca4021a11606f4898400b806a002c01080c3008a151404398fd009a56f401d804f015100ee01d80210016014c90582b12451014e01d800b057e04aa027c78f00690116010803b008a0a8415880752451011601d800b0042482c15f8075025500ee0058021006a3e6c7d38285025600ec3c78fc08077002c7cd80211f4e0a140958035018600ec026807531f900ee3e0803b010e0084ade80a88077002c01080c3006a3e6c7d38285025601d42a240358042002c01a8f9b1f4e0a2c7db4035806a0814150921c806b48bc159920a8043002c01087210069006e002809d018e54240288541097e12cc6f6814f0c9a006c08d80bb0a2900d68a882b322e500ce33f8075015e1112010c00b0042041c01987910efe3f048bc87070f6a3ef2019c0210016040408380af03c20452010c00b1f3602e4010402d813a031c2238445002219343258d7b092e053a010c0f9022d006e028811b24e2645a005ce29001610c400d81050042031c051809d005a35dc05780b901c206d2016c30922e5008600d800b0242049200dc00b32ba006c05c802d1f4e0084914401b8e3a006a016c43101ea06ca00dd95d01a6006c052808701f9006e05c995c80170164005803b00664af4039805f23a208cc02d801b010a057c21b951300a600d4cc180f1218240a422b954913ae5124ac7868f21f641f4022917906ca044404f816280374af48e88e29009e020496b938521f645e41b2823b107e210496c880b0036155c069856d018a3a0c9ea9513218240a48d993c3005a199c3248247258e0c4441a401b809e38a400d922f13ae03fc83e404fa57a47440438e2924720afc91784b3009e45e403b9549022e157487d40778d3e38a42ab80d30bce15f487d83650476210440588e91d060e1c86094532489017e0398059001600ec714995d25aa003cc7e805f0966035a039c05900164804013995c80b3002c01d8e29228a006634380d3003204a4008800f258e076c32484450a6e048a01dcec31d1619fc1af403380163e347db867f0d4a00ccb658448806719fc6bb8e2932ba4b54007844b018a017c2598076801738a435b800b1f1a35dc02b8fb103d63e9c01d8fbf28a63c7c01980870966013c95e91791ee201642ab80d30212179c0af857d0a463cca019c68903a61124008800f0d0e076c019403b80ae3ec40f58fa71aee38a401d91790b02013c357958f00324b1c0078128809f021c25981588077015c7d881eb1f4e35dc35b8e290e4e00ec04384b3257a3dc402c855701a604242f3815f0afa013c7994059822e55242ae8f32807735dc35b8e2925b63d7c33d8517257a057c01d8f1f0d0e034c00c4057817202fa005d1450112002a00cc0e525fd002e102821d001648a400c868713ae12fc83b80fb2049006610e8205001648a475c8e2901a604248d6828900ae02d428585e7096600642248011001e076a02bc67b257a4734076902501a6) (ReplayFast.packedGroup 5 0x4da4966958f08ae552400787970caa192412b875301de01f48c6801d0aba022c041401da31a011410e8126802f0ea400d80030012045c0068015015e1a1c00e80170062111a00bc79725b60ebc007804d00a24f3407c80170046008410e9219234642cc8df866b1282569a010cf5900ee3bac0108f9c804742d48d29019243e00861918c51016e2d7a00bc2db002d007634387750d12074c49a844901de631c0d680a102ba007415982a50cad00760ae801d1f2e03ec80b401d82aa08742ae8f2a803700740068009015e1e8400d80472b5d006e001945101b1000e00680e901a6038400181910176008400d92c708be195432480cb075e050a00dc01b0042000c06980bb0326003407485cd007e03840c68119004e009403e80c92a2635f2010c0bb001a1c84056401b8006003401380bb008620f405681310e42113c06c4003801a000c05d81ed001a0ebc0698119017603840328137029a1d9c0204011800a02b2004c151000b004400280090f2a4ef400d401180121e549de801100ae014c1508205229d005e5278f58802301d40048795000a4ef4a898781017201fc8838017004a015c011811700422bbc00885631f2a0a24904401780ea00243c98005277a02e403f802900a256ec225800b0c9200ac22b800500121e5400b8010805701840194017800a00243c98795009e1e0400b80b9022e1e342b187a7241d00a600280090f2a04fc00280090f021e5405c8075022e008401c8017002206c401a401b80f2017c0a34011802200a2002c0b900fe01d4063809d000a006ca2880af259a003c0da81fd03ee07ec0a497950055006e004879500fe00b402a80632772006a016c07f013200b40048781002e1e5405c807f022e019c024825b05660a42016c0090f2a02e403f807500aa018c016809d018e12840d3844b088e07e432684b300dd00b605c811700ea00243ca805500c603b406f951300fe0e8c1bc8d7d01f202348444009805a02bc004878f0efa1e2405c995d022e03e40a29213241e48443da920d0e021e9c9054009801200bc06792d700e6017405c8009005e01fc0128073019e4da409e958f00d60e2c1ae8b26805f00bc0388058805f01fc48f802d001204ec006811c805b002405c807f012e00bc040805b00760274016945100bb04f40db81471e8500ee01780b928a200ec063805d0102016c017807f012e02e403a81b51c1606dc6b0403b801a00ec040805b017200bc03f8097001201d4ac793690716092c08b817303c60b7c055405d800a0172040d2d7005d00b605c802f26d21df41c592eb289e01fc04b802500ea024404e979508ba00b46af405b8172))) (q (ReplayFast.packedGroup 3 0x35f2009cf8b1ed23e3c7bc827d1eae0cf4a8a86e70765001e95e80191aea35e46b2800730c61a4433486bb0d122434c9392d9048a003a000c001002a00da007cef11dde356415282ed1dd600647744009800a003c00487210079003e00180af0012025c00b800f088e01d4009872301c5004e08b8687057201b48b3400f80120014028800f0026000c0578097022606ac21481a306fa1c8c0698135026602942e88018802f02bc001871d0a8a0784a33807501c6025200ac01900f5002604c8003800a00243908003001a006c00a879f0f42563c03480c8802b006c0018009022e003400a80af07620ebc1d480170192) (q (ReplayFast.packedGroup 2 0x45c007834d05e607e439080010e36002c3d3870f01660c0c285822d003e005c25280b716c2005400380e70025005e68c8c6719ba097437c8f72801f009400180af012e3d1415c81170e361c8400481f9001e033406882bd05820bcc31c8f5304de005c5b082e11705005e275804a802b02bc39080c925b6) (ReplayFast.packedGroup 1 0x340088003015e025c0448001000a002400680f28003000c04c8005015e000c04b8009004a1c8c7a281810572)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39041 : (runProg 6 (evenMask 217) (s39041,get4 s39041 0) p39041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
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
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h32 h39 h62 h63 h72 h80 h84 h88 h100 h103 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s39041 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3410,Z6955,(R u1 Z3 1)⟩,⟨(R Z692 u16 16),(R Z4277 u84 84),Z7754,(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),Z5240,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z146 8),Z3589,Z7180,(R u8 Z146 8)⟩,⟨Z998,(R Z4529 u32 32),Z998,Z998⟩,⟨Z1835,(R Z5403 u84 84),Z1835,Z1835⟩,⟨(R u113 Z2552 113),Z6537,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3767,(R (R Z7400 u16 16) u80 80),(R u8 Z366 8)⟩,⟨(R u29 Z1267 29),(R Z4955 u32 32),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5603 u32 32),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u120 Z2867 120),Z6737,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z537,Z4095,(R (R Z7486 u16 16) u80 80),Z537⟩,⟨Z1403,Z5103,Z1403,Z1403⟩,⟨Z2232,Z6032,Z2232,Z2232⟩,⟨(R u124 Z3088 124),Z6835,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,Z7011,(R u65 Z28 65)⟩,⟨(R Z750 u47 47),(R Z4332 u100 100),Z7785,(R Z750 u47 47)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5278,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2466,(R (R Z6321 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u65 Z221 65),Z3647,Z7224,(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),(R Z4572 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,Z5445,Z1940,Z1940⟩,⟨(R u49 Z2591 49),Z6592,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z455,Z3841,(R (R Z7417 u16 16) u80 80),Z455⟩,⟨Z1323,(R Z4981 u100 100),Z1323,Z1323⟩,⟨Z2151,(R Z5663 u100 100),Z2151,Z2151⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6761,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z558,(R Z4145 u32 32),Z7528,Z558⟩,⟨Z1442,Z5132,Z1442,Z1442⟩,⟨Z2255,Z6088,Z2255,Z2255⟩,⟨(R u124 Z3104 124),Z6855,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,(R (R Z7069 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z883,(R Z4426 u32 32),Z7831,Z883⟩,⟨Z1755,(R (R Z5329 u32 32) u84 84),Z1755,Z1755⟩,⟨(R u49 Z2499 49),Z6352,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z283,Z3703,Z7278,Z283⟩,⟨(R u88 Z1135 88),Z4907,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1967,Z5488,Z1967,Z1967⟩,⟨(R (R Z2653 u56 56) u60 60),Z6652,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z489,Z3874,(R (R Z7446 u16 16) u80 80),Z489⟩,⟨Z1351,Z5024,Z1351,Z1351⟩,⟨Z2177,(R Z5733 u32 32),Z2177,Z2177⟩,⟨(R u62 Z2964 62),(R (R Z6784 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z581,Z4194,Z7599,Z581⟩,⟨(R (R u29 Z1483 29) u61 61),Z5178,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2298 45),Z6160,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3264,Z6877,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,Z7101,(R u1 Z100 1)⟩,⟨Z943,(R Z4475 u100 100),Z943,Z943⟩,⟨Z1819,(R Z5357 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2518 113),Z6432,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3729,Z7353,(R u8 Z308 8)⟩,⟨(R u88 Z1177 88),Z4928,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z5536 u32 32),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u120 Z2763 120),Z6714,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z508,Z4062,(R (R Z7465 u16 16) u80 80),Z508⟩,⟨Z1376,(R (R Z5077 u32 32) u84 84),Z1376,Z1376⟩,⟨Z2205,(R (R Z5970 u16 16) u80 80),Z2205,Z2205⟩,⟨(R Z3023 u60 60),Z6803,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z607,Z4235,Z7711,Z607⟩,⟨(R u93 Z1499 93),Z5213,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z6224,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3331,Z6910,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3422,Z6969,(R u1 Z11 1)⟩,⟨Z696,(R Z4292 u84 84),Z7770,Z696⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5249,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2364 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z159 8),Z3595,(R (R Z7193 u16 16) u80 80),(R u8 Z159 8)⟩,⟨Z1005,(R Z4533 u32 32),Z1005,Z1005⟩,⟨Z1839,Z5422,Z1839,Z1839⟩,⟨(R u113 Z2556 113),Z6548,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3774,(R (R Z7404 u16 16) u80 80),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u93 Z1287 93),Z4960,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2107,(R Z5612 u100 100),Z2107,Z2107⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6744,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z543,Z4122,Z7491,Z543⟩,⟨Z1409,Z5108,Z1409,Z1409⟩,⟨Z2238,(R (R Z6044 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u124 Z3092 124),Z6841,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,Z7022,(R u65 Z32 65)⟩,⟨(R Z772 u80 80),Z4351,Z7798,(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5293,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2473,(R (R Z6330 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u65 Z233 65),Z3656,Z7241,(R u65 Z233 65)⟩,⟨Z1105,Z4600,Z1105,Z1105⟩,⟨Z1946,(R (R Z5454 u32 32) u100 100),Z1946,Z1946⟩,⟨(R u113 Z2612 113),Z6604,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z463,Z3847,(R (R Z7421 u16 16) u80 80),Z463⟩,⟨Z1330,(R Z4992 u100 100),Z1330,Z1330⟩,⟨Z2158,Z5674,Z2158,Z2158⟩,⟨(R u49 Z2901 49),Z6769,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z562,(R Z4151 u100 100),Z7538,Z562⟩,⟨(R u124 Z1449 124),(R Z5141 u32 32),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2266 u60 60),Z6108,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u62 Z3175 62),Z6860,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3509,(R (R Z7075 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z908,(R Z4431 u100 100),Z908,Z908⟩,⟨(R Z1761 u100 100),(R Z5335 u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2506 113),Z6368,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z293,Z3710,(R (R Z7298 u16 16) u80 80),Z293⟩,⟨Z1146,(R Z4911 u100 100),Z1146,Z1146⟩,⟨Z1972,(R Z5510 u32 32),Z1972,Z1972⟩,⟨(R u49 Z2682 49),Z6668,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z496,Z3878,(R (R Z7452 u16 16) u80 80),Z496⟩,⟨Z1355,Z5058,Z1355,Z1355⟩,⟨Z2182,(R Z5768 u100 100),Z2182,Z2182⟩,⟨(R u124 Z2976 124),(R (R Z6788 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4206,Z7611,(R Z588 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5196 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R Z6174 u16 16) u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R u124 Z3309 124),Z6885,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,Z7126,(R u1 Z104 1)⟩,⟨Z962,Z4495,Z962,Z962⟩,⟨Z1823,(R (R Z5366 u32 32) u84 84),Z1823,Z1823⟩,⟨(R u49 Z2523 49),Z6448,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3738,Z7364,(R u39 Z320 39)⟩,⟨(R u88 Z1184 88),(R Z4938 u84 84),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z5546 u100 100),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u120 Z2773 120),Z6721,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z512,Z4071,(R (R Z7469 u16 16) u80 80),Z512⟩,⟨Z1382,(R Z5082 u84 84),Z1382,Z1382⟩,⟨(R Z2212 u47 47),Z5980,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3034 124),Z6808,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4258 u84 84),Z7734,(R Z614 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5222,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2329,Z6240,Z2329,Z2329⟩,⟨Z3339,(R (R Z6935 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,Z6999,(R u65 Z20 65)⟩,⟨(R Z719 u80 80),(R Z4296 u84 84),Z7774,(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5258 u32 32) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3632,(R (R Z7197 u16 16) u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1015 u24 24),(R Z4555 u100 100),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5432 u32 32),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2576 49),Z6564,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3797,(R (R Z7408 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1307,(R Z4968 u32 32),Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z5632,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2877 120),Z6750,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z547,Z4132,Z7496,Z547⟩,⟨Z1413,(R Z5116 u32 32),Z1413,Z1413⟩,⟨Z2242,Z6064,Z2242,Z2242⟩,⟨(R u124 Z3096 124),Z6846,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z7057,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4379 u32 32),Z7806,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R (R Z5316 u32 32) u84 84),Z1712,Z1712⟩,⟨(R Z2483 u80 80),(R (R Z6340 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u8 Z251 8),Z3675,Z7257,(R u8 Z251 8)⟩,⟨(R Z1117 u24 24),Z4651,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1950,(R Z5459 u32 32),Z1950,Z1950⟩,⟨(R u113 Z2616 113),Z6620,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z473,Z3852,(R (R Z7436 u16 16) u80 80),Z473⟩,⟨Z1341,(R Z5003 u32 32),Z1341,Z1341⟩,⟨Z2162,(R (R Z5708 u32 32) u100 100),Z2162,Z2162⟩,⟨(R u113 Z2921 113),Z6773,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z567,Z4162,Z7551,Z567⟩,⟨(R u124 Z1458 124),(R Z5150 u100 100),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2274 124),Z6120,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z6864,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,(R (R Z7081 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z930 u84 84),Z4443,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u39 Z1770 39),(R Z5343 u84 84),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2510 113),Z6396,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3716,(R (R Z7306 u16 16) u80 80),(R Z297 u72 72)⟩,⟨Z1166,Z4916,Z1166,Z1166⟩,⟨Z1976,Z5516,Z1976,Z1976⟩,⟨Z2734,Z6688,Z2734,Z2734⟩⟩,⟨⟨Z500,Z3882,(R (R Z7456 u16 16) u80 80),Z500⟩,⟨Z1359,(R Z5062 u32 32),Z1359,Z1359⟩,⟨Z2186,Z5874,Z2186,Z2186⟩,⟨(R u124 Z2988 124),(R (R Z6792 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z593,(R Z4211 u32 32),Z7618,Z593⟩,⟨(R u93 Z1491 93),(R Z5201 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),Z6192,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3319,Z6891,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,Z7144,(R u65 Z118 65)⟩,⟨(R Z984 u84 84),(R Z4517 u32 32),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1827,(R (R Z5375 u84 84) u100 100),Z1827,Z1827⟩,⟨(R u49 Z2527 49),Z6508,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3758,Z7372,(R (R Z348 u72 72) u103 103)⟩,⟨(R u88 Z1229 88),(R (R Z4942 u84 84) u100 100),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5572,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6725,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z518,(R Z4080 u32 32),(R (R Z7473 u16 16) u80 80),Z518⟩,⟨Z1386,Z5090,Z1386,Z1386⟩,⟨Z2220,Z6000,Z2220,Z2220⟩,⟨(R u124 Z3080 124),Z6813,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4268 u84 84),Z7741,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),Z5226,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),Z6260,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3359,(R (R Z6940 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,Z7003,(R u65 Z24 65)⟩,⟨Z724,(R Z4326 u32 32),Z7779,Z724⟩,⟨(R u88 Z1637 88),(R Z5263 u32 32),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6316 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3639,Z7205,(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R u93 Z1070 93),(R Z4564 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,Z5437,Z1924,Z1924⟩,⟨(R u49 Z2586 49),Z6576,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R (R Z7413 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1317,Z4973,Z1317,Z1317⟩,⟨Z2140,(R Z5654 u32 32),Z2140,Z2140⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6756,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z554,Z4138,Z7517,Z554⟩,⟨Z1427,Z5122,Z1427,Z1427⟩,⟨Z2247,Z6074,Z2247,Z2247⟩,⟨(R u124 Z3100 124),Z6850,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z7062,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4399,Z7818,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,(R Z5321 u84 84),Z1733,Z1733⟩,⟨(R Z2487 u80 80),(R (R Z6345 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u8 Z263 8),Z3682,Z7267,(R u8 Z263 8)⟩,⟨(R u88 Z1122 88),Z4675,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1957,(R Z5468 u100 100),Z1957,Z1957⟩,⟨(R (R Z2649 u56 56) u60 60),Z6636,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z478,Z3861,(R (R Z7442 u16 16) u80 80),Z478⟩,⟨Z1345,(R Z5014 u100 100),Z1345,Z1345⟩,⟨Z2171,(R Z5718 u32 32),Z2171,Z2171⟩,⟨Z2946,(R (R Z6779 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z574,Z4171,Z7583,Z574⟩,⟨(R u29 Z1473 29),Z5159,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2281,Z6140,Z2281,Z2281⟩,⟨(R u63 (R (R Z3232 u47 47) u61 61) 63),Z6872,(R u63 (R (R Z3232 u47 47) u61 61) 63),(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3534,Z7088,(R u1 Z90 1)⟩,⟨Z934,Z4452,Z934,Z934⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5352 u32 32) u84 84),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2514 113),Z6416,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3722,Z7314,(R u8 Z302 8)⟩,⟨(R Z1171 u24 24),Z4924,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1987 39),Z5527,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u62 Z2751 62),Z6704,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z504,Z4050,(R (R Z7461 u16 16) u80 80),Z504⟩,⟨Z1368,Z5067,Z1368,Z1368⟩,⟨Z2197,Z5956,Z2197,Z2197⟩,⟨(R u63 Z3012 63),Z6797,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z600,Z4219,Z7692,Z600⟩,⟨(R u93 Z1495 93),Z5209,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z6208,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,Z6895,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,Z7154,(R u65 Z128 65)⟩,⟨Z991,(R Z4525 u32 32),Z991,Z991⟩,⟨Z1831,(R Z5384 u84 84),Z1831,Z1831⟩,⟨(R u49 Z2531 49),Z6524,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3762,Z7382,(R Z352 u103 103)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z4947 u84 84),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨(R u8 Z2043 8),(R (R Z5598 u32 32) u100 100),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6732,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z522,Z4086,(R (R Z7481 u16 16) u80 80),Z522⟩,⟨Z1394,Z5095,Z1394,Z1394⟩,⟨Z2225,Z6016,Z2225,Z2225⟩,⟨(R u124 Z3084 124),Z6829,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4273 u84 84) u100 100),Z7747,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z5235,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6276,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3395,(R (R Z6945 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,Z6957,(R u1 Z5 1)⟩,⟨(R Z693 u16 16),(R Z4278 u84 84),Z7757,(R Z693 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5242,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2359 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z147 8),Z3591,(R (R Z7188 u16 16) u80 80),(R u8 Z147 8)⟩,⟨Z999,(R Z4530 u32 32),Z999,Z999⟩,⟨Z1836,Z5418,Z1836,Z1836⟩,⟨(R u113 Z2553 113),Z6538,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3769,(R (R Z7401 u16 16) u80 80),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1278,(R Z4956 u100 100),Z1278,Z1278⟩,⟨Z2083,(R Z5608 u100 100),Z2083,Z2083⟩,⟨(R u120 Z2869 120),Z6739,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z539,Z4099,(R (R Z7487 u16 16) u80 80),Z539⟩,⟨Z1406,(R Z5104 u32 32),Z1406,Z1406⟩,⟨Z2235,Z6036,Z2235,Z2235⟩,⟨(R u124 Z3089 124),Z6838,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,Z7015,(R u65 Z29 65)⟩,⟨Z767,Z4343,Z7786,Z767⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5279,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2467,(R (R Z6322 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u65 Z226 65),Z3649,Z7238,(R u65 Z226 65)⟩,⟨Z1091,Z4595,Z1091,Z1091⟩,⟨Z1941,Z5447,Z1941,Z1941⟩,⟨(R u113 Z2603 113),Z6596,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,Z3842,(R (R Z7418 u16 16) u80 80),Z459⟩,⟨Z1327,Z4985,Z1327,Z1327⟩,⟨Z2152,(R Z5666 u100 100),Z2152,Z2152⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6763,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z559,(R Z4146 u32 32),Z7532,Z559⟩,⟨(R u124 Z1443 124),Z5133,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2257,Z6092,Z2257,Z2257⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6856,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R (R Z7071 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z894,(R Z4427 u32 32),Z7833,Z894⟩,⟨Z1756,(R (R Z5330 u84 84) u100 100),Z1756,Z1756⟩,⟨(R u49 Z2500 49),Z6357,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z290,Z3704,(R (R Z7293 u16 16) u80 80),Z290⟩,⟨(R u88 Z1137 88),Z4908,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1968,Z5489,Z1968,Z1968⟩,⟨(R (R Z2654 u56 56) u60 60),Z6656,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z491,Z3875,(R (R Z7447 u16 16) u80 80),Z491⟩,⟨Z1352,Z5037,Z1352,Z1352⟩,⟨Z2178,(R Z5738 u32 32),Z2178,Z2178⟩,⟨(R u62 Z2965 62),(R (R Z6785 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z585,Z4196,Z7604,Z585⟩,⟨(R u93 Z1484 93),(R Z5193 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z6164,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u63 (R u62 Z3267 62) 63),Z6880,(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3559,Z7104,(R u1 Z101 1)⟩,⟨Z958,(R Z4476 u100 100),Z958,Z958⟩,⟨Z1820,(R Z5358 u84 84),Z1820,Z1820⟩,⟨(R u113 Z2519 113),Z6436,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3733,Z7354,(R u39 (R u8 Z309 8) 39)⟩,⟨(R u88 Z1179 88),Z4930,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z5537 u32 32),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u120 Z2764 120),(R (R Z6716 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z509,Z4064,(R (R Z7466 u16 16) u80 80),Z509⟩,⟨Z1378,(R (R Z5078 u84 84) u100 100),Z1378,Z1378⟩,⟨Z2209,(R (R Z5972 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u124 Z3028 124),Z6804,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z611,(R Z4253 u84 84),Z7718,Z611⟩,⟨Z1500,Z5215,Z1500,Z1500⟩,⟨(R u109 Z2325 109),Z6228,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3333,(R (R Z6917 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3427,Z6992,(R u1 Z16 1)⟩,⟨Z714,(R Z4293 u84 84),Z7771,Z714⟩,⟨(R u93 Z1580 93),Z5251,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2381 u126 126),(R (R Z6306 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u8 Z160 8),Z3596,(R (R Z7194 u16 16) u80 80),(R u8 Z160 8)⟩,⟨Z1009,(R Z4534 u32 32),Z1009,Z1009⟩,⟨Z1840,Z5425,Z1840,Z1840⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3793,(R (R Z7405 u16 16) u80 80),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u93 Z1292 93),Z4961,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z5618,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2874 120),Z6745,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z544,Z4123,Z7492,Z544⟩,⟨Z1410,Z5109,Z1410,Z1410⟩,⟨Z2239,Z6052,Z2239,Z2239⟩,⟨(R u124 Z3093 124),Z6842,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,Z7025,(R u65 Z34 65)⟩,⟨(R Z773 u80 80),Z4352,Z7801,(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5298,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2475,(R (R Z6332 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z244,Z3671,Z7242,Z244⟩,⟨Z1113,Z4602,Z1113,Z1113⟩,⟨Z1947,(R Z5455 u32 32),Z1947,Z1947⟩,⟨(R u113 Z2613 113),Z6608,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z465,Z3848,(R (R Z7422 u16 16) u80 80),Z465⟩,⟨Z1332,Z4996,Z1332,Z1332⟩,⟨Z2159,Z5675,Z2159,Z2159⟩,⟨(R u49 Z2902 49),Z6770,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z563,(R Z4152 u100 100),Z7546,Z563⟩,⟨Z1451,(R Z5142 u32 32),Z1451,Z1451⟩,⟨Z2269,(R (R Z6110 u16 16) u80 80),Z2269,Z2269⟩,⟨(R u62 Z3176 62),Z6861,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3510,(R (R Z7076 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z926,(R Z4432 u100 100),Z926,Z926⟩,⟨(R Z1762 u100 100),(R Z5340 u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2507 113),Z6376,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3712,(R (R Z7300 u16 16) u80 80),(R Z294 u72 72)⟩,⟨Z1148,Z4912,Z1148,Z1148⟩,⟨Z1973,(R Z5511 u100 100),Z1973,Z1973⟩,⟨(R u49 Z2694 49),Z6672,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z497,Z3879,(R (R Z7453 u16 16) u80 80),Z497⟩,⟨Z1356,Z5059,Z1356,Z1356⟩,⟨Z2183,Z5797,Z2183,Z2183⟩,⟨Z2982,(R (R Z6789 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z589,Z4207,Z7612,Z589⟩,⟨(R u93 Z1488 93),(R (R Z5197 u32 32) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u120 Z3310 120),(R (R Z6886 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,Z7130,(R u65 Z115 65)⟩,⟨Z979,(R (R Z4514 u32 32) u100 100),Z979,Z979⟩,⟨Z1824,(R (R Z5367 u32 32) u84 84),Z1824,Z1824⟩,⟨(R u49 Z2524 49),Z6496,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z340,Z3739,Z7369,Z340⟩,⟨Z1186,(R Z4939 u84 84),Z1186,Z1186⟩,⟨Z2030,Z5553,Z2030,Z2030⟩,⟨(R u120 Z2776 120),Z6722,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z513,Z4075,(R (R Z7470 u16 16) u80 80),Z513⟩,⟨Z1383,(R Z5083 u84 84),Z1383,Z1383⟩,⟨(R Z2215 u47 47),Z5988,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3035 124),Z6809,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z615,(R Z4262 u84 84),Z7735,Z615⟩,⟨(R u29 Z1508 29),Z5223,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),Z6252,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3351,(R (R Z6937 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,Z7000,(R u65 Z21 65)⟩,⟨(R Z720 u80 80),Z4314,Z7775,(R Z720 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5259 u32 32),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R (R Z6312 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3633,(R (R Z7199 u16 16) u80 80),(R (R Z189 u72 72) u100 100)⟩,⟨Z1042,(R Z4556 u100 100),Z1042,Z1042⟩,⟨(R u109 Z1905 109),(R Z5433 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2577 49),Z6568,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3799,(R (R Z7409 u16 16) u80 80),(R u1 Z415 1)⟩,⟨Z1309,(R Z4969 u100 100),Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z5633,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2878 120),Z6753,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z548,Z4133,Z7500,Z548⟩,⟨Z1415,(R Z5117 u100 100),Z1415,Z1415⟩,⟨Z2243,Z6068,Z2243,Z2243⟩,⟨(R u124 Z3097 124),Z6847,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z7059,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4380 u32 32),Z7807,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R (R Z5317 u84 84) u100 100),Z1723,Z1723⟩,⟨(R Z2484 u80 80),(R (R Z6341 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u8 Z259 8),Z3677,Z7258,(R u8 Z259 8)⟩,⟨(R Z1118 u24 24),Z4652,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1951,(R Z5464 u100 100),Z1951,Z1951⟩,⟨(R u113 Z2617 113),Z6624,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z474,Z3854,(R (R Z7437 u16 16) u80 80),Z474⟩,⟨Z1342,(R Z5005 u32 32),Z1342,Z1342⟩,⟨Z2164,(R (R Z5710 u32 32) u100 100),Z2164,Z2164⟩,⟨(R u113 Z2927 113),Z6774,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z568,Z4163,Z7552,Z568⟩,⟨(R Z1460 u84 84),(R Z5151 u100 100),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2275,Z6128,Z2275,Z2275⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6867,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3530,Z7082,(R u65 Z71 65)⟩,⟨(R Z931 u84 84),Z4447,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1789,(R Z5345 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2511 113),Z6397,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z298,Z3718,Z7309,Z298⟩,⟨Z1167,(R Z4921 u84 84),Z1167,Z1167⟩,⟨(R u39 Z1978 39),(R Z5521 u32 32),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u62 Z2742 62),Z6692,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z501,Z3883,(R (R Z7457 u16 16) u80 80),Z501⟩,⟨Z1360,(R Z5063 u100 100),Z1360,Z1360⟩,⟨Z2187,Z5922,Z2187,Z2187⟩,⟨(R Z2997 u126 126),Z6793,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z594,(R Z4212 u32 32),Z7622,Z594⟩,⟨(R u93 Z1492 93),(R Z5202 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z6196,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3320,Z6892,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,Z7145,(R u65 Z125 65)⟩,⟨(R Z985 u84 84),(R Z4518 u32 32),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1828,(R (R Z5376 u84 84) u100 100),Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z6512,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3759,Z7376,(R (R Z349 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z4943 u84 84),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u39 Z2035 39),(R Z5587 u32 32),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u63 Z2802 63),Z6727,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z519,(R Z4082 u100 100),(R (R Z7474 u16 16) u80 80),Z519⟩,⟨Z1388,(R Z5091 u32 32),Z1388,Z1388⟩,⟨Z2222,Z6004,Z2222,Z2222⟩,⟨(R u124 Z3081 124),Z6814,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4269 u32 32) u84 84),Z7742,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),Z5228,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2334 45),Z6264,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3392,(R (R Z6942 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,Z7008,(R u65 Z25 65)⟩,⟨(R (R Z746 u16 16) u47 47),(R Z4327 u32 32),Z7781,(R (R Z746 u16 16) u47 47)⟩,⟨(R u88 Z1643 88),(R Z5268 u100 100),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2458 u16 16) u47 47),(R (R Z6317 u16 16) u80 80),(R (R Z2458 u16 16) u47 47),(R (R Z2458 u16 16) u47 47)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3641,Z7208,(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨(R u93 Z1076 93),(R Z4567 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1930,Z5438,Z1930,Z1930⟩,⟨(R u49 Z2588 49),Z6580,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3814,(R (R Z7414 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1318,Z4974,Z1318,Z1318⟩,⟨Z2144,(R Z5656 u32 32),Z2144,Z2144⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6757,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z555,Z4139,Z7519,Z555⟩,⟨(R Z1437 u60 60),(R Z5127 u32 32),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2249,Z6076,Z2249,Z2249⟩,⟨(R u124 Z3101 124),Z6851,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,Z7064,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4403,Z7821,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,(R Z5322 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2490 49),(R (R Z6346 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z267,Z3684,Z7271,Z267⟩,⟨(R u88 Z1132 88),Z4904,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1961,Z5474,Z1961,Z1961⟩,⟨(R (R Z2650 u56 56) u60 60),Z6640,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z483,Z3866,(R (R Z7443 u16 16) u80 80),Z483⟩,⟨Z1347,(R Z5015 u100 100),Z1347,Z1347⟩,⟨Z2173,(R Z5719 u32 32),Z2173,Z2173⟩,⟨(R u62 Z2952 62),(R (R Z6780 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z575,Z4172,Z7587,Z575⟩,⟨(R u29 Z1474 29),Z5160,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2284 124),Z6148,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u63 (R (R Z3234 u47 47) u61 61) 63),Z6873,(R u63 (R (R Z3234 u47 47) u61 61) 63),(R u63 (R (R Z3234 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,Z7089,(R u1 Z91 1)⟩,⟨Z936,(R Z4469 u32 32),Z936,Z936⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5353 u84 84) u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2515 113),Z6420,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3724,Z7318,(R u8 Z303 8)⟩,⟨(R Z1172 u24 24),Z4925,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1989 39),(R (R Z5532 u32 32) u100 100),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u62 Z2752 62),Z6705,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z505,Z4051,(R (R Z7462 u16 16) u80 80),Z505⟩,⟨Z1369,Z5068,Z1369,Z1369⟩,⟨Z2198,Z5960,Z2198,Z2198⟩,⟨(R u63 Z3016 63),Z6799,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z601,Z4220,Z7698,Z601⟩,⟨(R u93 Z1496 93),Z5210,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z6212,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3326,(R (R Z6902 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3581,Z7156,(R u65 Z129 65)⟩,⟨Z992,(R Z4526 u32 32),Z992,Z992⟩,⟨Z1832,(R Z5385 u84 84),Z1832,Z1832⟩,⟨(R u49 Z2532 49),Z6528,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3763,Z7383,(R u8 Z354 8)⟩,⟨Z1254,Z4952,Z1254,Z1254⟩,⟨(R u8 Z2045 8),(R Z5599 u32 32),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 Z2817 120),(R (R Z6733 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z531,Z4087,(R (R Z7482 u16 16) u80 80),Z531⟩,⟨Z1395,Z5096,Z1395,Z1395⟩,⟨Z2229,Z6020,Z2229,Z2229⟩,⟨(R u124 Z3085 124),Z6831,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4274 u84 84) u100 100),Z7748,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R Z5236 u32 32),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),Z6280,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3397,Z6946,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,Z6958,(R u1 Z6 1)⟩,⟨(R Z694 u16 16),(R Z4280 u84 84),Z7758,(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5247 u32 32),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z157,Z3593,(R (R Z7191 u16 16) u80 80),Z157⟩,⟨Z1003,(R Z4531 u32 32),Z1003,Z1003⟩,⟨Z1837,Z5419,Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6540,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3771,(R (R Z7402 u16 16) u80 80),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1281 93),Z4957,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R Z5610 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6742,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z541,Z4103,(R (R Z7488 u16 16) u80 80),Z541⟩,⟨Z1407,(R Z5105 u100 100),Z1407,Z1407⟩,⟨Z2236,Z6040,Z2236,Z2236⟩,⟨(R u124 Z3090 124),Z6839,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,Z7017,(R u65 Z30 65)⟩,⟨Z768,Z4347,Z7795,Z768⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5280,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2469,(R (R Z6324 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u65 Z227 65),Z3651,Z7239,(R u65 Z227 65)⟩,⟨Z1095,Z4596,Z1095,Z1095⟩,⟨Z1943,Z5448,Z1943,Z1943⟩,⟨(R u113 Z2604 113),Z6600,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z460,Z3843,(R (R Z7419 u16 16) u80 80),Z460⟩,⟨Z1328,Z4986,Z1328,Z1328⟩,⟨Z2156,(R Z5667 u100 100),Z2156,Z2156⟩,⟨(R u120 Z2887 120),(R (R Z6764 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z560,(R Z4147 u32 32),Z7533,Z560⟩,⟨Z1445,(R (R Z5138 u32 32) u100 100),Z1445,Z1445⟩,⟨Z2260,Z6096,Z2260,Z2260⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6857,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R (R Z7073 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z906,(R Z4428 u32 32),Z7834,Z906⟩,⟨(R Z1759 u100 100),(R Z5331 u84 84),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2502 49),Z6360,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z291,Z3707,(R (R Z7294 u16 16) u80 80),Z291⟩,⟨Z1138,Z4909,Z1138,Z1138⟩,⟨Z1969,Z5494,Z1969,Z1969⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6660,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z492,Z3876,(R (R Z7448 u16 16) u80 80),Z492⟩,⟨Z1353,Z5042,Z1353,Z1353⟩,⟨Z2179,(R Z5754 u100 100),Z2179,Z2179⟩,⟨(R Z2970 u60 60),(R (R Z6786 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4198,Z7605,(R Z586 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5194 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z6168,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6882,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3563,Z7105,(R u1 Z102 1)⟩,⟨Z959,Z4487,Z959,Z959⟩,⟨Z1821,(R (R (R Z5363 u32 32) u84 84) u100 100),Z1821,Z1821⟩,⟨(R u113 Z2521 113),Z6440,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3735,Z7356,(R u39 (R u8 Z310 8) 39)⟩,⟨(R u88 Z1180 88),Z4931,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z5542 u100 100),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2770,Z6717,Z2770,Z2770⟩⟩,⟨⟨Z510,Z4068,(R (R Z7467 u16 16) u80 80),Z510⟩,⟨Z1380,(R Z5079 u84 84),Z1380,Z1380⟩,⟨(R Z2210 u47 47),Z5976,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3029 124),Z6805,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4254 u84 84),Z7722,(R Z612 u80 80)⟩,⟨(R u29 Z1505 29),Z5216,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3335,(R (R Z6932 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3428,Z6994,(R u1 Z18 1)⟩,⟨Z715,(R Z4294 u84 84),Z7772,Z715⟩,⟨(R u93 Z1581 93),Z5252,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z161,Z3613,(R (R Z7195 u16 16) u80 80),Z161⟩,⟨(R Z1010 u24 24),(R Z4535 u32 32),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1843,Z5426,Z1843,Z1843⟩,⟨(R u113 Z2558 113),Z6556,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3794,(R (R Z7406 u16 16) u80 80),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u93 Z1293 93),Z4966,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z5619,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6747,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z545,(R Z4126 u84 84),Z7494,Z545⟩,⟨Z1411,Z5110,Z1411,Z1411⟩,⟨Z2240,Z6060,Z2240,Z2240⟩,⟨(R u124 Z3094 124),Z6843,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R (R Z7053 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z774 u80 80),Z4370,Z7802,(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5314 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2478,(R (R Z6336 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z247,Z3672,Z7248,Z247⟩,⟨Z1114,Z4603,Z1114,Z1114⟩,⟨Z1948,(R Z5457 u32 32),Z1948,Z1948⟩,⟨(R u113 Z2614 113),Z6612,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z471,Z3849,(R (R Z7434 u16 16) u80 80),Z471⟩,⟨Z1335,Z4997,Z1335,Z1335⟩,⟨Z2160,Z5688,Z2160,Z2160⟩,⟨(R u49 Z2907 49),Z6771,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z564,Z4155,Z7547,Z564⟩,⟨(R u124 Z1452 124),(R Z5143 u32 32),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2271 124),(R (R Z6112 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z6862,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,(R (R Z7078 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z927,Z4435,Z927,Z927⟩,⟨Z1763,(R (R Z5341 u32 32) u84 84),Z1763,Z1763⟩,⟨(R u113 Z2508 113),Z6388,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3713,(R (R Z7301 u16 16) u80 80),(R Z295 u72 72)⟩,⟨Z1161,Z4914,Z1161,Z1161⟩,⟨Z1974,Z5514,Z1974,Z1974⟩,⟨(R u113 Z2719 113),Z6676,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z498,Z3880,(R (R Z7454 u16 16) u80 80),Z498⟩,⟨Z1357,Z5060,Z1357,Z1357⟩,⟨Z2184,Z5802,Z2184,Z2184⟩,⟨(R u124 Z2986 124),(R (R Z6790 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4209 u32 32),Z7613,(R Z590 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5198 u84 84) u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z6180,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3317,Z6887,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,Z7138,(R u65 Z116 65)⟩,⟨Z980,(R (R Z4515 u32 32) u100 100),Z980,Z980⟩,⟨Z1825,(R (R Z5368 u32 32) u84 84),Z1825,Z1825⟩,⟨(R u49 Z2525 49),Z6500,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z343,Z3741,Z7370,Z343⟩,⟨Z1193,(R Z4940 u84 84),Z1193,Z1193⟩,⟨(R u39 Z2031 39),Z5554,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2785 u126 126),Z6723,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z515,(R Z4078 u32 32),(R (R Z7471 u16 16) u80 80),Z515⟩,⟨Z1384,Z5088,Z1384,Z1384⟩,⟨Z2217,Z5992,Z2217,Z2217⟩,⟨(R Z3051 u127 127),Z6811,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4266 u84 84),Z7736,(R Z616 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5224 u32 32),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2331 45),Z6256,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,(R (R Z6938 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3436,Z7001,(R u65 Z22 65)⟩,⟨(R Z721 u80 80),Z4322,Z7776,(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5261 u32 32),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2452,(R (R Z6313 u16 16) u80 80),Z2452,Z2452⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3635,(R (R Z7200 u16 16) u80 80),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u29 Z1044 29),(R Z4562 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),Z5434,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2578 49),Z6572,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3800,(R (R Z7410 u16 16) u80 80),(R u1 Z421 1)⟩,⟨Z1310,Z4970,Z1310,Z1310⟩,⟨Z2133,Z5638,Z2133,Z2133⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6754,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z550,Z4134,Z7515,Z550⟩,⟨Z1416,Z5118,Z1416,Z1416⟩,⟨Z2244,Z6070,Z2244,Z2244⟩,⟨(R u124 Z3098 124),Z6848,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,Z7060,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4384 u100 100),Z7811,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,(R Z5318 u84 84),Z1729,Z1729⟩,⟨(R Z2485 u80 80),(R (R Z6342 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u8 Z261 8),Z3679,Z7259,(R u8 Z261 8)⟩,⟨(R Z1119 u24 24),Z4655,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1954,(R Z5466 u100 100),Z1954,Z1954⟩,⟨Z2626,Z6628,Z2626,Z2626⟩⟩,⟨⟨Z475,Z3855,(R (R Z7438 u16 16) u80 80),Z475⟩,⟨Z1343,(R Z5006 u32 32),Z1343,Z1343⟩,⟨Z2166,(R (R Z5711 u32 32) u100 100),Z2166,Z2166⟩,⟨(R u113 Z2933 113),Z6777,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z569,Z4164,Z7556,Z569⟩,⟨(R u29 Z1470 29),(R Z5152 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2278 124),Z6132,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u63 Z3216 63),Z6868,(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩⟩,⟨⟨⟨Z88,Z3531,Z7084,Z88⟩,⟨(R Z932 u84 84),Z4450,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1811,(R Z5346 u84 84),Z1811,Z1811⟩,⟨(R u113 Z2512 113),Z6408,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3719,Z7311,(R Z299 u72 72)⟩,⟨(R Z1169 u24 24),Z4922,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z1983 39),(R Z5522 u100 100),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u62 Z2743 62),Z6696,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z502,Z3884,(R (R Z7459 u16 16) u80 80),Z502⟩,⟨Z1362,Z5064,Z1362,Z1362⟩,⟨Z2188,Z5938,Z2188,Z2188⟩,⟨Z2999,Z6795,Z2999,Z2999⟩⟩,⟨⟨Z595,(R Z4215 u100 100),Z7689,Z595⟩,⟨(R u93 Z1493 93),(R Z5203 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z6200,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,Z6893,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,Z7152,(R u65 Z126 65)⟩,⟨(R Z986 u84 84),(R Z4519 u32 32),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1829,(R (R Z5377 u84 84) u100 100),Z1829,Z1829⟩,⟨(R u49 Z2529 49),Z6516,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3760,Z7377,(R (R Z350 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z4945 u84 84),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5589,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6729,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z520,(R Z4083 u100 100),(R (R Z7477 u16 16) u80 80),Z520⟩,⟨Z1389,(R Z5092 u100 100),Z1389,Z1389⟩,⟨Z2223,Z6008,Z2223,Z2223⟩,⟨(R u124 Z3082 124),Z6815,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4270 u32 32) u84 84),Z7743,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1529 93),Z5229,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6268,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3393,(R (R Z6943 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,Z7009,(R u65 Z26 65)⟩,⟨(R (R Z747 u16 16) u47 47),(R Z4328 u32 32),Z7782,(R (R Z747 u16 16) u47 47)⟩,⟨(R u88 Z1650 88),(R Z5270 u100 100),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2459 u16 16) u47 47),(R (R Z6318 u16 16) u80 80),(R (R Z2459 u16 16) u47 47),(R (R Z2459 u16 16) u47 47)⟩⟩,⟨⟨Z194,Z3642,Z7209,Z194⟩,⟨(R u93 Z1077 93),(R Z4568 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,(R Z5443 u32 32),Z1936,Z1936⟩,⟨(R u49 Z2589 49),Z6584,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R (R Z7415 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1321,Z4979,Z1321,Z1321⟩,⟨Z2145,(R Z5657 u32 32),Z2145,Z2145⟩,⟨(R u120 Z2883 120),Z6758,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z556,Z4142,Z7520,Z556⟩,⟨(R (R Z1439 u32 32) u60 60),(R Z5128 u100 100),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨Z2251,Z6080,Z2251,Z2251⟩,⟨(R u124 Z3102 124),Z6853,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,Z7066,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4404,Z7822,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R Z5327 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2494 49),(R (R Z6348 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z281,Z3686,Z7273,Z281⟩,⟨(R u88 Z1133 88),(R Z4905 u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1962,Z5475,Z1962,Z1962⟩,⟨(R Z2651 u56 56),Z6644,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z486,Z3868,(R (R Z7444 u16 16) u80 80),Z486⟩,⟨Z1348,(R Z5016 u100 100),Z1348,Z1348⟩,⟨Z2175,(R Z5720 u32 32),Z2175,Z2175⟩,⟨(R u62 Z2953 62),(R (R Z6782 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z579,(R Z4190 u84 84),Z7594,Z579⟩,⟨(R u29 Z1475 29),Z5172,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2287 124),Z6152,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u63 (R (R Z3235 u47 47) u61 61) 63),Z6874,(R u63 (R (R Z3235 u47 47) u61 61) 63),(R u63 (R (R Z3235 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,Z7093,(R u1 Z92 1)⟩,⟨Z941,(R Z4471 u32 32),Z941,Z941⟩,⟨(R Z1815 u100 100),(R Z5354 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2516 113),Z6424,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),Z3725,Z7326,(R u39 (R u8 Z304 8) 39)⟩,⟨(R Z1173 u24 24),(R Z4926 u32 32),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1993 39),(R Z5533 u32 32),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u62 Z2754 62),Z6708,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z506,Z4055,(R (R Z7463 u16 16) u80 80),Z506⟩,⟨Z1370,(R Z5073 u84 84),Z1370,Z1370⟩,⟨Z2199,Z5964,Z2199,Z2199⟩,⟨(R u63 Z3017 63),Z6800,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z605,Z4227,Z7705,Z605⟩,⟨(R u93 Z1497 93),(R Z5211 u32 32),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z6216,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3327,Z6906,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3582,Z7158,(R u65 Z130 65)⟩,⟨Z993,(R Z4527 u32 32),Z993,Z993⟩,⟨Z1833,(R Z5397 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z6532,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3764,Z7386,(R u8 Z357 8)⟩,⟨(R u29 Z1255 29),Z4953,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2048 8),(R Z5601 u32 32),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 Z2820 120),Z6734,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z535,Z4088,(R (R Z7484 u16 16) u80 80),Z535⟩,⟨Z1396,Z5097,Z1396,Z1396⟩,⟨Z2230,Z6024,Z2230,Z2230⟩,⟨(R u124 Z3086 124),Z6833,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4275 u84 84) u100 100),Z7749,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R Z5237 u100 100),Z1553,Z1553⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6284,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3399,Z6948,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3420,Z6960,(R u1 Z9 1)⟩,⟨(R Z695 u16 16),(R Z4286 u84 84),Z7769,(R Z695 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5248 u100 100),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2362 109),(R (R Z6297 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u8 Z158 8),Z3594,(R (R Z7192 u16 16) u80 80),(R u8 Z158 8)⟩,⟨Z1004,(R Z4532 u32 32),Z1004,Z1004⟩,⟨Z1838,(R Z5420 u32 32),Z1838,Z1838⟩,⟨(R u113 Z2555 113),Z6544,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3773,(R (R Z7403 u16 16) u80 80),(R (R u8 Z376 8) u24 24)⟩,⟨(R u93 Z1286 93),Z4959,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2090 45),(R Z5611 u100 100),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2872 120),Z6743,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z542,Z4104,Z7490,Z542⟩,⟨Z1408,Z5106,Z1408,Z1408⟩,⟨Z2237,(R (R Z6042 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u124 Z3091 124),Z6840,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,Z7021,(R u65 Z31 65)⟩,⟨(R Z771 u80 80),Z4350,Z7797,(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5292,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2472,(R (R Z6328 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z232 65),Z3653,Z7240,(R u65 Z232 65)⟩,⟨Z1102,Z4599,Z1102,Z1102⟩,⟨Z1945,Z5449,Z1945,Z1945⟩,⟨(R u113 Z2605 113),Z6601,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z462,Z3845,(R (R Z7420 u16 16) u80 80),Z462⟩,⟨Z1329,(R Z4991 u32 32),Z1329,Z1329⟩,⟨Z2157,Z5673,Z2157,Z2157⟩,⟨(R u49 Z2895 49),Z6765,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z561,(R Z4148 u32 32),Z7537,Z561⟩,⟨(R u124 Z1446 124),(R Z5139 u32 32),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2265 u60 60),Z6098,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u62 Z3169 62),Z6858,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3508,(R (R Z7074 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z907,(R Z4430 u100 100),Z907,Z907⟩,⟨(R Z1760 u100 100),(R Z5334 u84 84),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2505 49),Z6366,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z292,Z3708,(R (R Z7296 u16 16) u80 80),Z292⟩,⟨Z1140,(R Z4910 u32 32),Z1140,Z1140⟩,⟨Z1971,Z5509,Z1971,Z1971⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6664,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z495,Z3877,(R (R Z7451 u16 16) u80 80),Z495⟩,⟨Z1354,(R Z5057 u84 84),Z1354,Z1354⟩,⟨Z2180,(R Z5756 u100 100),Z2180,Z2180⟩,⟨(R u124 Z2975 124),(R (R Z6787 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4203,Z7607,(R Z587 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5195 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2308 45),Z6172,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z6884,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,Z7122,(R u1 Z103 1)⟩,⟨Z960,Z4493,Z960,Z960⟩,⟨Z1822,(R (R Z5364 u32 32) u84 84),Z1822,Z1822⟩,⟨Z2522,Z6444,Z2522,Z2522⟩⟩,⟨⟨(R u39 Z316 39),Z3737,Z7362,(R u39 Z316 39)⟩,⟨(R u88 Z1181 88),Z4932,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z5545 u100 100),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u120 Z2772 120),Z6718,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z511,Z4070,(R (R Z7468 u16 16) u80 80),Z511⟩,⟨Z1381,(R Z5081 u84 84),Z1381,Z1381⟩,⟨(R Z2211 u47 47),Z5977,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 Z3033 124),Z6807,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4256 u84 84),Z7733,(R Z613 u80 80)⟩,⟨(R u29 Z1506 29),Z5217,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2328 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3337,(R (R Z6933 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,Z6995,(R u65 Z19 65)⟩,⟨(R Z718 u80 80),(R Z4295 u84 84),Z7773,(R Z718 u80 80)⟩,⟨(R u93 Z1582 93),Z5253,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z165,Z3620,(R (R Z7196 u16 16) u80 80),Z165⟩,⟨(R Z1011 u24 24),(R Z4536 u32 32),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1871,Z5431,Z1871,Z1871⟩,⟨Z2575,Z6560,Z2575,Z2575⟩⟩,⟨⟨Z406,Z3795,(R (R Z7407 u16 16) u80 80),Z406⟩,⟨Z1304,Z4967,Z1304,Z1304⟩,⟨(R u109 Z2116 109),Z5620,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z6749 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z546,Z4131,Z7495,Z546⟩,⟨Z1412,Z5115,Z1412,Z1412⟩,⟨Z2241,Z6062,Z2241,Z2241⟩,⟨(R u124 Z3095 124),Z6845,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,Z7055,(R u1 Z37 1)⟩,⟨Z776,(R Z4377 u32 32),Z7803,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5315 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2482,(R (R Z6337 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u8 Z250 8),Z3674,Z7249,(R u8 Z250 8)⟩,⟨(R Z1116 u24 24),Z4604,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1949,(R Z5458 u32 32),Z1949,Z1949⟩,⟨(R u113 Z2615 113),Z6616,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z472,Z3850,(R (R Z7435 u16 16) u80 80),Z472⟩,⟨Z1336,(R (R Z5002 u32 32) u100 100),Z1336,Z1336⟩,⟨Z2161,Z5693,Z2161,Z2161⟩,⟨(R Z2916 u61 61),Z6772,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z565,Z4156,Z7550,Z565⟩,⟨(R u124 Z1455 124),(R Z5148 u100 100),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2272,Z6116,Z2272,Z2272⟩,⟨(R u62 (R Z3181 u61 61) 62),Z6863,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3527,(R (R Z7080 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z929,Z4442,Z929,Z929⟩,⟨Z1765,(R (R Z5342 u84 84) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2509 113),Z6392,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3715,(R (R Z7305 u16 16) u80 80),(R Z296 u72 72)⟩,⟨Z1165,Z4915,Z1165,Z1165⟩,⟨Z1975,Z5515,Z1975,Z1975⟩,⟨Z2731,Z6680,Z2731,Z2731⟩⟩,⟨⟨Z499,Z3881,(R (R Z7455 u16 16) u80 80),Z499⟩,⟨Z1358,Z5061,Z1358,Z1358⟩,⟨Z2185,Z5838,Z2185,Z2185⟩,⟨(R u124 Z2987 124),(R (R Z6791 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4210 u32 32),Z7617,(R Z591 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5199 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z6184,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3318,Z6890,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,Z7143,(R u65 Z117 65)⟩,⟨(R Z983 u84 84),(R (R Z4516 u32 32) u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1826,(R (R Z5373 u84 84) u100 100),Z1826,Z1826⟩,⟨(R u49 Z2526 49),Z6504,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3756,Z7371,(R Z347 u72 72)⟩,⟨Z1200,(R (R Z4941 u32 32) u84 84),Z1200,Z1200⟩,⟨(R u39 Z2032 39),Z5567,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2787,Z6724,Z2787,Z2787⟩⟩,⟨⟨Z516,(R Z4079 u32 32),(R (R Z7472 u16 16) u80 80),Z516⟩,⟨Z1385,Z5089,Z1385,Z1385⟩,⟨Z2219,Z5996,Z2219,Z2219⟩,⟨(R u124 Z3079 124),Z6812,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4267 u84 84),Z7740,(R Z617 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5225 u100 100),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6257,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3357,(R (R Z6939 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,Z7002,(R u65 Z23 65)⟩,⟨Z722,(R Z4325 u32 32),Z7777,Z722⟩,⟨(R Z1604 u127 127),(R Z5262 u32 32),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2456 u47 47),(R (R Z6314 u16 16) u80 80),(R Z2456 u47 47),(R Z2456 u47 47)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3637,(R (R Z7201 u16 16) u80 80),(R (R Z191 u84 84) u100 100)⟩,⟨(R u29 Z1057 29),(R Z4563 u100 100),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1920 u103 103),Z5436,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2579 49),Z6573,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z429,Z3811,(R (R Z7412 u16 16) u80 80),Z429⟩,⟨Z1316,Z4972,Z1316,Z1316⟩,⟨Z2136,(R (R Z5653 u32 32) u100 100),Z2136,Z2136⟩,⟨(R u120 Z2880 120),Z6755,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z551,Z4135,Z7516,Z551⟩,⟨Z1421,Z5121,Z1421,Z1421⟩,⟨Z2246,Z6072,Z2246,Z2246⟩,⟨(R u124 Z3099 124),Z6849,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,Z7061,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4395,Z7816,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1730,(R Z5320 u84 84),Z1730,Z1730⟩,⟨(R Z2486 u80 80),(R (R Z6344 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u8 Z262 8),Z3680,Z7264,(R u8 Z262 8)⟩,⟨(R Z1121 u24 24),Z4656,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1956,(R Z5467 u100 100),Z1956,Z1956⟩,⟨Z2628,Z6632,Z2628,Z2628⟩⟩,⟨⟨Z476,Z3857,(R (R Z7441 u16 16) u80 80),Z476⟩,⟨Z1344,(R Z5007 u32 32),Z1344,Z1344⟩,⟨Z2170,(R (R Z5712 u32 32) u100 100),Z2170,Z2170⟩,⟨Z2942,Z6778,Z2942,Z2942⟩⟩,⟨⟨Z573,Z4167,Z7582,Z573⟩,⟨(R u29 Z1471 29),Z5158,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 Z2280 124),Z6136,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u63 Z3229 63),Z6869,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3533,Z7086,(R u1 Z89 1)⟩,⟨(R Z933 u84 84),Z4451,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5347 u84 84),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2513 113),Z6412,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,Z3721,Z7313,Z300⟩,⟨(R Z1170 u24 24),Z4923,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1984 39),Z5526,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2744,Z6700,Z2744,Z2744⟩⟩,⟨⟨Z503,Z3885,(R (R Z7460 u16 16) u80 80),Z503⟩,⟨Z1365,Z5066,Z1365,Z1365⟩,⟨Z2189,Z5946,Z2189,Z2189⟩,⟨(R u63 Z3011 63),Z6796,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z599,(R Z4216 u100 100),Z7691,Z599⟩,⟨(R u93 Z1494 93),Z5208,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z6204,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3324,Z6894,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,Z7153,(R u65 Z127 65)⟩,⟨Z988,(R Z4520 u32 32),Z988,Z988⟩,⟨Z1830,(R Z5383 u84 84),Z1830,Z1830⟩,⟨(R u49 Z2530 49),Z6520,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3761,Z7378,(R (R Z351 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z4946 u84 84),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5593,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u63 Z2805 63),Z6730,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z521,(R Z4084 u100 100),(R (R Z7478 u16 16) u80 80),Z521⟩,⟨Z1391,Z5093,Z1391,Z1391⟩,⟨Z2224,Z6012,Z2224,Z2224⟩,⟨(R u124 Z3083 124),Z6817,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4272 u32 32) u84 84),Z7746,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z5230,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z6272,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3394,(R (R Z6944 u16 16) u80 80),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3455,Z7010,(R u65 Z27 65)⟩,⟨(R (R Z748 u16 16) u47 47),(R Z4331 u100 100),Z7784,(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1655 u80 80),(R Z5271 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2460 u16 16) u47 47),(R (R Z6320 u16 16) u80 80),(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩⟩,⟨⟨(R u1 Z195 1),Z3644,Z7212,(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),(R Z4571 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,(R Z5444 u100 100),Z1937,Z1937⟩,⟨(R u49 Z2590 49),Z6588,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3830,(R (R Z7416 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1322,(R Z4980 u32 32),Z1322,Z1322⟩,⟨Z2150,(R Z5658 u32 32),Z2150,Z2150⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6759,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z557,Z4143,Z7521,Z557⟩,⟨Z1440,Z5129,Z1440,Z1440⟩,⟨Z2253,Z6084,Z2253,Z2253⟩,⟨(R u124 Z3103 124),Z6854,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R (R Z7068 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4425 u32 32),Z7829,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R Z5328 u84 84),Z1737,Z1737⟩,⟨(R u49 Z2496 49),Z6349,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z282,Z3688,Z7277,Z282⟩,⟨(R u88 Z1134 88),Z4906,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1963,Z5476,Z1963,Z1963⟩,⟨(R Z2652 u60 60),Z6648,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z488,Z3873,(R (R Z7445 u16 16) u80 80),Z488⟩,⟨Z1350,Z5023,Z1350,Z1350⟩,⟨Z2176,(R Z5732 u32 32),Z2176,Z2176⟩,⟨(R u62 Z2963 62),(R (R Z6783 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z580,(R Z4191 u84 84),Z7598,Z580⟩,⟨(R u29 Z1477 29),Z5173,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2290 u100 100),Z6156,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z6875,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,Z7096,(R u1 Z99 1)⟩,⟨Z942,(R Z4472 u32 32),Z942,Z942⟩,⟨(R Z1817 u103 103),(R Z5356 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2517 113),Z6428,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z3726,Z7345,(R u39 (R u8 Z307 8) 39)⟩,⟨(R u88 Z1175 88),(R Z4927 u100 100),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u39 Z1996 39),(R Z5535 u32 32),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2757 u56 56),Z6713,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z507,(R Z4058 u84 84),(R (R Z7464 u16 16) u80 80),Z507⟩,⟨Z1374,(R Z5075 u84 84),Z1374,Z1374⟩,⟨Z2203,Z5968,Z2203,Z2203⟩,⟨(R u63 Z3018 63),Z6801,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z606,Z4231,Z7706,Z606⟩,⟨(R u93 Z1498 93),(R Z5212 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z6220,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3328,Z6908,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3585,(R (R Z7173 u16 16) u80 80),Z141⟩,⟨Z997,(R Z4528 u32 32),Z997,Z997⟩,⟨Z1834,(R Z5398 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z6536,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3765,(R (R Z7398 u16 16) u80 80),(R u8 Z360 8)⟩,⟨(R u29 Z1261 29),Z4954,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u120 Z2070 120),(R Z5602 u32 32),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6735,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z536,Z4094,(R (R Z7485 u16 16) u80 80),Z536⟩,⟨Z1400,Z5102,Z1400,Z1400⟩,⟨Z2231,Z6028,Z2231,Z2231⟩,⟨(R u124 Z3087 124),Z6834,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z671,(R (R Z4276 u84 84) u100 100),Z7753,Z671⟩,⟨(R u29 Z1564 29),Z5238,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z6288,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3403,Z6953,Z3403,Z3403⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39041 ok39041)
