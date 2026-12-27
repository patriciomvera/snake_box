import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s22978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371864823832450269238) (lf 57349) (lf 57349)) (node (lf 128104447385737) (lf 1130537660848177232) (lf 128104447385737) (lf 128104447385737)) (lf 7449665551) (lf 3326247)) (node (node (lf 1188963496839159812) (lf 1044920335097200652) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 106114751783085) (lf 9076861048134287851600) (lf 106114751783085) (lf 106114751783085)) (lf 1990819) (lf 3342711)) (node (node (lf 114908697059469) (lf 1130500273559961622) (lf 114908697059469) (lf 114908697059469)) (lf 1405158271937331252) (lf 1135037413527748780) (lf 918841537910636588)) (node (node (lf 532509) (lf 1044931880975925296) (lf 532509) (lf 532509)) (lf 1153027620231119024) (lf 2105529) (lf 112156629106712))) (node (node (node (lf 7158066364012550996100) (lf 698136016694919176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1130534364192292972) (lf 24741897609229) (lf 24741897609229)) (lf 51132995510293) (lf 3359035)) (node (node (lf 24740957921293) (lf 747682759824424974) (lf 24740957921293) (lf 24740957921293)) (lf 1482805) (lf 15906676901) (lf 3539327)) (node (node (lf 10134659219) (lf 1130537656955863062) (lf 10134659219) (lf 10134659219)) (lf 2056381) (lf 7449944145) (lf 79171279847440)) (node (node (lf 1400995) (lf 936849887965347896) (lf 1400995) (lf 1400995)) (lf 126457193447558) (lf 9445872513900345000124) (lf 98962489376796))) (node (node (node (lf 11074117765) (lf 936833943771676680) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 7305586267904576503816) (lf 130304812884133) (lf 130304812884133)) (lf 2056395) (lf 3293511)) (node (node (lf 918828891648401540) (lf 1071941932995690510) (lf 918828891648401540) (lf 918828891648401540)) (lf 134702859460773) (lf 15638257863) (lf 94568939094040)) (node (node (lf 1677910035) (lf 1071946881670430756) (lf 1677910035) (lf 1677910035)) (lf 8389107765) (lf 16980549875) (lf 6715389541134645952528)) (node (node (lf 8412526040113556504708) (lf 1130531062973005892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1908945) (lf 3162371) (lf 95668786692142))) (node (node (node (lf 10134560903) (lf 698139315498287116) (lf 10134560903) (lf 10134560903)) (node (lf 97318524477583) (lf 7674728330355460833316) (lf 97318524477583) (lf 97318524477583)) (lf 827459) (lf 3408225)) (node (node (lf 44531361898509) (lf 1130517865612050452) (lf 44531361898509) (lf 44531361898509)) (lf 93694038668630720082395158) (lf 16040943787) (lf 107213927809068)) (node (node (lf 1677910025) (lf 1071947981182058534) (lf 1677910025) (lf 1677910025)) (lf 516143) (lf 2023669) (lf 112161460944920)) (node (node (lf 8486322024707295297670) (lf 1130533262130511942) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 59928551661581) (lf 3244301) (lf 810742496564248620)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144052852273938528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 140754334384208) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5436448785) (lf 3359023)) (node (node (lf 92918464454789) (lf 1071941932861472780) (lf 92918464454789) (lf 92918464454789)) (node (lf 106114751766697) (lf 1153056760375722092) (lf 106114751766697) (lf 106114751766697)) (lf 7852597349) (lf 3375485)) (node (node (lf 97316510998665) (lf 1130511268676403222) (lf 97316510998665) (lf 97316510998665)) (lf 106115288719541) (lf 909359) (lf 1135014320024813612)) (node (node (lf 794649) (lf 1071953478740197424) (lf 794649) (lf 794649)) (lf 1614019) (lf 1040507) (lf 139646433230872))) (node (node (node (lf 2483101701) (lf 1130485978969063432) (lf 2483101701) (lf 2483101701)) (node (lf 33538124849165) (lf 1108015258960576620) (lf 33538124849165) (lf 33538124849165)) (lf 12544308438262509879316) (lf 3522875)) (node (node (lf 80999653353768227677749252) (lf 828747553117241358) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 64324987412517) (lf 1892455) (lf 774708755769425936)) (node (node (lf 29139004497941) (lf 140754333909014) (lf 29139004497941) (lf 29139004497941)) (lf 2056383) (lf 7315726385) (lf 819734300642738192)) (node (node (lf 10773348923200854310916) (lf 1062950677531951160) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 13356277897) (lf 1720444884832141374) (lf 1144019866924613660))) (node (node (node (lf 13221798021) (lf 1062934733338279944) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 7674584201973245181964) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6510321741) (lf 3457359)) (node (node (lf 385039) (lf 698140415546802196) (lf 385039) (lf 385039)) (lf 9002857885867424759956) (lf 16040911015) (lf 138546786885656)) (node (node (lf 5838659603) (lf 1130500274633703462) (lf 5838659603) (lf 5838659603)) (lf 12953559221) (lf 139104664461493) (lf 11274518552)) (node (node (lf 10847144907794593103878) (lf 1130534361507938372) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1044949476048404616) (lf 3293443) (lf 100066833104950))) (node (node (node (lf 11208351879) (lf 747682759690207244) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 8781587017975575740452) (lf 131403384938639) (lf 131403384938639)) (lf 106994141370981130044981282) (lf 3195235)) (node (node (lf 3288473615) (lf 1130533258775068692) (lf 3288473615) (lf 3288473615)) (lf 135802102669479) (lf 68726792478765) (lf 100066832859171)) (node (node (lf 3825410069) (lf 1107976778201088038) (lf 3825410069) (lf 3825410069)) (lf 12953575599) (lf 17249001657) (lf 138549740404760)) (node (node (lf 128104447402149) (lf 1130537660177088582) (lf 128104447402149) (lf 128104447402149)) (lf 130306155323533) (lf 3359007) (lf 918828887621337132)))) (node (node (node (node (lf 1335429) (lf 96767426125872) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 1130534363923857512) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5436448785) (lf 3522863)) (node (node (lf 756683911430455428) (lf 1107970729880502284) (lf 756683911430455428) (lf 756683911430455428)) (lf 864788446912544936) (lf 7315693605) (lf 3473789)) (node (node (lf 936828446616682632) (lf 1130517865746268182) (lf 936828446616682632) (lf 936828446616682632)) (lf 106115288703145) (lf 1144045712696983726) (lf 918841539252813888)) (node (node (lf 6510092317) (lf 1107982275759226928) (lf 6510092317) (lf 6510092317)) (lf 11953868503918561476612) (lf 2089211) (lf 112161460944924))) (node (node (node (lf 2483200005) (lf 792718755695558664) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307651596) (lf 1130537662861443182) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1540295949585891350) (lf 3178821)) (node (node (lf 112709673787525) (lf 891797947900542990) (lf 112709673787525) (lf 112709673787525)) (lf 64325255864341) (lf 7047274535) (lf 918813493921341456)) (node (node (lf 83418980840614172431630340) (lf 882795697320525860) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1400987) (lf 7986913395) (lf 1143993478645252112)) (node (node (lf 125905692598437) (lf 1130537659237564472) (lf 125905692598437) (lf 125905692598437)) (lf 1908935) (lf 141304358887615) (lf 138546787385372))) (node (node (node (lf 2617319431) (lf 1098963530357309448) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060967) (lf 7674584206371291693076) (lf 61026184060967) (lf 61026184060967)) (lf 8389369941) (lf 3424599)) (node (node (lf 783705509597364358) (lf 792718756500865044) (lf 783705509597364358) (lf 783705509597364358)) (lf 1499191) (lf 9076870068535266164902) (lf 107213926793244)) (node (node (lf 100065692762246) (lf 891803996086911014) (lf 100065692762246) (lf 100065692762246)) (lf 16980091061) (lf 65428660084791) (lf 100059182235672)) (node (node (lf 127005338443943) (lf 1130538759554515012) (lf 127005338443943) (lf 127005338443943)) (lf 44535388921869) (lf 3547567) (lf 112161461108812))) (node (node (node (lf 13356032135) (lf 828747552983023628) (lf 13356032135) (lf 13356032135)) (node (lf 1450033) (lf 8781695104366632828964) (lf 1450033) (lf 1450033)) (lf 1876131) (lf 3309929)) (node (node (lf 44531361882121) (lf 1130537656821645332) (lf 44531361882121) (lf 44531361882121)) (lf 9076653869361651925158) (lf 7315497005) (lf 112163273637964)) (node (node (lf 1269899) (lf 828759098861748272) (lf 1269899) (lf 1269899)) (lf 1581121) (lf 17248985321) (lf 95663954444312)) (node (node (lf 101716168335497) (lf 140754334302278) (lf 101716168335497) (lf 101716168335497)) (lf 8707854109071898132620) (lf 3227941) (lf 1135001672419639340)))) (node (node (node (node (lf 1335431) (lf 130852286586990) (lf 1335431) (lf 1335431)) (node (lf 7181000715) (lf 1130538761970434152) (lf 7181000715) (lf 7181000715)) (lf 7718232147) (lf 3359031)) (node (node (lf 9597722763) (lf 698139315632504846) (lf 9597722763) (lf 9597722763)) (lf 864788446778294416) (lf 15906709733) (lf 3408255)) (node (node (lf 936845489248239752) (lf 1130533258909286422) (lf 936845489248239752) (lf 936845489248239752)) (lf 11585104751533025017898) (lf 1144045712696983726) (lf 79166716444688)) (node (node (lf 319523) (lf 882806692436803640) (lf 319523) (lf 319523)) (lf 1026932878448541828) (lf 14020088513050675347516) (lf 864785690750451740))) (node (node (node (lf 10000343173) (lf 882790748243132424) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 140754334629998) (lf 130304007577765) (lf 130304007577765)) (lf 2056415) (lf 3342661)) (node (node (lf 918813498284261508) (lf 1044920335231418382) (lf 918813498284261508) (lf 918813498284261508)) (lf 134702322573477) (lf 7986798631) (lf 10938974232)) (node (node (lf 98966046916740) (lf 936838890701586468) (lf 98966046916740) (lf 98966046916740)) (lf 4362575925) (lf 9224480056519836713138) (lf 918826692624613392)) (node (node (lf 6641602578041397330052) (lf 1130512371275055172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15638077637) (lf 141304359002305) (lf 94569274982444))) (node (node (node (lf 2617434119) (lf 140747891343368) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 9076861016248450646038) (lf 61026049777679) (lf 61026049777679)) (lf 16980353229) (lf 3473755)) (node (node (lf 1187857) (lf 1130511268542185492) (lf 1187857) (lf 1187857)) (lf 31339772698647) (lf 15638257833) (lf 112163272884252)) (node (node (lf 12215050374) (lf 1044926383417786406) (lf 12215050374) (lf 12215050374)) (lf 8523358271) (lf 17114783927) (lf 138546786828312)) (node (node (lf 6715398561535624495238) (lf 1130517868967493702) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 44535388872717) (lf 3260681) (lf 138549740404822))) (node (node (node (lf 9739988966106397196292) (lf 891797947766325260) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4362477613) (lf 9076861030542101807152) (lf 4362477613) (lf 4362477613)) (lf 1990891) (lf 3482023)) (node (node (lf 5435957257) (lf 738675561106538518) (lf 5435957257) (lf 5435957257)) (lf 9076653868811560468630) (lf 1135037413930598572) (lf 878297596391964716)) (node (node (lf 516111) (lf 891809493645049904) (lf 516111) (lf 516111)) (lf 141300197695665) (lf 16443580601) (lf 1144014369366392856)) (node (node (lf 97318121808009) (lf 1130533262801600592) (lf 97318121808009) (lf 97318121808009)) (lf 5436399631) (lf 3211559) (lf 819750795464851502))))) (node (node (node (node (node (lf 90119) (lf 1135012667535917120) (lf 90119) (lf 90119)) (node (lf 101716705222793) (lf 1107999867945271376) (lf 101716705222793) (lf 101716705222793)) (lf 1504262754050588686) (lf 3375405)) (node (node (lf 92918464454791) (lf 1130531059214909452) (lf 92918464454791) (lf 92918464454791)) (node (lf 106114751783081) (lf 9076861061328427384936) (lf 106114751783081) (lf 106114751783081)) (lf 8929278100447367282850) (lf 3449251)) (node (node (lf 97316511015049) (lf 828747553654112278) (lf 97316511015049) (lf 97316511015049)) (lf 1405154423445291032) (lf 1957999) (lf 94568939520044)) (node (node (lf 794653) (lf 1130531061630828592) (lf 794653) (lf 794653)) (lf 1153027620096901296) (lf 1908921) (lf 1135019264605519896))) (node (node (node (lf 1089541) (lf 1130481580922486792) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 1099008061853302892) (lf 26941055082509) (lf 26941055082509)) (lf 64327672045589) (lf 3391803)) (node (node (lf 42333143965709) (lf 1130494775464869902) (lf 42333143965709) (lf 42333143965709)) (lf 31339638579237) (lf 16443547845) (lf 89619861536784)) (node (node (lf 15944596496403) (lf 1107970730551590934) (lf 15944596496403) (lf 15944596496403)) (lf 1564851) (lf 7449944113) (lf 92368640638992)) (node (node (lf 1466531) (lf 1130517868027969592) (lf 1466531) (lf 1466531)) (lf 14027382981) (lf 9445872513899808129212) (lf 100062001020956))) (node (node (node (lf 13221601413) (lf 1130517864806744072) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 7674584199774221926408) (lf 130303739076749) (lf 130303739076749)) (lf 1663131) (lf 3342663)) (node (node (lf 1171471) (lf 1130534357884059662) (lf 1171471) (lf 1171471)) (lf 134702322458773) (lf 15638257831) (lf 107213926793240)) (node (node (lf 3691192343) (lf 1098968479434702884) (lf 3691192343) (lf 3691192343)) (lf 4094009373) (lf 16443662517) (lf 7527046280379342618640)) (node (node (lf 1368103) (lf 1062957274601717828) (lf 1368103) (lf 1368103)) (lf 1712265) (lf 3187075) (lf 918833291304992820))) (node (node (node (lf 11208302727) (lf 698140415009931276) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221927) (lf 7674737337554715590692) (lf 131403519221927) (lf 131403519221927)) (lf 827427) (lf 3490145)) (node (node (lf 1140973577) (lf 1044920335634071572) (lf 1140973577) (lf 1140973577)) (lf 101717107957927) (lf 1941613) (lf 95668786282531)) (node (node (lf 3825410071) (lf 1130534359494672422) (lf 3825410071) (lf 3825410071)) (lf 8523341871) (lf 16577896633) (lf 11274977304)) (node (node (lf 97318121824421) (lf 1071965573368102982) (lf 97318121824421) (lf 97318121824421)) (lf 100344827939109294114947084) (lf 3522835) (lf 9297969755648862617644)))) (node (node (node (node (lf 1106053) (lf 85221278965768) (lf 1106053) (lf 1106053)) (node (lf 8560081976655523119240) (lf 1062977065811017832) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 794705) (lf 3408175)) (node (node (lf 9731907717) (lf 1130534357749841932) (lf 9731907717) (lf 9731907717)) (lf 97318390276241) (lf 7047258181) (lf 3391869)) (node (node (lf 114910844559501) (lf 891797948437413910) (lf 114910844559501) (lf 114910844559501)) (lf 12416639157) (lf 7449960495) (lf 918829992434565166)) (node (node (lf 794641) (lf 1130534360165761072) (lf 794641) (lf 794641)) (lf 1630403) (lf 1007731) (lf 94569274638364))) (node (node (node (lf 4630585349) (lf 738675560167014408) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 1130538762238869612) (lf 59926403915789) (lf 59926403915789)) (lf 47834326425623) (lf 3350935)) (node (node (lf 81000833945388945089052676) (lf 1130504671069667342) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 33538930286613) (lf 7449944167) (lf 878296495001272336)) (node (node (lf 46731190542357) (lf 747687708499165220) (lf 46731190542357) (lf 46731190542357)) (lf 1466539) (lf 7315529777) (lf 918813493921284112)) (node (node (lf 10773348927598900822020) (lf 1130533261190987832) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1712327) (lf 1720444884832075838) (lf 112156629106716))) (node (node (node (lf 1105927) (lf 1130533257969762312) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 9076861010750892507148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8389402717) (lf 3539279)) (node (node (lf 96216999387271) (lf 738675560972320788) (lf 96216999387271) (lf 96216999387271)) (lf 9002839869819446395028) (lf 16577781959) (lf 11275624476)) (node (node (lf 47832446984211) (lf 1130504672680280102) (lf 47832446984211) (lf 47832446984211)) (lf 12953559213) (lf 1135041812513980596) (lf 94560953008152)) (node (node (lf 10847144912192639614982) (lf 1098986071620747332) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 630859) (lf 3318163) (lf 1135007172930797622))) (node (node (node (lf 13355835527) (lf 1130494775330652172) (lf 13355835527) (lf 13355835527)) (node (lf 7010555477762724118670) (lf 9002947946860493013028) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1892581) (lf 3178857)) (node (node (lf 44533509398543) (lf 1071941933398343700) (lf 44533509398543) (lf 44533509398543)) (lf 135802102669463) (lf 7315693645) (lf 107215269986368)) (node (node (lf 31337759285257) (lf 1130538757541249062) (lf 31337759285257) (lf 31337759285257)) (lf 17114341567) (lf 2023657) (lf 918828887084204056)) (node (node (lf 101716705222823) (lf 1107994370387132486) (lf 101716705222823) (lf 101716705222823)) (lf 130305886822541) (lf 3490079) (lf 918828888426643500)))) (node (node (node (node (lf 1597573) (lf 107762542403652) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1099005862830047336) (lf 1400875) (lf 1400875)) (lf 14027432081) (lf 3244337)) (node (node (lf 1138699) (lf 1130538755796418572) (lf 1138699) (lf 1138699)) (lf 797232803100295312) (lf 7852564549) (lf 3539325)) (node (node (lf 7674638247921714299016) (lf 1044920335768289302) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953526453) (lf 131407344877742) (lf 105564055797824)) (node (node (lf 4362280977) (lf 1130538758212337712) (lf 4362280977) (lf 4362280977)) (lf 11953940561512599404548) (lf 2056435) (lf 11275075612))) (node (node (node (lf 4630683653) (lf 1130500272620437512) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 1108016360619688046) (lf 130303739125925) (lf 130303739125925)) (lf 1558312547454173258) (lf 3195205)) (node (node (lf 112711552868493) (lf 1130512367651176462) (lf 112711552868493) (lf 112711552868493)) (lf 64324987297813) (lf 7449927751) (lf 918823943845543952)) (node (node (lf 83418980840616371656237060) (lf 891802896575283236) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 2056363) (lf 111830139851395719213236274) (lf 774711504548495376)) (node (node (lf 99517145063557) (lf 1130538758749208632) (lf 99517145063557) (lf 99517145063557)) (lf 1630345) (lf 9445881521099733975230) (lf 139646433230876))) (node (node (node (lf 4764803079) (lf 1130537656016338952) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060943) (lf 9076861015148939018260) (lf 61026184060943) (lf 61026184060943)) (lf 8389369933) (lf 3359067)) (node (node (lf 95667176464522) (lf 1130500273425743892) (lf 95667176464522) (lf 95667176464522)) (lf 31339772796967) (lf 1908841) (lf 95668450738204)) (node (node (lf 10134634630) (lf 1130512369261789222) (lf 10134634630) (lf 10134634630)) (lf 16980091053) (lf 69826975031351) (lf 105557411463192)) (node (node (lf 127005875314855) (lf 140750642962500) (lf 127005875314855) (lf 127005875314855)) (lf 59928551710789) (lf 3178761) (lf 1135019267558703180))) (node (node (node (lf 7305658333200028598407) (lf 1130504670935449612) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288719405) (lf 9076861023945032040484) (lf 3288719405) (lf 3288719405)) (lf 1925351) (lf 3342697)) (node (node (lf 3288473613) (lf 1107970730417373204) (lf 3288473613) (lf 3288473613)) (lf 9076653869361651925142) (lf 68726792233005) (lf 13087604820)) (node (node (lf 1946329101) (lf 1130504673351368752) (lf 1946329101) (lf 1946329101)) (lf 4362575929) (lf 2105589) (lf 98962489376792)) (node (node (lf 128105521160359) (lf 1044949473161969744) (lf 128105521160359) (lf 128105521160359)) (lf 8707854107422429315212) (lf 3309861) (lf 1144008871808598060)))) (node (node (node (node (lf 1597575) (lf 135250333098102) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 140753058881640) (lf 11745468587) (lf 11745468587)) (lf 64327135158341) (lf 3424567)) (node (node (lf 11476770955) (lf 1130484879860072462) (lf 11476770955) (lf 11476770955)) (lf 1466419) (lf 15638241445) (lf 3441023)) (node (node (lf 1543675923) (lf 1071941933532561430) (lf 1543675923) (lf 1543675923)) (lf 1564861) (lf 7449976937) (lf 92368640606224)) (node (node (lf 352291) (lf 1130511270958104632) (lf 352291) (lf 352291)) (lf 1630279) (lf 14020088513050138345532) (lf 918828887084204060))) (node (node (node (lf 11074084997) (lf 1130511267736879112) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511117) (lf 1130538762775740532) (lf 103915728511117) (lf 103915728511117)) (lf 1826971) (lf 3162439)) (node (node (lf 7527046280383705464964) (lf 1130531059349127182) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 103916265447589) (lf 6912794663) (lf 13086457880)) (node (node (lf 98966046916740) (lf 1130517866685792292) (lf 98966046916740) (lf 98966046916740)) (lf 4362575917) (lf 2007157) (lf 92368641196048)) (node (node (lf 8412526040113757855906) (lf 936856485035114564) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14027366537) (lf 17249067201) (lf 94569275064364))) (node (node (node (lf 4764917767) (lf 140754333794312) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122169870) (lf 7674593222366639472676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 193520556802128) (lf 3490139)) (node (node (lf 9346855575561) (lf 891797948303196180) (lf 9346855575561) (lf 9346855575561)) (lf 65424767508519) (lf 1908905) (lf 13087014940)) (node (node (lf 100065692762246) (lf 1130531060959739942) (lf 100065692762246) (lf 100065692762246)) (lf 4228309039) (lf 1144050111280365750) (lf 139646432673816)) (node (node (lf 8486322024707362447522) (lf 1044943975603830854) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 51132727140365) (lf 3293449) (lf 138549740404832))) (node (node (node (lf 1188959098322862084) (lf 1130512367516958732) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288702993) (lf 9076861034940148318264) (lf 3288702993) (lf 3288702993)) (lf 1925315) (lf 3424627)) (node (node (lf 44533509398537) (lf 747682760361295894) (lf 44533509398537) (lf 44533509398537)) (lf 1515577) (lf 1067481769849749676) (lf 864785697394393132)) (node (node (lf 157234323701774) (lf 1130512369932877872) (lf 157234323701774) (lf 157234323701774)) (lf 869299194305118384) (lf 2007225) (lf 105558888153112)) (node (node (lf 128104984289445) (lf 1071971070926241872) (lf 128104984289445) (lf 128104984289445)) (lf 7449747471) (lf 3227943) (lf 9371765740242601426990))))) (node (node (node (node (node (lf 548871) (lf 138546787385428) (lf 548871) (lf 548871)) (node (lf 128104984289417) (lf 1130538760359821392) (lf 128104984289417) (lf 128104984289417)) (lf 1712209) (lf 3391789)) (node (node (lf 9731907719) (lf 1062934733606715404) (lf 9731907719) (lf 9731907719)) (node (lf 97318524493969) (lf 9076870070726705397868) (lf 97318524493969) (lf 97318524493969)) (lf 1876069) (lf 3187075)) (node (node (lf 114908697059465) (lf 1130504671606538262) (lf 114908697059465) (lf 114908697059465)) (lf 1405158271937331224) (lf 1040495) (lf 107213927219244)) (node (node (lf 204817) (lf 1062946279485440048) (lf 204817) (lf 204817)) (lf 565315) (lf 2056315) (lf 6443155480))) (node (node (node (lf 872488965) (lf 698139315229851656) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 1130537662727225452) (lf 59926672416805) (lf 59926672416805)) (lf 64327135043605) (lf 3473723)) (node (node (lf 42333143932933) (lf 792718756098211854) (lf 42333143932933) (lf 42333143932933)) (lf 64325255864371) (lf 16443547813) (lf 92369916657680)) (node (node (lf 46731190509587) (lf 1130538756467507222) (lf 46731190509587) (lf 46731190509587)) (lf 1564843) (lf 7449747505) (lf 774698303697944592)) (node (node (lf 1351717) (lf 1044936279022436408) (lf 1351717) (lf 1351717)) (lf 1630405) (lf 9335178535360133824700) (lf 105559559241756))) (node (node (node (lf 11074183301) (lf 1044920334828765192) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 7305658325498614562824) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 9224371956932425629850) (lf 3457357)) (node (node (lf 139279) (lf 1130538755930636302) (lf 139279) (lf 139279)) (lf 6936804533563976614036) (lf 16577847527) (lf 107215269134360)) (node (node (lf 47832447000599) (lf 140748495478820) (lf 47832447000599) (lf 47832447000599)) (lf 8389107757) (lf 139104664576181) (lf 7527055287578597376016)) (node (node (lf 10846928735012479320070) (lf 1130533261996294212) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 15638077577) (lf 3195139) (lf 98967321477172))) (node (node (node (lf 13355786375) (lf 1130485979237498892) (lf 13355786375) (lf 13355786375)) (node (lf 105015240155279) (lf 8560226089090658467876) (lf 105015240155279) (lf 105015240155279)) (lf 942183) (lf 3514795)) (node (node (lf 26939175854089) (lf 1130531059751780372) (lf 26939175854089) (lf 26939175854089)) (lf 105015777091751) (lf 8389501035) (lf 95668787241006)) (node (node (lf 31337759301641) (lf 1098969578946330662) (lf 31337759301641) (lf 31337759301641)) (lf 1040447) (lf 17249001705) (lf 11274993688)) (node (node (lf 101716168335525) (lf 1130534361642156102) (lf 101716168335525) (lf 101716168335525)) (lf 130306155323589) (lf 3195157) (lf 7084369473998944649260)))) (node (node (node (node (lf 1138821) (lf 85221547401228) (lf 1138821) (lf 1138821)) (node (lf 8560118005452542083208) (lf 1130533264412213352) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 663569) (lf 3457327)) (node (node (lf 11342520453) (lf 1098963530625744908) (lf 11342520453) (lf 11342520453)) (lf 106114751766673) (lf 7047258149) (lf 3416479)) (node (node (lf 114910844559497) (lf 1130512368188047382) (lf 114910844559497) (lf 114910844559497)) (lf 106115288719529) (lf 8523735087) (lf 918841538044854318)) (node (node (lf 794689) (lf 1098975076504469552) (lf 794689) (lf 794689)) (lf 1663171) (lf 1007723) (lf 95668786282524))) (node (node (node (lf 2483134469) (lf 747682759421771784) (lf 2483134469) (lf 2483134469)) (node (lf 90671650296583557193433100) (lf 140754334613612) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 65426780905495) (lf 3408193)) (node (node (lf 81000834017446539126980612) (lf 882790748645785614) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 31339638464533) (lf 7986815079) (lf 783715955024183312)) (node (node (lf 46732801155093) (lf 792723704772952100) (lf 46732801155093) (lf 46732801155093)) (lf 1466523) (lf 7047094321) (lf 79170474573840)) (node (node (lf 99517413531813) (lf 1071957876786708536) (lf 99517413531813) (lf 99517413531813)) (lf 15638077639) (lf 14093884496544902529086) (lf 6443139100))) (node (node (node (lf 1006706695) (lf 1071941932593037320) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 7674584203072756809742) (lf 1433647) (lf 1433647)) (lf 6510321693) (lf 3375445)) (node (node (lf 783705509597364358) (lf 747682760227078164) (lf 783705509597364358) (lf 783705509597364358)) (lf 9002857884217955877012) (lf 16577781927) (lf 13087604764)) (node (node (lf 5838921751) (lf 882796796832153638) (lf 5838921751) (lf 5838921751)) (lf 16980123837) (lf 2023543) (lf 95660598853656)) (node (node (lf 100617059377319) (lf 1130537660042870852) (lf 100617059377319) (lf 100617059377319)) (lf 614411) (lf 3350935) (lf 105564391342144))) (node (node (node (lf 11208417415) (lf 792718755963994124) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715651750) (lf 9076734923155465437220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1925349) (lf 3211625)) (node (node (lf 1140957193) (lf 1130534358286712852) (lf 1140957193) (lf 1140957193)) (lf 135801968320663) (lf 8389501005) (lf 112161460944931)) (node (node (lf 3825410057) (lf 140748629696550) (lf 3825410057) (lf 3825410057)) (lf 12819292335) (lf 16577798329) (lf 94564442800152)) (node (node (lf 97318121824393) (lf 1130538759688732742) (lf 97318121824393) (lf 97318121824393)) (lf 8707854109071898132676) (lf 3178789) (lf 9298077842039919706156)))) (node (node (node (node (lf 1138823) (lf 114359612170320) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 1130537662458789992) (lf 3154485291) (lf 3154485291)) (lf 14027423888) (lf 3309873)) (node (node (lf 1006739467) (lf 140747891376140) (lf 1006739467) (lf 1006739467)) (lf 864788446912544912) (lf 7852564517) (lf 3359103)) (node (node (lf 936845489248256140) (lf 1130531059885998102) (lf 936845489248256140) (lf 936845489248256140)) (lf 12953526441) (lf 139654017663150) (lf 107215269396544)) (node (node (lf 6509764625) (lf 140749300785200) (lf 6509764625) (lf 6509764625)) (lf 11953940565910645915652) (lf 2056427) (lf 139649252048924))) (node (node (node (lf 4630814725) (lf 828747552714588168) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511141) (lf 1130538762373087342) (lf 103915728511141) (lf 103915728511141)) (lf 2056413) (lf 3227973)) (node (node (lf 112711552835717) (lf 936833944174329870) (lf 112711552835717) (lf 112711552835717)) (lf 93089501971846011145191444) (lf 7449927719) (lf 918841536031588368)) (node (node (lf 10000416900) (lf 1130512369127571492) (lf 10000416900) (lf 10000416900)) (lf 2056347) (lf 16577896691) (lf 783718703803252752)) (node (node (lf 125906229469349) (lf 140754334187576) (lf 125906229469349) (lf 125906229469349)) (lf 15637995657) (lf 9408965512754617893054) (lf 810742502201393196))) (node (node (node (lf 2617368583) (lf 1107970729612066824) (lf 2617368583) (lf 2617368583)) (node (lf 25841409253391) (lf 7674584207470803320854) (lf 25841409253391) (lf 25841409253391)) (lf 6241755165) (lf 3391835)) (node (node (lf 95667176464518) (lf 1130504671472320532) (lf 95667176464518) (lf 95667176464518)) (lf 65424767508531) (lf 197919140266084) (lf 107214061027356)) (node (node (lf 12215050386) (lf 936839992360697894) (lf 12215050386) (lf 12215050386)) (lf 1564735) (lf 13798732086116386390070) (lf 112155286536216)) (node (node (lf 127004935774343) (lf 140754334285892) (lf 127004935774343) (lf 127004935774343)) (lf 42336231399437) (lf 3211529) (lf 1144026466813460556))) (node (node (node (lf 1122313) (lf 882790748511567884) (lf 1122313) (lf 1122313)) (node (lf 4362477615) (lf 8560181054193896308774) (lf 4362477615) (lf 4362477615)) (lf 1892547) (lf 3285391)) (node (node (lf 44533509398541) (lf 1130538756333289492) (lf 44533509398541) (lf 44533509398541)) (lf 9076626847213796245654) (lf 139104127393965) (lf 139651064332414)) (node (node (lf 33537050976269) (lf 882802294390292528) (lf 33537050976269) (lf 33537050976269)) (lf 4362543153) (lf 17248985273) (lf 864791188308672536)) (node (node (lf 128104447402121) (lf 1130531063778312272) (lf 128104447402121) (lf 128104447402121)) (lf 5436432455) (lf 3326245) (lf 9372080991117006307372)))) (node (node (node (node (lf 1204363) (lf 698134917183275016) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 140754334580840) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 46734814781461) (lf 3178809)) (node (node (lf 1155085) (lf 698140415144149006) (lf 1155085) (lf 1155085)) (lf 3691421747) (lf 16443613413) (lf 3473791)) (node (node (lf 5570207763) (lf 1130534358420930582) (lf 5570207763) (lf 5570207763)) (lf 1548467) (lf 7449976913) (lf 783705503086870544)) (node (node (lf 1351843) (lf 891813891691561016) (lf 1351843) (lf 1351843)) (lf 5839052807) (lf 141304224719085) (lf 94564442800156))) (node (node (node (lf 13221568645) (lf 891797947497889800) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 140754334695542) (lf 130304007577741) (lf 130304007577741)) (lf 2056403) (lf 3211591)) (node (node (lf 918828891648401546) (lf 1062934733740933134) (lf 918828891648401546) (lf 918828891648401546)) (lf 101716973625493) (lf 16040927463) (lf 11275624472)) (node (node (lf 12080816260) (lf 1044925283906158628) (lf 12080816260) (lf 12080816260)) (lf 8389140541) (lf 68727329169461) (lf 6420241635954756255760)) (node (node (lf 8412490009117514285188) (lf 1130517868833275972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1908933) (lf 17249050817) (lf 1135001675372658732))) (node (node (node (lf 4765048839) (lf 698136016963354636) (lf 4765048839) (lf 4765048839)) (node (lf 97318524510375) (lf 7674638258362913259556) (lf 97318524510375) (lf 97318524510375)) (lf 843877) (lf 3539291)) (node (node (lf 1140973581) (lf 1130512368053829652) (lf 1140973581) (lf 1140973581)) (lf 65424767508503) (lf 7449976939) (lf 94569274638371)) (node (node (lf 1677910037) (lf 1062940781927301158) (lf 1677910037) (lf 1677910037)) (lf 516151) (lf 17249001717) (lf 100066832859160)) (node (node (lf 8486285992611741450374) (lf 1130531063107223622) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 59928820162573) (lf 3326217) (lf 6715398563727063498796))) (node (node (node (lf 1188963496369373188) (lf 936833944040112140) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11215908654132681342992) (lf 9076861041537218084932) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1925283) (lf 3309941)) (node (node (lf 79724190736521) (lf 1130494776001740822) (lf 79724190736521) (lf 79724190736521)) (lf 31339772813337) (lf 1135037413930401964) (lf 878307491996762156)) (node (node (lf 237593) (lf 936845489918836784) (lf 237593) (lf 237593)) (lf 1153027620231151800) (lf 2105577) (lf 105559559241752)) (node (node (lf 101716168319113) (lf 1130534362313244752) (lf 101716168319113) (lf 101716168319113)) (lf 7449698375) (lf 3260711) (lf 864786792409727022))))) (node (node (node (node (node (lf 155659) (lf 139646433230932) (lf 155659) (lf 155659)) (node (lf 6789194545579406164104) (lf 140751448268880) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 663629) (lf 3457325)) (node (node (lf 11342520455) (lf 1130533258238197772) (lf 11342520455) (lf 11342520455)) (node (lf 106114751783057) (lf 9076897092324469669996) (lf 106114751783057) (lf 106114751783057)) (lf 7315726437) (lf 3219847)) (node (node (lf 114910844559503) (lf 882790749182656534) (lf 114910844559503) (lf 114910844559503)) (lf 1405158271937314840) (lf 8523735087) (lf 1135001675037114412)) (node (node (lf 532505) (lf 1130533260654116912) (lf 532505) (lf 532505)) (lf 581699) (lf 1024123) (lf 138546787385368))) (node (node (node (lf 1409359877) (lf 698140414741495816) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416781) (lf 1108015261108060268) (lf 59926672416781) (lf 59926672416781)) (lf 12544200348022960848916) (lf 3506491)) (node (node (lf 42334217805837) (lf 1130500273023090702) (lf 42334217805837) (lf 42334217805837)) (lf 29140480991253) (lf 15369543845) (lf 107213659176976)) (node (node (lf 46732801122323) (lf 140747891458070) (lf 46732801122323) (lf 46732801122323)) (lf 1564827) (lf 7315726417) (lf 783705503086903312)) (node (node (lf 10773132750418740527108) (lf 1130531062167699512) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 15637995717) (lf 1720444884832141422) (lf 1135012667535654940))) (node (node (node (lf 13221666949) (lf 1130531058946473992) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 9076861008551869251592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6510321749) (lf 3408207)) (node (node (lf 3154255887) (lf 140754333843470) (lf 3154255887) (lf 3154255887)) (lf 9002857885867424759972) (lf 16040911047) (lf 112163272884248)) (node (node (lf 3691175955) (lf 792724804284579878) (lf 3691175955) (lf 3691175955)) (lf 8389107741) (lf 16980549813) (lf 7527091316375616405520)) (node (node (lf 10847144912193109418018) (lf 1071964473856475204) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1908873) (lf 3219847) (lf 918834390816620598))) (node (node (node (lf 10134610055) (lf 738675560435449868) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221903) (lf 8707800041680603316260) (lf 131403519221903) (lf 131403519221903)) (lf 843843) (lf 3162467)) (node (node (lf 44531361898505) (lf 1062934734143586324) (lf 44531361898505) (lf 44531361898505)) (lf 101717107859607) (lf 68726792478797) (lf 98967321215011)) (node (node (lf 1677893641) (lf 1130537658029604902) (lf 1677893641) (lf 1677893641)) (lf 12953575607) (lf 2105591) (lf 11275075608)) (node (node (lf 92919941079177) (lf 1098987171132375110) (lf 92919941079177) (lf 92919941079177)) (lf 114912724033677) (lf 3277079) (lf 864785692898099244)))) (node (node (node (node (lf 1204357) (lf 90170356359204) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 1071984265065775208) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6510223437) (lf 3506479)) (node (node (lf 11342585993) (lf 1130537656284774412) (lf 11342585993) (lf 11342585993)) (lf 106114751733905) (lf 7315693637) (lf 3441021)) (node (node (lf 792713258540826760) (lf 936833944711200790) (lf 792713258540826760) (lf 792713258540826760)) (lf 12953526455) (lf 139654017663206) (lf 1144021519413788718)) (node (node (lf 6509797401) (lf 1130537658700693552) (lf 6509797401) (lf 6509797401)) (lf 1613893) (lf 2072827) (lf 105564391079964))) (node (node (node (lf 4630618117) (lf 1130494775062216712) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651620) (lf 1099009161364930670) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1540278906820018198) (lf 3547567)) (node (node (lf 95117487743109) (lf 1130511268139532302) (lf 95117487743109) (lf 95117487743109)) (lf 64325255864357) (lf 7047274567) (lf 878297594512916496)) (node (node (lf 46732801187861) (lf 828752501791981604) (lf 46732801187861) (lf 46732801187861)) (lf 2056371) (lf 1657385143260282928) (lf 79171279880208)) (node (node (lf 95119098552453) (lf 1130534360702631992) (lf 95119098552453) (lf 95119098552453)) (lf 14027382921) (lf 141304358953199) (lf 6443155484))) (node (node (node (lf 1543577607) (lf 1130534357481406472) (lf 1543577607) (lf 1543577607)) (node (lf 26941189316623) (lf 9076861011850404134926) (lf 26941189316623) (lf 26941189316623)) (lf 6241820749) (lf 3391829)) (node (node (lf 79174434898054) (lf 1130494775867523092) (lf 79174434898054) (lf 79174434898054)) (lf 9002857885867424645268) (lf 15503777959) (lf 94568939094044)) (node (node (lf 84023517546404981246148614) (lf 1130511269750145062) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12685058221) (lf 69826975260727) (lf 98959536390168)) (node (node (lf 96218610196615) (lf 1107993270875504708) (lf 96218610196615) (lf 96218610196615)) (lf 1679437) (lf 3482023) (lf 112161461010508))) (node (node (node (lf 13355901063) (lf 1130500272888872972) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715651726) (lf 1153035864822644772) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1876163) (lf 3260777)) (node (node (lf 26939175837705) (lf 1098963531162615828) (lf 26939175837705) (lf 26939175837705)) (lf 7010591510958326464662) (lf 8389500973) (lf 112161461657676)) (node (node (lf 1269907) (lf 140754334040102) (lf 1269907) (lf 1269907)) (lf 17114325175) (lf 2023609) (lf 864786790262095896)) (node (node (lf 128104984289447) (lf 140750777180230) (lf 128104984289447) (lf 128104984289447)) (lf 8117504253868195217548) (lf 3195173) (lf 94564443127852)))) (node (node (node (node (lf 1204359) (lf 129752774959212) (lf 1204359) (lf 1204359)) (node (lf 3154468875) (lf 1108013062084804712) (lf 3154468875) (lf 3154468875)) (lf 5839167571) (lf 3424565)) (node (node (lf 2885804043) (lf 140754333827084) (lf 2885804043) (lf 2885804043)) (lf 864788446912512144) (lf 6778560549) (lf 3383707)) (node (node (lf 936845489248256136) (lf 1062934734277804054) (lf 936845489248256136) (lf 936845489248256136)) (lf 499763) (lf 139654017630382) (lf 112163273048140)) (node (node (lf 303139) (lf 140754334122032) (lf 303139) (lf 303139)) (lf 13758931077) (lf 14020088513050675347548) (lf 810742494416699420))) (node (node (node (lf 9463472261) (lf 1130504670667014152) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 140753461534830) (lf 97318390243469) (lf 97318390243469)) (lf 1810587) (lf 3293509)) (node (node (lf 774698310208405636) (lf 1130517865209397262) (lf 774698310208405636) (lf 774698310208405636)) (lf 101716973740197) (lf 7986798663) (lf 1144021517400522768)) (node (node (lf 12080816274) (lf 936838892849070116) (lf 12080816274) (lf 12080816274)) (lf 9224227824150015983770) (lf 16577880275) (lf 819747500822282256)) (node (node (lf 125905424130181) (lf 891820488761327684) (lf 125905424130181) (lf 125905424130181)) (lf 1712325) (lf 17249067261) (lf 918828893258481708))) (node (node (node (lf 4764852231) (lf 1130538755527983112) (lf 4764852231) (lf 4764852231)) (node (lf 34637770711055) (lf 7305658333195195957270) (lf 34637770711055) (lf 34637770711055)) (lf 8389369885) (lf 3440987)) (node (node (lf 95667109314694) (lf 882790749048438804) (lf 95667109314694) (lf 95667109314694)) (lf 65425170178103) (lf 1908967) (lf 107215269134364)) (node (node (lf 100065692762246) (lf 1130517866820010022) (lf 100065692762246) (lf 100065692762246)) (lf 532543) (lf 17114783987) (lf 6442680344)) (node (node (lf 100617059360903) (lf 936857584546742342) (lf 100617059360903) (lf 100617059360903)) (lf 59928820162629) (lf 3227913) (lf 138549740404820))) (node (node (node (lf 9739988966106397196292) (lf 1130511268005314572) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719377) (lf 9076861025044543668262) (lf 3288719377) (lf 3288719377)) (lf 1892515) (lf 3375473)) (node (node (lf 3288473609) (lf 140754333892628) (lf 3288473609) (lf 3288473609)) (lf 9076653869361651826838) (lf 1135037413930598604) (lf 783720904101576748)) (node (node (lf 188431) (lf 1130511270421233712) (lf 188431) (lf 188431)) (lf 11806208975238779568176) (lf 2007273) (lf 100062001020952)) (node (node (lf 101716705222821) (lf 1062963871671484496) (lf 101716705222821) (lf 101716705222821)) (lf 7449747527) (lf 3162407) (lf 7527091332868290822190)))) (node (node (node (node (lf 1597587) (lf 1130480481410842632) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1071986464089030764) (lf 1417261) (lf 1417261)) (lf 64327135158293) (lf 3277113)) (node (node (lf 24740957888523) (lf 738675560569667598) (lf 24740957888523) (lf 24740957888523)) (lf 12282405043) (lf 15906676933) (lf 3506559)) (node (node (lf 10109185075051545919507) (lf 1098963531296833558) (lf 10109185075051545919507) (lf 10109185075051545919507)) (lf 1548443) (lf 7449976881) (lf 918813493921251344)) (node (node (lf 1368227) (lf 1130512370469748792) (lf 1368227) (lf 1368227)) (lf 12027736550504384708614) (lf 9445872513900345131196) (lf 95663954444316))) (node (node (node (lf 10000375941) (lf 1130512367248523272) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 6124994647185017716744) (lf 103915460010125) (lf 103915460010125)) (lf 1728667) (lf 3260743)) (node (node (lf 918828891447050372) (lf 1130533258372415502) (lf 918828891447050372) (lf 918828891447050372)) (lf 134702591025317) (lf 16577798375) (lf 13087604760)) (node (node (lf 1237015) (lf 1062939682415673380) (lf 1237015) (lf 1237015)) (lf 4094074925) (lf 13724904574675183108148) (lf 6641602564839673528336)) (node (node (lf 8412526037914533249156) (lf 1044942876092203076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1613961) (lf 141304291885248) (lf 918829992770109486))) (node (node (node (lf 9597689991) (lf 1130481581190922252) (lf 9597689991) (lf 9597689991)) (node (lf 105015240155303) (lf 7674674287159932289060) (lf 105015240155303) (lf 105015240155303)) (lf 942181) (lf 3318163)) (node (node (lf 26939175854093) (lf 936833944576983060) (lf 26939175854093) (lf 26939175854093)) (lf 65424633159703) (lf 16040960235) (lf 94569275613228)) (node (node (lf 13745439023113) (lf 1130533259983028262) (lf 13745439023113) (lf 13745439023113)) (lf 8523341879) (lf 16577896681) (lf 105564391079960)) (node (node (lf 8486322021408760414342) (lf 1062958374113345606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 59929625468997) (lf 3195149) (lf 7527082324569524437036))) (node (node (node (lf 1188963496839159814) (lf 1130517865075179532) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 97318524526761) (lf 9076861042636729712710) (lf 97318524526761) (lf 97318524526761)) (lf 1990851) (lf 3252619)) (node (node (lf 97316511015053) (lf 792718756635082774) (lf 97316511015053) (lf 97316511015053)) (lf 11511056563710617616408) (lf 9298226494919463764140) (lf 918828892922937388)) (node (node (lf 237585) (lf 1130517867491098672) (lf 237585) (lf 237585)) (lf 1153027620231151792) (lf 17248886969) (lf 1144019866924613656)) (node (node (lf 128105521160357) (lf 1098992668690514000) (lf 128105521160357) (lf 128105521160357)) (lf 5033746447) (lf 3309863) (lf 864790090944610356))))))
set_option maxRecDepth 524288 in
private def p22978 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe861c583a096c709a45b84b1996ea29b2213c23b084d29be0cc8b18884f297c521816d084e0e2c5218a6f155f012c0288aaf14b529be1d28a61005601f45b18a6d0ace29ba5b8c52314d12da60288b69033e296a5b1c5dd0c5619cc5b143a180e20e825b7c4330ca31944341865696d301440278a5b14aa0b9c0ac476389622c92213ca4314ca298c02984270af629ac5bb86710cbe176c5b68053070e15bc5368a650af629ac5bb866b0d0a18ec58a8a55095e19c432f85db0bee04845b48a61008e04e41858b6f02ae296c0338b251499109e5218a6314be109c532802702d62c4c244866194d615cc53744279486297c0b684268c9f03bc03d442796e22994269876507921d8c3b3838f082e111c213864f0d1a198422d4b7789122c22599c4cd16652dd62668b7394ca14a42918a6714de29a4576c4df15d92dc6532827109a608ec1084b6f870e014c58a8a5500da055c0908b6d94a2009c5b5c16700f92da601586710cbe176c5b3c0f700f52d965508b0896c729945b0c4ad14912d7e2ce84f696bb01ac5774b5b82d60ac45ac453f8926109429f4b5985b6168c0404b57803a035a5a5c05d1695188634b862106312d561df8a60964b06645924b5381ee00025a8c16516a11f1624c807e829f10b416e814e8597294452f8a6b05960ac421287c496a301f456f8b4f85b22ca25a6c16914a12d2e5948b4985a2055a5a3c46d0a252d1616c81ca96870fac1cc408183320202561c26115852d0623a847700412cfe12680d0847b0e1c16f8b15165208f43204b3d89be143c2ab848296771a1c33484688c6f067c0ef45cb8b9618da59cc67f00f12cde0b38a50966b026407f80d095d70664028808189722baa03fc4df09f5000603f800101012cce17481de96630e140158394965f137c2894b2d86ea0c1233fc67f0c652c9e0cc84b905be072a532cb2714c92cae534840114992ca60cc84bb03952b1e2618ac6964f15f45374ae18332059416c8ae100fd2c9612781c89647093406b4b2184c62b0a58ecb1d1486018402f8a55163f05dc5264b1d94ce036407180f7149a297428d8a691637099c06940c78332031a581c67109a92bde16c82b10b46179a11ec65f0bfd02ee11e80bb079e0fac530802b072524ee0058015090e299c245823d14c20fac05d4937890e135223cc4c50ab611e428c426595aa19aa11dc58114dd068e06c802714a204840158a61071218fc011893b126e03dc0718a5d149a026401081a3034208ec19b826515ed08ee11d8b02963309440e4453595de2932251c5350946120a167c38500b610b40a7cb15059e053a58bc2df0bcd29261d284d50916298231fc029004a2922167c2cf0c7d2c5625b842d073d2c4e58480530ce22c4603e82f78cbe176a17ac2f506460bda018c1970061179e0cc85e6961f093406a4b0d801e002c0a84aa78332072456f807c8bcf12c402c81ca859f19d42f342cb859e0c74165415980e22a9a0aac159002e0552280c19d008206e227ec50108da13f2585c6910c0f19e43034b09895e1352583c21504b52c1625381c08d17096c345868d0c152c0e04c80b696030db41774aff8902008257ec12102a5031e2fb80c703912bee2c880d4952b096c2c48a948353065c016822b03512be6090813895ef02640664af5813202ea579c4cd03c105fe0c5817e8d431a84314c3190c5e18a230dc6830c3505fe0c2817f0ead2bc60b880b895df02640674aed8b5e143a575c2db03952ba61b4837a95cf0a7c19b4ae5863e0cc41224ae3833e13242414a7580a2014c53a4ae183962b7e23985d295bb01ec2f7c5ef0cff1a1c2ea46138cfe184a56dc4730cd52b6603d863b0d0a174a29bc4830b2614dc222433d867a166256bc38507252b56342863a95a710dc22183ee95a3065c0d445998b0e1662567c1730e452b3613585128b2f161c2cb4acb839e144a30ec38509160e4a018c2ad091a00c40d545a3860617dc342861c8183048409a40bd817a0034060438388b2168a09ec58f0b42168c29a849d090504de09b800f02790e061c1831b0701171e00485c70b892b260378ac895370a0454d4ac98716132c1d04ac7833e0b9c0f981de958b12340d44ac3833e130c0f781dc8583128c024823505820702560c01d02a52afe342866a8b6b16442da4abd8cea187a55cc389033a0124010467d957213522f2c6870bc9172e2e5867c9577230c46084449573173433645f58cbe18da2e6c6870bdd097e2e685f484bb097c12e83368d3b00740ad46498d3a1922002c4ad00092ade0cf81e0956b04840a84ab387160e82558c38b155f133c1d04aad8c6a178633f85e09557163c2d14aa98d0e18ca553c4cf03bd173e2e786488c0b1a343024aa58c6e197c2f94a9986962a62002c0050002122c1c98aa389aa2a8631986870cd919de0b880ce8a5f19dc2974a9f898a143a34ac46b08da143a33bc6950d2e19da308c3430c212a76547868895370d2c1bd4a998436092254bc5f70d0a18c2333c1ad069e0912308c45709de166a28bca930c5914562f684738d0a17da06ac51508e6145a069c0d3002a03522e8c5d10c2116ae2c485aa8b87170c3338468952b2a542d5469d8cf21a7254ac69d0c1b19e430646098d2e1822549c68d0d1517a634b85e895231a7c2f5c6650bd52a3e34b8694951b0c44545c34906f5) (ReplayFast.packedGroup 6 0xc621cec6230631047e2f1811e8013170400443998b9200221cac05d16510e4e0ce8b04835312440d443838b1e0e0a175c36915350b060ce82c0843b164c29c41a183420872171c5910b6507760cf81dc83b7067c0ed41c1833a07020dfc19d037d06ee0ce81ba837b06740de42d587120e62167c58f0b410b2e2c7859e837306740dc423b8b1e169210cc06d158d07660348ac2829f0864531814f0176076402e8a5b04760184165815505ce297c0b48afd14a10b2e1ce876483b302ec047821914c6053c02e8a5b017607b452e823b00ae2934532806105960764584866f0cea187c1678157003a2d8c06842cf8432298c0a7805d14b602ec0f68a5d03e2297c1ba823b00ae293403082d1039a0c0418280d1054205a400e813914a10b2e006800f01a207340ab4219876602ea0e5c4b1033208640e5423b8176295411d805b0766298a0efc4330632077c32d423b81760ecc0a74163895e0b2c55f8b08829f08ec0b18a5f029e298c1678b4c83bf1994313416394b60b5411d8a5f0176294401c806314c6058c0ef42d7843e02a20b1ca510176018c0a782d702c629b216bca6514c60e1c0ec8b090cd61a1431d866f0cea187c58a8a550176018c090815705a200e41ba8301054204e20d1c4c90a1d058e0d1816314a9068e09081a285ab08ec0a7816914bd0b2e0cc85f71692072a0d1c2ed02ad053e0a78a630596296c0d182cf83b202ec53284af09aa19ac34285f703c22954030812116950b2e05d806300720b2c0efca5d03da024408181de85970b2c52a81d914ca12bc1c384d50cd61a1431d8b1516310b2e05d806315f9076605d8a6509162d520cdc103019d053e11d8a5f14a2299453184af1272053c0ec8a610916066c52d8265161200cc1c3866d0cd61a1c34286330c760e4c1ca839f084210741e582ab8866194421842658102086656d84d48337294405d814f14aa0764530806114be298c0cd821904ca077e0ef8a4c84cb02ec030810304c2024400680d0843307645308a5f14ba0dd43af83810ae60b2a0efc19f127610040ee84c914d1066e0198a65091602ec2578387127207b452e826514da1354336866b0cde1a1c34286750cd218cc2e2863b0c3e0e4c1ca839f089e0f2c20e84330cb619943138375060a0c1c16a82d70aa20aac09383190336002410c846883b30efc05d414f94be294453180bb0236053c53682cf14b6018c0ec81df14c61334171414f870e053a171c19f16f9077e528811b14be02ec52e82cf14b60efc53081df16310b762b3838083b3298c58f80bb14a2297c1678a5b03da29740cf811b14ca0efc0ec42cf94ca08f457b8b7514d909960198a65091612bc1c3826509a9076653081d903be29b45b18af284cb19b43438633072a10945ba41df85ba0b3a0ecc2d103a60b3c5b941a38476297a0acc19f03be0774171825c818f067c59940c580de2ac205dc0bb084e297452180c7018a01445b481eb14b5031606380bb148629941328a5502b2031453684ad16da01bc5328ab505a20b9c52d81990346072a062c1590176099452a806f018e290c17580c503b1056605d8a650bba05643158a5b0ce612c4524445f884a0ba61c2839483471804315867309aa12240d14265948609940b081d884cb031c53285db0cbe17fc0ac8a5b162e15bc53641598bba18ac33980c70176109c52e8a65033e07ac0ac82e908bd031e05d838b14862abc52f80c7148605b40ecc0bb148601f401583a514c1031e05d842714ba290c53285dd018e18ac028804f009a19cc52d8a55149a0984132845e818f02ec2138a5d14ca1774315867303b2117c5328a49095612c453480c714b514d60cc81ca83b3176c32f85ff0bba18ac33980bb14ca29540f08a5b03b2117e5b08a6c83c306642588b4483b32dc405dca63047602ea0d1c57b14d5031e1318264818b2ad459b40bb83b2296c52f8a4300a602ec2ed81e10cbe29b42ff80808177297c521816d14be076452d80c514aa290c0298a65095e068c00080bb00ce18c45268685018d02ee5218053070e068c000807d001602ec31f41e18332299425785dd0bb618ac32f86730bfe0724126893714ce142453484c5165d0316521805314ca12bc1c38b5115c22d3c011863f01b217e434386330176031429a41d983c2297c521842714ba198452a806d165629b45bd819f14ca12bc339868112762c240ee81d908be13241688b1d0aa919860f08a5f148605943308a6d085a1d92330c19f03c2290c0298387084e297426686610c561774000807d004600ac31f8a61168619b4343863301762df649d81dc8cc313340cf8a65095e19cc49d81dd00d229342008a69126e2cbc53341e194ca134c1068a5f14860784036866116f718ac2ee816d03452de606d807a8347014c0d14b2b92760992330ca650ce62ddc3304b1d8a0a29a2132c06d033e0bb457941e194ca134c1068a5f1486014c1c38a5502ca2de4000807d004600ac31f8a6103c229b458a8265168507860cf8387084e29742668b7b168619b434386330176078449dc26104c62caa05dc0d9084e29745218a65002a24ec05d8b1c96f703640e680c501a629325a1c38914ca12bc5848937090a2d0c5334b79948629545328053070e177431586430ce62c545368b0909122dd62b08a6a96e72dcc53641a38002068c03e4b718996)) (q (ReplayFast.packedGroup 6 0xa7e257801d148e056453c8a4f01ca0134514802b091601ec2ea85d307f20ffc5548ad515022b5c1cf83cf032a0274148c10f0829092e244802702d62c4a11ac48d127507b6253804905a9056625582630992293c11a8a83164207bc005807100da076c53f81590bb22af4321851301aa13841b78a4d05a2296400e8a4705f605941798305063a0a7c1b881bf05220a5c125810b03d9190e5a384aa846b293c11a8159803a291c02686811496056453980290c8505662558263099200745238a2b144e078c11b804103ba06f40ac806d094e29ec52c8a7d157f0594236c02b00f908d62558263099228ac5138abf14e6078c0ee81db00160354289836f08da13840de81bf046a2b9a55fc4ab0992123455783a114fd2abe17b867116112a1638a8681804a01345bc44ab950a080c54184ab0d020bdc3388aaf0ca629f255bc12115630af409c4aaf950a080c541852115470edc5404681950a080c541801d148e2a8c0298a7f07561a02551c01d148e064c525802514ab03b403d437983ee0afc0df41a1879e2b5a0c9c20315060de4539848d150a12ac0c981a10e2b0bdc5814193832629fc00e8a47009e014452c80c514ed06860d0801d148e1c5403d475f81ee29e238ac01d148e1c5407cc0f915011c560c983ab14fd1c4e00e8167148d0de6542820315060de4527871302021a02389c19314fe0de45ae8a4e86f31c4c1bc8a788e272a14101875e86f30074523804d03420de4321c0e300f50de600e8a47009a01041018a83150a174c17b84730ce2190c53b82590c49068654282031506064c53f801d148e00ac53e83a30d01064e542819308020fdc52781011501064e0c980230086010401f8a7d14e60684529429982be01f20d0c01d148e014c0d082f716d506861018a83150a2a242918a79091617fc2f989350b8229ec10f837905320a540f5824d0c4a29da0c9ca8503260682321ca8504062a0c255823703c606f424284d4832700745238a5515022ab45428203150612ac00e8a4700a6064c1cf83fd14aa2a0404e8a29076e29f42458aa3032b122c54d419394aa2a0404c801d148e014c32185a1155e01ec03e80f702da05840b38193032a29e453d8a5914a6019c0908a8906f21c4c38a8020955f00745238aad80560edc53e4aa783ee298453d4a9b85d22b5c227841707c615542134a718c5629f2537c4b514dd29b60ff849b14d70af40df4a69896a176a531c2af14c5299e00e807b148d299624b8ad694bf12d401280db14bd298e24a81aa8c57125c3154a61803a05b45234a5f84b2297603d8a5b95be072252ac3f71509117e22f8a8694a30074523816502be29ec15e8a52949b29ec172c57f1511097626781dc837300740b08a46834310045274159837208dc0de850108d611b415b815904ba00540ed81a105ca0cda0dcc2bb037129262c18a82948705cc054493b805a088c56849398aee2a1a49ac033055a06aa3b2c05905b214d200ec20315060f0c540801d0a5a29e23b1c49b037908fe31c825f035506e611f81b88cf319e452c475f8a462a0a350c52d15011a5e25381be8d1b0d2c1bd8687864a0922342c6a10b591a0e25381bc8d031484540467b846e06f233cc177149d19ce5258a5301ba2b3a332c1ed14fd081654182038afa2a2200ec01d076629fa00ec3c3150200741fc8a4e83db0fe4540410d87f229fa00ec01d077e29f200ec01d078e0f0c541820315010076081805f012208140f68a8314ee043433284b11496007433c866d0cd62aa4331861f14fe0ebc5404665821a292c0f68a7709621994540861f155219b433c46658206043452581ed03f229cc016848d14ee017c1d78a7f00ba1914332816314b118fe16c863e821b04343398a808c8b122c322410d821a017c577467983f229cc24684d48ce7017c33946758cae29e2339c52d14f21484542865784ce2cd2101c03b007200dc5398a531496187c31c85210a5a097c5428a8914f200c4133810314f6080c32b466988e6198c1ca801d1691199625d805d03320e1c2398ad50cc60e541cf809302960022331c4bb00ba11cc59f81c88cb3122c32c466184d2132455b461784d2185a32fc52d029d026e270809b0341197625e8b2e8cb7123c04a802f044e02b45568ad68cb32d9430f465786f20a5a0f0c05903c119560a485c68ca7122c26a465185a2072a322c66b1611190626f84a28c7f122c0e5463b8912135230fc02f0c3d18ce24982e88c5f117456b4445926624d4222462b87b22b5a313c0550ec5189625881c88c4714b42928a708c3f0f6430e461984c6185e26481dc8c23122c58446018efa06043ab415983d605622fbc051154d099625882648bc701445ac45df809a1d8a2eec05116b5176e0288b2489470e24251423d80ba08f22e4c3871629171602e8b4e8b83065c56241a7832e069a0d5c19703550e461c28390838b06640e2439f870e0e7a0e4c1990391071e0cc81c68b5b16242d645a98b1216a22d3c5890b4d16ce2c386108b37161c2cd411f8c5e047a2d2c6650cc5168631585dc8733197c1cc459f8cbe19022aac6790c8911a634184688aa31a0c30b441d8d1a10721cec68d0739108634b84208a731a5c30c45338d0e177a004c685001111a633d85328867197421944318cae10ca213c659086510863298432883b195421943198c4a) (q (ReplayFast.packedGroup 6 0x12ec0338a5900a205d42ff839503be00042e98ad5046305341cf422d955201440cc802b0916171c1748ad7079a083622784030b9e109a0efc4ab0136047453b806b14fe12ec00e8a4700a205d42ff81c9049a03640694175803a291c17b8aad00f90566255809b023a29dc52c801d148e29ec17a816505b21d72099c4ab0136047453b806b14fe019c52c800b093606fc1508a510b0629ec2e282d90b4504760348616813700745238a4f009a026c53e802b159e01ec2e9847302b229dc08e82d10a6a0e542eb411d82aa19e2088cb0f039102ae0a385c68137056453b801d148e293c0268a2901360ef454180ab14e600a4533810d891a00a4258804d0baa174c2e684730b8206ac2ef86250a6a0a7419f825504ae042e3108603046102ae04d8a4b149e07b41d283e70cc9026e0ac8a77003a291c1de8a830962293c34085d308e6013429a82f70ce2026c0558a7a8137056453b84b10136011c16c8a5909aa0484246848914e62a1c161813a8157056453b801d148e293c1de8a8309621a042e984730bb629e417b867106f1026e0ac8a770ce6293c00e8a47009a056453b8a53004e0b9453d816b02ea036403b85d308e617542f28b2514f2026c54180ab14fa042c57b8a8082170074523816b004e042c52581731272109415881328157056453b801d148e0b9453d8a53004e293c026816b02ea036403b85d308e62c9453c809b150617542e680ab0c8629ca055c0ab021a2a0204dc15914ee0b9453d801d148e293c0268a53004e05ac0ba80d900ee174c239853505a6072412b8255164a29e417b86710bb22af42ea85cd006229cc0ef8a7d0092129c0558a8101360c1c26a82a108c204740e0409b803a291c5278a5305ca29ec0ac8a7702ea0134013816b01b201dc2e984730a6a2c9453c85d50b9a00c453981df14fa02ac54084a700920b4c0e4825704aa093417b86710956140c5158a271452135423084891512047454381c105820ae4088809d01360cdc1b985b1063218841ce86070d121a6411685990b5a151c3fa4111949e294c1728a7b02b229dc00e8a4702ea0134013816b01b201dc2e98473164a29e42ea85cd006229cc0ef8a7d022202ae2538049003a291c013804d02d6036403b85d50a66042c5258173012a02ac1e782d483bf007452382e514f6294c0138a4f009a05ac0ba80d900ee0bdc338865282eb294c00e8a4705ca29ec0b5815914ee009c527804d02ea0dc40ef83db1502039c03b85d50ba62aa42398a43164a072453c824d05260f44541820d052a29f430f829714950f4600e8a47004e01340b580e700ee176455e81fb07a229ca521c15914ee19ce25d85d7896229fc22fc3b115050a5600e8a4714a6009c1728a7b149e01340b583db1502039c03b85d9157a17542e681df02ea0dc4018829514e50f6e00e8a47149e038c5638a7914a6077c0ba8371003a291c1728a7b02d6056453b8027149e013403b85d905ee2af433883db14e60a5453e830705420ac454384a5037607ec54184b10ca50a56024829507250f6e2ec8abd003a291c0b583d1855a0c1a14bc5d50b9a2aa400e8a47004e0a5c242845e852f01042ec8abd06e20074523816b03820a56150830683bf05d4529801d148e0b9453d816b004e293c026821f052a2a045638a7905122a8c03b85d50b9a2b9c0ef8a72852b087c0ba837114a6007452382e514f605ac0ac8a77004e293c02680e700ee175c309829514f2093c13e429594a60074523802705ca29ec10f8a4f009a05ac07380770baa17345738a7302ea0a240efc2370ce505d6529801d148e0b9453d816b02b229dc0138a4f009a0a5c22e846114862a0407380770baa174c2e68473164a072429a8a79049a095412b82d3052a087c08e8ae714e5047600e8a4714a6009c0ac8a7705ca29ec527804d02d6039c03b85d50a660664514821f046e292c04a80ad0152171c1e883db02ea04740ef4a43852e1174529801d148e0b9453d816b02b229dc0138a4f009a2b1c53c807d0bee175412685330b9a0a5410f8ae714e608dc525809501b6290a573c2ad034d0a5e529801d148e0b9453d816b004e293c026829701c601da14bc15914ee0a5c5738a82852f2bcc5408ac714f2294c00e8a47004e293c58285d50ba617342398297049a2c0a582c01d148e0134533c0e314cd2c0e0ac8a77003a291c527804d16060722563ca53003a291c1728a7b02d6056453b8027149e01340728ac700ee2a0c2e98473164a2c0e25d83ad14fd2bce5278af315062bde1fc83b114fd0a5e14b829503f6087c5688a7295e700745238a53004e056453b82e514f6293c026816b01ce01dc573c2f70ce22b6e25884d485cb0b945294acf9546293a172c01d148e293c07182e515062b1c53c815914ee12c400e8a47004e293c026807b05ee19c43298a7d06f31354242848d091229cc543804906f12b1e0ac8a77003a291c0138a4f009a2b160728627158717fc17b807a954700740718a46840b0114536415982b20812526c1e9037d1b9e08b80bc8c87298c49c410d874e0432270cb2d14f5117e179893514e50dbe554801d148e00941798533037606fc10f8049015229f41c2848b05d204bc09286e70b8d0bce24284a7094a117c53e429f808a129416181be82b30a7c53f83ab02b21a8453c429f853e29f452783f91545) (ReplayFast.packedGroup 6 0x14bc2d543d186ce0c3c1bd43cd8b12154c14e868486f30d9c187837c86e70d34184436f8b56192420143198a8e0b3a184c287060f0da41bf42ff8aa616a2179c28f07010b962e8864a85af0d9c1848a8a8573126c0dd422984520ae402e805b147d0ae61148a4500b22902114c04f00a2014c52b4203892e24ea0dcc03b037905d602680e500ed05660b589350bde0002099c03f0275026e25d81c8800f080c003401d927603bc56e4007803a291c00380530135001e003809b82b229fa003ca83003a291c2578007004e294c0ba8a83095e00745238007004e294c0dc839f0cd619c423982f70266026a0dcca83095e167c3388174826f0af409b4175837229cc541863b150e0b0c09b40f985ee19c431d409b82ea03e4000400d80d21982003c1b914e62a0c11485d315aa12bc239839f0266176455e8007013612ac0068a7700d219840f181e505a2138453c400d950612bc0dc8a730452174c56a839f001a11cc14ac14d0729003604d8a83037229cc11485d314b211cc0068a77072a0b44312824d03bf019c5ab815a801b026c03381b914e62a0c11485d308e612bc56a839f02660bdc33885d9157a175429980070956198413481e303ca29e453d81df14a606e4539801d148e2a0c257863b150e1294168809b00ce0dd417f82a101ee0034525809901ad00360b980d7001a024c16b81c083bf06e45398a83095e0bdc338863b150e01141618af8826706e45398007003a291c14a82b914b204cc0f281de826729dc1ca82d1156a04ca15cc007003a291c0b2814514f60e540f28a76852b026c034806714ee29640a2839484530074523807b00fa1d7c553800683732a0c003809b018612ac281801d148e28a40d2802902b229fc029822900d229dc1058271023606e403e411b891a00a42ea85d30b9a11cc2e081ab0c4a0cfc10a811a8373026c03381b914b108a600e8a471506056453f84af00a600a404d829514960a5c15c8a77045217b42f9847315aa0bdc1ca839f04f601ec0a280d90cd2296215cc01d148e014c14b8a79000e07ac53d82b9058305b413d42b9891a2aba14bc02901de2b7411a4295803a06945418007013612ac04c865714f2082c13480d102021a82149c26901ad09ee076800082b3026c255806b02b108a6541801d148e00a42e08221045212340d584ab0136030c2818a2900a2046c2ff82f714a9046e25880510c4a0ae429a40078136030c2558503003a291c514811d14ee01440038a730052046c035827b00f617542e985cd08e60a4c14a8a79166a292c14b8a83096212342e086250a6a06ac114822105730a741ad825b0c1a0c6214bc4ab0136046c149806b052a29e459a8a4b003a291c08e8a7700a2001c539802904f601ec2ea8aa9075a0e9c5388a80852b007452384ab0136047453b8051000e29cc014827b00f617542e6811b052a292c49d8235092e2a0c1d38a7c852b0a4c04d811b00d602640688101150214b422f4293803a291c255809b023a29dc028800714e600a413d807b0ba611cc08d824d0c4a117a13dc11b04f60eac540427b813601ac255801d148e03c407d86751495046e13d801d148e001c5398029052617b4568821f052a0364255811b01350a4e14a80d914fe12ac04d811d14ee12ec00e8a4700a20a4a14aca7f04f612ac04d811d14ee12ec00e8a47000e29cc01480510186140c514807b0baa174c2e6847315a206ac1ca81c9067e0a741ad8215073a182c139825a852711cc0e4824d01a509ee0038a73091a2a0c24a8938823709ec53c82670525001e08d84ab000e29fc0acc4c7156504c608c8738800f04c40038a4882630074523813114a6009c255809b023a29dc25d811b14f605ac2fb824d16ae12ac04d811d14ee007452380510262294c0138a7b02d601f42e98473072a0b440ac811b02ad085e21286328263001c54184ab02360074523809b023a29dc028804514da29ec0ac81210262174c530821700f904c609084ab0136047453b84731695001e00e8a4702620a5c0038a53008a0a7c15e8a87037e122414a4007852e04c4255809b023a29dc25d8387003a291c028802700fa17542e9847315aa07241cf824d000e0afc54384891625001e00e8a47004e2aa4179811b0956026c08e8a7700a2030c2818a29037e0034024804101a229f452580d909160ba430f836f082e001c1164297826212ac04d811d14ee12ec08d801d148e01440ac829714a6009c03e85f70ba60934239839505a21a7406b809a852f046c04d801d148e0a7c0908a8709122c4c10bc02b004a29f45258099157104c600e8a470262077e0b68a7a826300745238131057a059c52941318372296409881338e26294a098c11b003a291c255809b023a29dc0288045024206fc242816282370074523809b00ce29640b0809b00ce01ac53f801d148e04cc54181590956047453b84bb14b201440ef8a81052e0af4529802700fa174c23981c902360e541ad801d148e014415e8a53004e01f42ea85e5057e2a1c1508131083e085a14bc01d148e026c0358a7f02662a0c00581bf090a0a562538a7d04af00ac5894217803a291c25d838700a2066404d80c30956140c51482a1057a0afc5298a87004e01f42ea85d30bca171c2398131039214b4211821707ea096c2e8843283bf0074523809b00d629fc255811d14ee)))) (q (q (ReplayFast.packedGroup 6 0xac44a28571128519e633c81e903e624ba33cc60d097a03bc18f8331049205bc0b8811d0c6e19e455c82b9061622a44cc865b87c2196a33cc583125d192e18f83310492110c21b83f10226053c1ee87428c67109415987e08c1b14a428f8a0f0afa28da303c2e7161905460b7816b02be24bc47c82e702a1100e0778023088610ec21b843f00f6014c1d8844487770f843db422581ae2aea0c8c12b0ed5029618f8331049205bc0b88403014a067455c841d0c1a00840c88225044e192a112c43708860fcc1988327110a287c112826d12ba094438680a70da908960f485231415064618f8331049202940b8816f033a008423781c1083a0c9c0c886d0814b100c18f8331049205bc1938171077608942f286730c0e09b40cf8021014a18cc325c51f111118ce1f086a0814b17943688885127e028c05286328c0f17940b781710c0e19e43258a1f127e0944129802d12ba22f40cf80cd00420364319464b8c0e05c406b816f02e2191c0cf80210712192a350c3890a3e271a33cc60702e2222412980d710b9179633c85e5110908961dd8403063e0cc4124844302de0c9c21b817107e60e24010819f04da190c32386070cf2089444246798446089c49f46478c8e094c12789608c8f110c21d8437087e22841288aba8c8705c406b43bb88060c7c1988249088605bc193843702e226144368989125a0eec11583f3071200840cf826d128e181c12c80d71149100e18f83310492110c0b7843702e2100c4c2886d0c1a24b411583bb07e60e24010819f128e1b7c32181a912f217b425d805d08e6072412680d7019222921ddc92d045605bc0b8867307ba0f844be8975071200840cf83ba8c1b21b44c2831f06620924221816f086e05c40ce8ab9083a00841f9897507160f84247802f12f21c0436c80a10d6a2b5c0478639106216843074477929a093c456422590d22174433824f044a181a20ec16f02e211da201c403063e0cc4124860d02de05c420e8225044e219c0ce80210c8e14ac43e4647844e0e2c43c817102de08944338ab910ea21a433c805d0976191c40e8685805613aa33cc47b08ea19d61988327159913ae0b880d70cee093406c8a5c88ef06f40ce846f0041107618f83310492100c275843708860fcc20e867283232a340c8441d82de0c7c21b8171083a008423a847b0da2143c2768709155616e40c8c6fd03221c1220ec31f086e11dc23e86cf0a1e13b43838aab0b72107437d467382de05c437f87010041199633283dd07ae21d2332c87d07c226ea32bc64d00421b440be86c28c9b1b3c0be86c08c971c0406488ad07c22172275c403063e0cc4124860d088605bc21b817107122ae401086cf07760fc437f86df0c8613ac04786a90812028c43e44eb8d9e13ac203887d1082053c4eb80a50c410eee1dc83bb04161b7a323c1050ced10760c8870288070c7c19882490c1a05bc0b88885080600840ce893f04461b7c20e89c3033a221418f83310492110c21b86470dfe0fc41dc83bb0415191e367819d01461aa4047820b0772101c4fb464387520e9c105441d863e0cc4124895d033a24fc44282230dbe1b3c2218437071e080c1f985ed0dfe11cc1ec80a313ee1aa420e89df075a023c105441d82e212ec02e841c88070c7c19882490c1a2574442850302e20e241c589c313be00bc25d805d080624fc111849715a2190c2f6440392ba0e2c4ef805d09760e244e1802f08de05c40de81c10806282c100884901de01ec2e9864388e6107659281c9164622f2201c95d0716277c02e84bb0712270c017881706620c9c24586430c9617d42cf82e915ae187c1cf844f07aa105c20e86470806030c127826b0daa029c37c464b80ba12ec0b885ff0c4e072429688bd049a27dc08280cc8c870e244e1838b13be134c4ae805d005e212410780ef057a0afc03d88e71446175455482168c1b110c0b7843702e2067c0108389071611bc1f9860d110a270c4ef802f0c8624fc0de81e703d2212450580ef0c93014c257848b0e2a01ea321c389138600bc11187010da2028c319c63314160e244e18497044600bc1c589df0dc207d431088488c671aac1c589df0b821b842f9808f05ee2124307c05300f5183621b844307120fcc30782250e02190c306843708860e241f982250e02190c18f84ed0c662252321c22507120c7c21b83e10a5226fc27689d30c671c242b8823a8c43014c00e460f88de0e2430782270e020f8449881bd03d2185e29489be8c1f219c0de81e90c1b14a4440460782de05c437c86f700411796112886683770afc0dd45498586175a1c6c389071a0fb22a2c5450a92120a2d4c3650b51175e25281c085eb073417a437d8b7a0df22e8c3651529096e10a80c904b5173e28385ab86ca16aa2d8c369050e0dea1fac4f107e9103e25081bc87eb103c1fa42e586c2085428483cb0192096c172840288a7114c2cd45ad842a042a1fac27307e916a6548817a8b4b1884301822e8b4713bc213c365084d1566189837c85e70c54179452f8ab20b8a270c5eb0c1d12ae2d98689151e11861af842286130d342de830888b71694205845a87c70f2c1f144278b36109c3444421882e1082214c689151e117a210c4290c9a0f2c210445f86ca108a213ca8f084714142d5441f835a0b1a183c34b05020c1a1fac50707b50f9e064817a87b7) (q (ReplayFast.packedGroup 6 0x2d7a360c4c515d91ae640e800502de05c435c46bb872e008235ccab9105608d42e6866d02e205bc55c882b091a2c24296883d0746210235ac3e500fd1a9635284c9098a25a2352ca33099a2582351c053073d19960b780450269192e26f8ae2825327ac4f7855d13cd028635d81810d8900b636086bd0d720284105808f0d4500162018981005a19e4011886d088610dc002803d007600e41e18975125a23444be83ef0c3e0f6431c825f0356192c094808d0f21192e0468760800b100c4c0802d0cf2008c4368831000a2954325866512e119e6245848d12ea012449646658cca15bc4c8466585ee19c432dc4ad09a9192e17b86710baa1734554865b12ea122c30f897d09aa12bc325465b8092011c496803111a100160b7805300a2013c4bc894711fe0e941d5815b05da25d44be899107b20012325c3ab12f100b6016840313020edc4ba817102de196c010886d0c9626341c58979078620c402984af005e03b407cc0f900f5196e016840310da0cc418f819d048a06740cf83c304161b7c36580a1014e1a9420986ee8c9726041db8975091621b4017816f071625e42bd8971078620c4589816b026a2342319c16f02e211fc57f402d8006100c0b8816f0c660084238847d063e0cc40ce82450c9625f44c08521033a24b40cf894710da00b440883bf1062082c07880510d4a01ec08980c30235192e22184370c4118ce4be8403130221b40018443086e0e241c5846f08f625d41f789790c3e12bc554866d09ee26542ce863b131902962bb80a48c430fbc27d45f182de05c45a045e5914a10044c440a9815225e21eec04f00f50e3e4bc83f712f902a64be83f9114902962be82ce80070294054898510da0e3c4ba8049125a08ac01e8831004606a42f885f30bc20bdc1db897d07ba03c4056800300f5100e2be8994871f02a44368985014a123c1f0838f045624b40118ad70c72168402288d1007620c40b7827b02be054c47f438f886e110c1c783f3015221b44c283e1014a0c7c1988249080600ec022883111a217944b8816b0ed517962f288d1057e192c3ef45e591a21ad44c64403815221b44c280a5004624b41f0848f03520a462f985f515ad02a6052831f0662092422184370152221420183f313860a44424803b0bca022c30783c313ed183e07a83d90e8518360b8808b019d0a4605480a50806270c44280230c1a24fc022860f14160a44149c2930a46287a149c64304d20a4c4ae42918152029420189c30046221421b844307e6183449f80450c1e282c03a88bd0d021754554861f052227da307c9c311ce183c2ea8aa9042e15dc511460f81de01ec02983b113bd183607782030be60bdc3108a0b0c1a183c4ef4621840617cc17b80ef0d0201ec29188bd00a2287c321826912b9183610185f30bea18ac1d689f6880722140118049007a011c2f2893f1092239c07784030c1a245c30bc16f02a51836027815f00ed100e44285d50b9a2b4411a8ae7092a282c4d48579144506463f481910f3508ee04a80df015902a618f8331049202940548403044e110c21b860d0c2e0fc442083dd01ea08ea30bc0a9063e0cc412480a50806089c22184370c2e0e3c1f083f30c41185e18f833104920294054860d076e20e2306c403044e00f401c860d11ae03cc0b9872501121e2a306c437088600f41f98039044e0f8424883c30a56237a248c1730f35100e40e803d007600e42f285291102100c2b88894880721844338875063e0cb444682cd0c6502a60548529110215f444a41bb80a605c406b8269024621a2054c60d014a008c18f8331049206ec201849100a602a429488b90c8609a44ac8123897613aa054c053070e03bc1138023012a14a430b89bf0092011c49e88e3032e06a42f685f10be600242f082f70152048c03b461781de196a248c023092214a44ed457f87c22b5a248c227088610dc0b883a307e612442bf80d704d2185c1f086218f36060c3f54617937e0a4c4a6461585ee18522bfc52911711246077865b0c2d100e0dd840307ba14a44f94403888610dc1f880ef044e01d418f8331049208ea149c051096213aa11dc1190e8506ee05280230376124411d86210046124449d85f10bc203bc113801d000602b41ee8665074e275a11dc1bb092224ec2f982f70c1a02940118171075a0074340805300a222c414989508377089c052831f066209240b78171080606ec2bf8ab9008a06cc0ff85770475192e3cd812f0fd108ee21b844307e60c7c11d864b0fbe1e6c3f687e90a7a04bc477464b87c226644e588d7056213b43f1457f80ea081c2bf894487772b5c15cc67f00f506ee0778227063e0cc412481bb0e660ae42b8894485730c7c21b823b0f7a14ac276814f08261eda0ddc227014a0c7c1988249088605bc21b81711572011424d82b907e6192c1dd81bb047619e235ac4250fd119e63db84ed0f790eee11383bb1331192e113831f065a0bec35a4403844e1834052831f06620924221816f086e0cb40b8867905f6192c2018ab9008a0ae41f986b585921edc2b883e113a5100e25e8637023a227c04a84028c9718340f4864b0d5705c4149464b81de089c03a80a50046227c32580950d56175429980ad07c20ee449846ab809a1a86011807a880703bc113802305a2100c2ea85d90a662af405683e11262011c46581510606) (ReplayFast.packedGroup 6 0x8340d78391093204c409283f7013e250426f87c509f22b4c231856592560fe425d84eb113d118e1c4831f086e0cb421f856515c5027e1fb83871552087c012844302de10ec21b843f02e22ae41f787c5138e2b5c22e8463092628bc1fc8549157623ac275896103d2027a092caa90446087c221816f086e05c44998ab907de26dc3e2838515ae278c231849314de279c4a8854903d2236c04fc791013e0492098c005019e1b5410681af0722110c0b7843702e2014c028895112662ae40f483ef02611bfe0028223043e033c36a820d035e0e4437f805300a2013c4a88933121607a420e8219008a267446d816b00011bfe0028025019e1b5403d439182de05c444086ff04461daa092caa90b8e04941c846ff910221144f989db0daa05bc0b886ff0ed724f455c83c88dff101c029802502e20fdc03d801d141e175422e8533047622e427580d704d225620d7c0cf041a00141d889f3035e149450741af800a033c10683b1108a1b544f9888102e205bc1c586ff033e00840118003088610dc3b583ef137e0f64383893d008a238c0d7811d022605cc39541af89be12840d784fa8ed7000c26f817102de0e2c37f819f00420cc418f849f157209141cb84fa8ebf067c2bcc499065a10fc26f84830af215b410e475d808e237a389c52513751c2646f816b13411bfe1d886fe8acb150410e8565059d1c16012870512aa2534495870784062a943154705804a014403d85d50ba617342398a6f1282080c4e346ff819e0834002833102de0c7c0b88881108a27cc4ac802501de014437f89bf1572091449e820b04461ccc089801d08ba13aa37fc05101de00941ec807b0baa174c554847315ae11742ed81c90dfe22e230acac314dd033e1d580ce8b6b043c39a40cf841a0f040028881019e000c198832713b61c14126826d04de0edc0cf8a0f13b6211402980ef004a05bc0b889bf0a2a01ec2ea8aa90b9a080c49e85050942286c2da89a502da0dd430a821f09fa13ec2ce847b1426008410b804511c516d621d832703ca031c38385b511c605cc3ca470782de01145584705841a0f040678a0f02e2100406b88b88e0725844a8870188022282321c26d0c851bf6012802b10e91856077827b0c2a09f2361c7e703061e62324c0a509f9157e24b801c8a2b104c33b41538a2a0722067c00309be054c2af80ce814b0c7c21b80a48b6f00a401288668a5f143c2db852e8abf126427c84bd063e10ec19384370a1e16dc167855f05c5033e00181530d6a08340028881108a26fc01280ef019e24f410184970be60bdc00e868100a222e43558958819f211406784a9098e132453a895900f6174c27583d4819f137c250807f019e192402686ab11711926250807f079e137c27c86b5137e10ec193807b0baa2aa456b84931426167428786c305c51526022854887ab11cc2ed88b882a7000c106800506620c7c12283d50c9222040b8816f157226fc25083ab13b603bc01286fd142e014c0b7807b0ba62b542e4815312251bf61d589db00a603bc01284df0d870c7c21b85670ac2284c167849309ee0f3c1dd46498ad6000c26f843b064e167c2be82e28b3f12f428740cf86620c9c0b884130a26033c13543d5841a0f0442242e78aca2162108c523138d0836002816f02e2167c173821115721b0c01280ef0c921bf437784af00a601ec2ea85d315522b54351820d0a46043c1ea4415880222b21eac9c709162b5c1e78414841b101406185231032271c24582e915ae105c1ea820c8dfb0eac17346ef8a46278a324c2e702e205bc1088ab90c921b442cf80050d8603bc01280030dde0eac37e84a90992254402884eb00f622c42e984730bbd1bf624584df0a262bb44f584ad0e2a0094340807b1162014413489508ddf0eac4f746d1875626da324c59f000a0b9c10886c301de00940b8816f1572014c03d82f70ce219245848489139615cc4e946498b3e001417382110d8603bc01286488d8705c40b78ab9000a000c271887500561b0c44483ab0da21bbc43c84af00a62b6435146ef805610141d586d10dde21e2108c2e7080a00142cf800309c60cc418f82450a460844433888900520eac43c84af00a61b4403d85d315aa1a8c37786f990ea1ad624f86b48ddf014c406807b0baa06ec554885d07fe0652108c00505ce167c01280ef075608442578053052e01ec17b8671076e194c49846d181b219dc36842e7800a0b9c296887c85cf134c0b7817105ce2ae41e48443086e05c40b782e715720fbc00184a10b3e009400286d507161bf426f84f70dde175455486f90a5a26ec50382170b3a27fa37fc24d0c851bf600286fb8a5a148c4fd42e7800a167c36a82e7046a148c2f982f70a5a1bbc4fd42e78cbe0012108c4d3088610ec21b843f088a0a5c2918051009a013c4f189511162242c08e866105ce084237cc16f02e2067455c8021008a237c30f88d68ddf0094340807b00a2013c30b88fb0d56227236ac0fb01de21f2368c0e501de2172367c1190ced1b0e29180048b3f00142cf852310991ae641e884d07ee21022cfc00310b21ae441c881d000a167c360c52d1081167e26f8171075620f436088550b3e1b3c06b882100ae1b0a367c6c300ba015c416826910411b0e0b785c902a6209a2cfc02f091618f42cf8aa90b9a19c456b823516ee0f3c41588510942))) (q (ReplayFast.packedGroup 6 0xe4122893d11c6088c248413191720fe44ed41238992137c21d832702610236016803d0992000c26f8443086e027c0cf812507de10ec193808d0c6e048c4408131893214bc27b41238a5a0012046c09f005a00140fa855e807b001401e808d1102033e2918888811b001404f802d007a048c0f38131011a064406780ea8323110c002809f005a10dc0cf812507de00f4091831f0662079c1228131011a000c20e820c811b067c0b78171071602340104123807a0014091813193f6148c4f94123813e00b40cf8125000605bc0b88123094200ec0df85f1004218dc1c582d708ee04c41ec819082630e2c0984477888610dc1f786d903021c42091c005013e00b401e8123088610dc0cf812507de000c198831f048a08342af860f0e26271a20ec1910c1e04c609889b6841b05bc0b8802108de11ec27d4123843e0834091808a841b00ec20e41238abe088c31140cf84460fdc4a0408b90fa088c0a7403d878e027a016c03d0cee00b418f8331041a091404f8005019e0ea4075808a819f00f404f80cf005a110c21b83ef024605bc0b8860d0042118e04780f58cae1af2075c443087610dc21f887904461112045c64d024900f618f8331041a0914067809f000a000c193826b01d6022c323865d072e088c23182350be617d401e861f08ed00f607a803d024a1aa404781ae88c722e41278958872f24ac127889e811700140758327066209ac016831f041a091404f808b0dee1b4c11180a712661c2c1d48ad28117033c00280eb01ea0c9c198826b005a027c221816f086e05c409283ef0246022c010412582de05c41c4803d004103ae193833104d600b4067809f000a21e4434885d01d6093c1c5816f02e2022c09280208117022c0468734805b033c0168397066200b42218463063e083412280cf013e001421b86ad07de102c1ec86610c42088c307c08b0c1d198633086728d5b0c9c198826b01ea05bc0b8803d0be2008423e81250a26191a330c2230c430fe444f41258d5a023c372402d88c60c7c198820d048a033c04f80050006110c21b86210c86049433083ef01ea00b4353c08d01161c8c39c80a70e6500b60b78171005919860b78171007a00b60108677011e00b432bc17d0d950496001831f0662083412281248c870cc419386428c430e6c2968881024a06422afc52d1101118e18f8331041a09140018443086e0e24237847b0c410836067809f000a000c221833102de0c9c21b8171033a2ae401d83ef0be20084091820d04d60e5c2318b2f0c8d118e38683d908170fe4456439787f22172106c17102de067404f803b0042083433b43918dae05f40504123871621e44db83d90db205f436340cf90fa001407980cf013e05bc0b88123033a00ec010820d811e06ee366817d0d7d048e43e809f000a0cc40b7831f02e209140a782230246195a0d7c16f02e21b7c3708020824700e404488df02e61e2a067c67712aa21f404f8005066205bc18f832702e209ac45a824f0d5e1ab4010803b048a053c111873c813f0cc41938171019e06bc04f89d7024627ec0dd826d01ae100445a41bb819e027c42081af13ae014c0dd80050daa21f41068391066205bc18f8171033e0e5c122814f08c607cc4d0840b00420e242af89ba8817014c2054463829e088c4eb84630432031c4878a03085a1ee2231c14f04460c7c19689a10aee27fc16382af0f69102e111807b003a175424b85cd13762b9c3ae4397800a033c10681af0722130c0918331064e07a40ee86cf04dd048e00184df000a083406781af072212f4289809f1082275c02981bb06620c9c1cb826b024625521cbc00309be001410680cf035e0e4425e8513013e210436a8331063e09a4089840b048a07a435383968817137c24c87c509f2118c5694397897a1d7c0b8816f033e008442081e9008a1c2438d409f880e027a0c8c19110f106ee0b781710b6e2ae437e409f8006001410680cf035e0e44221816f086e05c404f81bb10562ae41f7840b072d15960f4811c881712f40ce849909be13dc196843f081621642ce8aed043a1c5c24141bb813e06ea1cbc397107906ee0d7883d03760e5e1fb884c83770c7c19881a5048a0014001820d019e06bc1c887c5077a2b4a0d3c8590b3a2142092c49909be029427c409f800a033c36a820d035e0e4404f812510f106461fb8888824b05bc0b8812510ce2ae437e83f711120fe40dd885c824b014c001849906620c7c0d28029048a01ec2ea8aa914ca21d41fb888909be13e4231886907f212ec275885c813f001410680cf035e0e44001844306620c7c21b8025024a06943838245013e0fbc4db87c50261027e067809f000a049418f8331034a09142b286d5035e0e5c3cd87430ce6044c02387e90322069c46d439787120c7c19881a5048a001406786d502de05c41cb802102321aa20d3c02502e2014c1fb801d00f611742ea85cd034e035c275812f119a23ac0e686608acb05bc0b886df0f6e1b8435d8ad2824b0014067820d035e0e44001844306620c7c21d8437087e15941228445004a12641fb894109be1f1427c8ad308c604922b2c0cf02e205bc55c8005041a06bc1c884db0886033c21b83ef08161f42112c443066210ec1938437087e05c4136822482630fdc4e3412580a6159204fc6ff0ba611cc2ea80050446087c01280cf0006) (q (ReplayFast.packedGroup 6 0x2214202844302de10dc0b8819d0082011c4ae8083157200844e183ed07162bc44ef805d0976038407e868510910386001888502e201040b78083033a00841c5815e8107066c4ef80e10006221402081710106261407f8237016d020e041808d877a14b450540838336012c0238003110a01042028443086e0fb457880d903b2245c0ae8083109202340ff83c883b3066c4ef806701c1057600188850082101421b844307da2bc406c89c30336277c0258047027e0fe445e80fd109202341e4849b02ba06fa0cdc04b008e2574001888500821014221843702e20194035806f109222f448b80e7074a270c1f6802b017e08dc4c2824f0a5a01ec50585d308e607240e284b905b2289c2b689a8808f011c034807102bf08d445e415d8056081415f88e71446057c59c821682370594000404780062214020819d02de05c4010838b13be011c070c3f91179011e001888502e201042028437088605bc55c83ed033a00841c589df15e203f41e4856500630fdc50f4003813a00c445e800303362572001c11b033a038442480f1006222f42028443086e02741f8816f02e2057450581d900062ae40fd89c307b21bc43c88021008a011a0ecc02500a201ec2e98ad508e601ac03389df122e12ec118839482bb038442480f1004a014403d85d51552046c2028443086e02741f8861f03da270a08dc0e1109200940788031102e24fc0ae8a0b03b22574028852100f60a5c08d41d9806222f404e819b80d2000c130820682bb24fc0ae83bd138505760708849004a03c401888bd0e0e18ac4c2863903b216844ae813b80a201ea070c031117a02740b8805f0336000a018c405088610dc04e83f102de05c404a80e1006221241fc89df071601941d489c3076a00bc1ec8a0b0c3e18d42f080ad043e1a9c01084630d65011e0b988e6806302741118031000a01c411a4031844e07ac4d48223004a05bc0ae81e303de1a0449f8a0b0baa123455485cd035618ac01882a11386239c023813a83d7088c11381eb02bb098c0ae823587f2277a113c3fb143d088e3408adf012a01344ae8223122e00942028443086e02741f88327065a1a042ea85d31552051c1fc824f13be261411385350bce12e450580070ada0bbc11a893f03f60e9c3e383d9138508d631583a71385089e16c82df1352001c2b68a0b0c3e0e944e1422392ba032402683f913be2b2400384b914b61a020a3c19908e607240e28467028e0022106c24f0e89081e0b8806901ad07d63e681810f2507c60be872e835f25f44fd8a6f12a906a622b83470b3505de09280de82bb01c412e413d87f62222092c3fb01e70fe44f140df888610ec21b843f116a2aec1fb88b081bb05bc09a40cb88860cc421d8327086e10fc13787350192229445a8abb0c8e0fdc03888b0811b257448b89df135212ec570408b800a02344108069105a019c413808b01e6037c0ff883505b2207441880dd1092089c18f833104920cb419382ef01121d0406587dd04ea0dec3f240df81e60014046882100d2022c06e8849103a01ac41e882d00ce209c4158207035217b423980df072903ce002800b011a2084034808b063e0cc406e824910922074035883d105a019c4138763105606a42f684730b8a0e5441a80df85be15b442a40dd81160014046882100d601a4416806710620cc419380dd109a09b412882e701bd03760458005011a208404480dd01e5048e576813c81e7137c25e849900ce209c034882d10620c9c196883505de0b6428980cb0e6e081c074821f00ce209c035883d00d220b441a85c50bf6184c16c832d064e0bbc12680cb04fa060439440e98036006426f848300160c7c21b832d087e13e40e08545059e2bb410e40dd8032006c25e857881170014046882100d220b44188089103a022c128884d049a2114033882700d60374294884881bb20f426f823d0a26131442a408b904201a4418884500d6019c045820f01ba032c2b780df904e20b441e8327065a215417c842d05be1fe206ec82100d220b4025806b107a12ec0e48529109217e42e682351056128403388270016037410f81c1057a20940b9815d0e3103764108069105a012c035883d097607242fd861304fa06040c38718811701a4416804b00d620f425d81c90bf6184c29488490016022c13e80dd0196060439140dd83021e32051c4c7165d022e10f808a811b0014051806d0119028e061883106620c9c416826b049e0224087809f8e4e05f438e408d82ee209a045c223081e20aa044c005011221b407680dd1062017c452408981ee03cc074881d00be2172002c0050786027a01ec46f08e2008201cc9410802227a016c5bd06fd001604f802d033e02340b781710072001401d80210d9a1afc379812b0cca237a002c08d10fa0014016803d0072047445a80df013e067c0928443086e0fbc198831f048a022c35381ae8073027c016819f024a023443e8003007a137c221843707de0014198816f063e05c40f881e7048a022c01c802108de13ea01cc14f13420c7c19680390112237c1628491055a1e5c051873e811b027c016819f024a0014046812303ea079c29689bf127a0f6401782230323125c098c29115a1048e002852d000600b42218437013e067c09283ef007a132431b8123023a0014046833102de0c7c0b889bf07b204c41c580210076) (ReplayFast.packedGroup 6 0x3aa0a4c00500da000c25080190016006c044832d087e02541fc840101d6246c26f84c915c6144c28781cf037e06f410f80ad079e13dc493810b8a8a16bc10e40eb8096000c25080190b92184407581c30d4a000c4dd89fb1406137c2518b7713fd03ae0e186a50036000c1db89c7139e137c287855715c501fe257880d10ba07ac2ea85d315522b541cf83ff07f221f41db86fd032a21d2039c0730dfa009442e83f9076e21f2039c075000a01cc025808900f6174c239807f01d6228203fc0050096022403d85d305ee19c423985d515520c9c198826b00ea01cc03f894701d70e54168815480ff0fe4001843b064e189c381895509be035407082e316ee25942ce83b709ee25341e7861c803b001402580891302220445c802500f6174c239801d122601b44ac84bb0bb5007645c8881000a0224004820700ea04fc03980030016100450784c909be012c25080190036007410f8acb0379007600184df012a009418f843700f617542e9853315aa02b42e483cf142e048c27b4009840e0014025808906620c9c2db807b0baa174c2e68ad501d60e1c03f826b03ae09bc03681cf0012260449e88811172244c0cb801d012a171c22e8149073d00261c38089000a012c2db807b0ba62b5457284af073e042c44f886711f202540a4814d0dd20022085c089000a012c03d85d315aa12bc1cf83870baa065c08588a510da23fc04a8654821712342578003052e14b4406885d02161be443e40eb93b625e407585c1126501fe002807f00ea082c0ea804b040e05e41188039021e0a5c0674231965e000a0bcc00500ea082c0ea806d0112012c2db800300f6174c56a85d50b9a00644c0893d110222e44898203003a10042e489bf092a283c50b8641142501fe044820700fe110c21d8075086e10fc2da81790112001402585b700f617542e6810f0a1209cc2e08a0e821f17944bc407f80ea08c42db8ae5000a012c044800309be1ad4087898112ea01ec24585d515522b5c28983cf08d601fa087c075011216d4572808900ea043c11342318112044c39a80c9114a22e429688b4844f09cc3994223896a29bc0e482591149081e193800500d60cc4038826b00de012c04480030146081c4c48947114a297c4364207840e230429188b8840f07ac2e98473040a177c5348a0e840b25640f7c52312c1023645a890f10fa25540f58025012a093c04641eb80021a040c941db92aa093c45a41d986620c9c034826f03b5057e020815e80630124018417582ea26b20cdc5cb0a7d064e0b0886282f300e42224175880222a20afc4a1048606f2092c0df024a10044fd415d872206040c686da82a70fa457841038cee03f40818004807b05bc0b8803c828f0c7c21b84fd09f61274167412782de05c423d847d0041045e1fc88b881c313142894065800a017c03280a8806308e42074003800627dc0a3811713be014c07089c3006224fc01a812700fa061403d4127806224fc00189f70782282c08b89df01c2270c24b8aae822f000c1d589f68063000c4fb812701c2270c00189f70782282c24584af0e2a00c408b803b1092014c3504031822e00ec424800b0082221406c80db0061045e00189f7022e0f045054117800627dc08b81478786212208bc00313ee045c093c3ab13bd045e25780e11386122c08b8a85013a038402984af138600ac1c2800313ee205c45e812701b2041c03d8005130a17542e9806700d211cc56a891712ba1a8c29185e70856052c116412780a603844e1802b024e174c52a412780a611cc33b80d300d209340e4895c822f014c07089c30056000c4fb8171110a045c45e8101017214541e7806915ae034c4ae8631018f09340634117910a03844e18003102e05c408580d901ca02dc11b89848217014c015807b0baa174c1ff8aa915aa2a6c35140e180060edc4fb40c788e60722046c1470ba5011e127816505b205d456f81c4806319dc45e4003806222f411a808d075202341c48003110a010c063809712ba212401888bd009a039c023893f0052205c03d810d074e282a063c03102bd025e0b78171033e01c4010408d808e24fc4e18497006a0e14202843708860fb401888bd032e000c442881702e2023406c80c71092013403d80830baa087c55485cd017e0ba40d5803f067e239c15381270b8e025c08b827102f2042a063c331063e05c401b8109048e02fa046c405086e110c1f689c3006222f4023893f000622140708af1043e00dc42480e7009a020e24b803515ba2b42018c047127e000c4428405088610dc0b88083130a03fc070821f006201ac04680cd13860fb4126826704c200d424b8af1143e257401b84b5109201440a98ad08063020c4c28003110a03fc58d803113bd023600188850106261407f817100d603341338a1f074e14845054083810601ac023893f000622142028331063e09c412380e101fa212401483b10526282a041c047127e000c442840506620c7c138824701c203f4424802901b2020c0b7817113be0234029807b12ba174c0cf806915aa0084021803f13860f24473849702b226a410c81f3122e047406385c9032502360018885080a0cc4023831f04e2091c07080fd109224fc0148443086e05c402e84bb09d6002c05f808d07d90386221843702e202f405b804307d9020e21b817100260e3405f40478006))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9a0a8c15102cf0eac4be41518a460eac4fd410f821e03d429188a4821f030c07a8523018e25f2085c167000103d6221843b086e10fc55d80c713f5038629680e081d7002c33686711552173417b82e900f6000402780eb0c2e2322075c151025a06aa070c0eb0cf20024020892d008625d4070800b01ea00fc468815912e2059c00085d51552085c2bd898c81eb036407d80e715de2292075c00901c203d4087801d0716025c08580ea821f000c0b880d901f602dc0bc8aa5032903ae075807a8217000c2ea8aa90a5a0652075c05101d503d600e838b012e03840048075000605bc0b880bf15e2087c12180d90416042c2e085f305ee01ec02580f50041042e0018171017e090c296892c81c30024001852d01c1033649888d70942057c12181c1057a083a00ec00900ea000c00e810b019a008c0158029021e10140cb83eb0791065e0b880bf048624c424f82d4821f01d40018171029202fc12181eb0175033603a800302e20334296819701b202e40a980b703de087c1218639021e02ea0cbc52d019a000c0eb805300f61754554819703df0f3c30e8148832f014c03d85d50b9a2aa4001809d02e202fc10f82430b82065c0a781eb876e24c20ebc00302e2275c1f48153020202fc458821f04860134499807b0bde1702066c00309be002c0f581d7079e02c40668aa90c3a14b40a441eb8082010c005809d088610ec21b843f043e02bc0668aa90b9a1704222893101ee065a066c0cd0baa2d9a066c17100a601440268951116209a406641d7808200fc021809d017a03640eb85d500f6014c028804f136e236c49989511216122c0ac86071339075e00185cd03ae235c498848d035613ec159849d1395075e554848b032e236c4998159042e26742bd89e6832f122c1c28053095e01ec2e98ad5073e064c2c5858d101e065c2e1410b800605c44bc80530216038403d85d505ee2aa42e6867102f2065405f8679161106561e783eb0c3a25d20bcc003043e090c2e0892c81c305c4070410b80a6000c0b880d90216008c01580b907d625d2085c0d9000605c408580b9016e0f3c1f5821f048625d430e892d0c72043e12f85c0821703642578811013a010c020867912ea24b408580bd043e17042f685f315aa17d41cf8ad7079610240ca410b80060fa4206897c803b0024001801d01b2042c4bc898900a605e4011810e82f326240a9838e821f12bc408809d0006010c0208975125a0fdc4be83e9017a087c2e085ed0be62b542fa839f07fa0652085c0d90006110c21d8437087e039407d8523157627ec0a9800b0ced0076004801d021e1bbc04e800302e2014c257807b0baa174c55485cd15aa0e7c291881902f2064c4e3810b07d617040e7c21f017d064e245852d02962b5a0bcc819013a010c02089c71282122c532852d02970f2c54d414987d20fac4dd410f8006008c01580290a46042a06ec443087610dc21f8171088a03744db410b82e2271c06e8940803b007400489890216043a070c02301c1042e034838f018f040433b401d80120cc4193826d003a25e44c48401018e2292070c02b005225d449680dd87d6033e12180be818f0e3c08080d280e70144005802309d5007600e805100120274291881900e6002c011804100f62504086822480e7148c40c8051013a000c0b886fb07d2054c05f8101048623044a08029021a01ea00ec1ef128d0026002800900d200740398205128d01ce002800900d200741038073018e0094067886c818f0014025808900f6174c23986250a12001402584b1011201ec2e984730a6a2b542ea8331064e01a41368067018601d44f1891b10320e1c1cf842b0296034c08c8405076e08b44e34073800a012c04489811102256450780250c290076004800309be00140338069040e012c04480c7003a21e44a8890b004a01ec2e984730c4a2c5c12680e113d5007604480050096081c004806900ce000c26f8073018e037400e84c515da225206ec00309be030c012807b0baa174c17b847315aa19c406e88fb0c4a0934070892316ee020448f857b12050376257839f070e101400184df0a06172421580dd0c4a0e54126814b01c2206c11683b7139d037628180030d4a25a4576896c818f276c44089591226009425d823d00f6285c2e980c701c101ce00184df000a00240338069040e01cc06e89db12b2244c11e80e1142d0376002804b0016022408585ff05ee01ec012802701ba2182085c207001201cc00184df000a019c03480e1021625444858b1713d5042e002800900ce01a40258089003a009403d85d315aa02b42968955121e08f450140ad91fe17244c84073800a019c034804b049a01cc4ed8951015a1892039c00500960224039888112b2009425d8a5c80e70014025808900e602b431280eb8a5a251a056c005009602242ff82f700f60004012819280e721f44aa80251586189200ec86310d208f44484009840e002400e807313b501fe21d8327065a10fc10e859d05c501ce458897910f2000c34085d308e6189c4a885d50a66009404a84a1000a0064005801b01120cb421f86ef09be132457185130a1e073c0df81bd043e02b41e784f7021627ba00ec0030012128410380050096022400e807300da01fc012807b0baa174c17b853315aa19c40a488a501d6148c46040eb80da227445285030a5a) (ReplayFast.packedGroup 6 0xe4014802b01420ef449840ad8a1e13dc03f84828143000c0048011007200ac029849902de0c9c0b8819d02be090c0e080bb03fe02fc05b83eb029203644a6899909760fe457088ad120e019c546802102da0282052c029005605c41dc86fd12620fa4067403980a60044004800302e202c405280ad07720fa40a98101017e036410f82430072020c07940ad814a02c41cd8043002200240568125000602ec0cf809d02de05c40348aef0042035c06c8389016a014c03d85d315aa175455489fb102a26ec0a784b314ca125c0a5839e817707a40af40b580a6036403d85d315aa05c40b7819f00420fdc0b7831f0ad628cc2e4891b0432056c4d685b1039a0dd437540ad80a60cc4193826d015a02d432180d300ce036403d85d308e62b540d7839f07ee258414a891a816b0e6c06f8177016a2552052c0b10086000c004849909be12f405284f709f20fa410f82430176000c1f583e9097a137c0298513049a038c13480f50106102c4dd40f581f6051a071c00307d60fa41e7805301c603ec4aa814901362a5c53240e380a601ec04185d3129a11cc04d40bb80a601d405d80fb00f6174c23983f90a26227c1268269013624aa052c0a50011033625e84df08fe1204066407f89be0c7c21b807e816300140018009002202c4070806700d2006424c84bd0036137c2418053011201ec2e98ad508e6144c287824d013623ec2e4855712d1038625e84df06620c9c56680050032126425e801b09be120c196843f01c208742a18541149a2b9427c40e18032126425e801b167902c600480b1088610ec21b843f01c22aec1fc83c113f503861fb8401078222d2058c00500d20cc4193826d01a601d41e08118815b12cc25d89608147000c0b880b9016e0f3c10f8243032224b2021c04312fa0044039897900120ef44ba802b015a12fc05185f0815b00242b5804300e602b41c78988815b01cc4bc8003008625f400483bd12ea00ac05180ad09be0fe42898269114902b64c88947047a185c47f40a39322028c07388a500d2019c4a3823d11fd028e029807b0ba60fe456a88a500ce02b2021c3c1001100761e781ce80230024201800b000a010401f804300460024198832700e6004426180a3016209bc0ee81f301c2014c0ba80e301e6007401c40f3882a271a071c00b000a00fc47584011131007600e816b162217ca070c9b711b624cc458899d092e03940ac40b18012002c0028677015e02c43248002818f060c3a940a380120044261800b000a004c001849909be028c5714011818e01cc00580050022004c001800909320384005895112c2190c38040c780e6002c00280110026000c00484990782031c070c4df097a120c051c0a309be004400980cd863e10dc287807f824601fa063c1c30046002c32180df016b01440e180e500f6174c2398a6f01e606ba051c4f7016a13e2039c3b10011007624b89348013002400e8981014626fc01580e112b2038c4ed80c701ee12ec028807b00e60f542e940c7803a03844ac80510012260405189bf005601d400180c7019a01ec49e85d50942057c12181c11552083c15e82bf11c6085c50940e3803a03844ac80510012260405189bf0056000c0b880e3001601ac06380cd117201ec49e85d50ba6090c5548473017e2c94075c3cf0c5d038e1c5801d001205bc0b880e3127a0674020802081c70024070801d12b2260402880a3137e00ac075807b0baa17345548075034a125c066820b05d206ac01f88e3025a04bc3a440e1803a00244c080a3137e038c1c5809700e200fc02088e3127a125c075815901c226940278607122503ae06c80e50cee22e2070c01d0012260405189bf01c60e2c04b8041127a125c01f80e111c5038e0518075000605c44ed80e3127a090c02080bf07d20f22071c053014626fc066803f11c603dc24b805301c300ac03d81590baa269455482170af6284a066c0a3137e125c015800302e2031c03d80830baa087c55481a1017d031e06c80fb02a627ca051c003093e010c1f582d4803b002403a800302e200741c580e10146008c0158029004e025c0a480cd017e0e8c12180ba8147038400e80090006028c07180eb018e0e2c1cd809700861b444dd40eb80120074051838b01d6025c021821112e903ae004801d01c2028c07180eb074627ec291897c81d725d44a680f500a225d445680e500f625d4323810e81c7000c0a4809d02e2002c025807100d602fc5788151048603641d1893100f6204c4a6810d1159028e070801d0012000c198832702e2038c075800b009601ac135815107d2028c0a980bf01b2087c121807b010624b41cb810e82a325f40b3895481d7038c070801d0012000c07580c7818e25540288150818f0cc419380a3018e09aa0a8c4b102a1059e56288b482a3000c1988327014613ac13540eb81c6038400e800902ce03d432380eb009a043c072807a821f174c2398625040903d606180eb8a4603d2071c0e1003a0024075810f01b201c433b80e31149043e0a8807101ca043a0a8c0710d560eac4be814781ca22d2075c009003a0e2c04b8041007e133c038848b01c2000c075815111a2232c46f852307d223ac26f86ab1132013432d808311e6087c576814682a300741c580970012010403880e100ea000c08585d5155217340f781510d560eac0a785c1043e)) (q (ReplayFast.packedGroup 6 0x1dd20adc20103ce19ac0a381599432054e2b38a1c82a3131428c414f8b2a164c0ce8389094e120a0a5c24d0a31051e2ca8593033a051c1c5814b094e120c26385230a5a0e8c4fe414b871616542c9819d0296120c25484c70ca6148c4e4414b894212940a484b10a52257a0a4c5290c7628920a3c3bf028218ec0a389e90ae627c20a3c63b0c2227342b989d4828312bc2588952827b148c4f241338a5a27f2098c4730c4e258c2008952825f122c24489cc825b0ac40454129820a034a093c0250c9d012e11b804a80f300940768078810f08dc0434125849a018a091c27906ed046622684470e59045e1b2817a81bb0d7406e41138662000c271831f0491043e02e8162821b019c334410386be0f32080c18303121d2207ac4cf090503ce191831b058d03ae1a48ae881d3128427f40e382fe00640c1871881c312840dc40df831a060c3c740c7831a062406340858576021200ac0150d3903760a6817a81af173c54e807e819f2a742cd4049867e088415782a30091033626585368197035426840bf9526166405dc605073a0aa4117403586a600d205cc4a109ed02de28185a6816b070c13540b18982120a048c1c3018609aa024c6290d26166200bc0490d2d003e0078017012102be1a88318815b0d44189837c8023004416640ab96161662054c4a109f1025629d8094814b0b1425282c8814701bc0ab4089858e128404440a188ea11ec287409b8992144204bc289151902560d282c6811b13bc10a822e8117066c0304089858e0b2402281bc810f01043b14085856e0cda041c0410cf501fe276845280e701445704019830a0062036c4890cb501ae1a7841e80ab015459240698b1611a2032c35f05fd00de1a8803680c7017404d40618066085a02fc05b0b91012e0248682808f01241c94043839a2c0201fc32506360a2c123403d86b2141c13a83da80730f2c2278432806f151c165403589ea0e0a014c0510c4900860308ab4803b137c00dc4c70a1d00660be81890e5d00460fb82c880170b640e5400987ca13da002c06701ad000e00283b300050016001800910620eac1d888410a5a2112001c01900220efc1e180050006276c4f9800b07f2040c45c400b80be045a002c00b006e0012001c00306620c9c010801d00520014031805f04d6006a014c17100510076042801d0009006e0018171003600a612180b6803700140448065010e017c39a852d00350086198832700420014044806515ca0214031808700be089c135873480430074010817101720f3c05b821f006a122c014865e806b14b44dd4029806a04c2010c92d12ea00d4051401d811e03f4042803d0c66049c2f880a90a4614b44fd867503762b8a008c019001220c441e88450d8212bc004808b013a20c4405800302e20edc1f48839003a04044108057004202fc10f8243105600d400885ed0be62b542fa8193073d0086004808b0916000c1f48023007e01040578825105613f40d38217056608fa00ec48b00060fa40a980bd0082087c415867d0021006e0ed897c803300241e383c10d72160c25e800300120f1c1de8839011612640b7831f064e05c42bb8019033a090c02080e900420dec0ae4019906a20ac01a816f063e0cb4163885114c617cc2fa821702662092008c035092e2b42004c00900520eb40018009002200a405283b90072010c24c89b7003a0014044801b0032012c03d85d50ba62aa4239804700d2254453789e309be12f428784830a2601fc12684f701d60722023c43b007210dc221843f000600240088029077226dc00e8879008602940448005009601ec2ea85cd040611142ec8abd0ba611cc1c2849906620c9c45880e1012a278c137822304a6254426181e9149a01b40ec86e30542242c168830b0b8e26740a08302803b000c0b883e902a6040405f80d91162090c026801d126500a601c804300e6275c014852513c500a60398039000600240238029017624cc261819f0086004424c84df00d626dc1c483eb0906033427b406b833e275c07d816f063e0c9c0b8801d0096013c010890b04320dec4ce837502da1b12014c043007201cc4eb80fb008e0044001800902e225440288029034a057c12180dd03fe02fc015899d079e01ec2ea85d3155211cc56b8081092604a2014c07300722544028804313ae03ec02380111266007403589b6803b00a403d85d5155205c4041801d14c901ae1de8008808f00e402180110006002400280890036023405080ab012e01ac1d3804715ca1f14382813d10b902ae008804300720014044808d0142012c00c801b0006002424c8879004a01ec2e98473015601a44a88a6f13c6137c25e80ac815703840bb40478022010c01c800501120234050804b0036002403a8331064e130404b806f00d60e9c13581130dfa01ec2ea80cb015621a4431885d008e21c2055c32d064e0bbc058894d11f622841c283d9012a1ac405587468163033c0588907016a2272065c0050032006c044800303fe15e406540cf933222a405ac3d9041902c6193832d05f60b6402382ef115a0f643a3408d8096006c4eb809700de01ac04640a195a6001402580890072010c008800900060e9c43c802500f6174c23980a1097a0384034806712a2242c4f78aed164e27aa050c04b13c629bc4a8806902ed00e6004803901420ef437e40a18012) (q (ReplayFast.packedGroup 6 0x216a082c14f0042214c244805d076e0994421885707ee131442740d3829e0084269820f01a620fc06dc4c70296213a069c0770042134c107814f028e023c4a989e100a2121c28d89e5098a09944f6408f829e129c1c4859508820cd421c8435033a0334263808f146a146c003408f829e131c0478a2112c6121c0288264811f146c29083a313f102063358473022101de0108081041e269c03b858f0b2226d42df828301a902060ce81fb093613644b9894b0b2a0ccc2c983290b22120c03c826d135e0944282870e80f316440504077935e146c0a389aa807b00842c983290b220cbc177810503f600f441b894b134e24142588077136601e44cd8653010205a44cf408189620144335867108e62b5417b8395073e05142364079829e13144d78439033a0e2421a859508820cd425380cd133e0fdc1db89a280ef008401e883712960144482810503f6269c58b85ff08e60bdc335807700da26c42a488d5004e0a6203bc10503f600f44d3823913561534047815b0a3626ba031c025090e15fa01ec10503f600f4031807912b624540288aeb02ca17fc17b807708da270203bc1fb12b62bac2ff82f702ca01dc02382a10bc501de0fd895b00a208dc13f828b1106009403b80db01a622ea03cc105007a02040a380790a36257a03cc14700c6014457585ff05ee146c48c81650bc60a8403c846d138901e60a38047046e01e44434081807a041403184ad028e02044af88fd12c6121c26a866b15aa017c0ad89528103051c2568051010211cc3358171126e24620a3c5950b1e051a0b8c051010211cc33585ff05ee12b40b285e30542099403e827b126e121401181c1047208dc443415b8b2a006e2c8801a80c707ec0108847105e20a4031814b109e131c11e883e829716542c7851b1096051e11c80a880c72c5c239866b004216542c98591033a053c41d8611107e0e2c24184a11096146c287884e807b04140fd832f06520bbc01085930b2200f4031816910ad018e2c9859100c605a44b5406380a2051c25484cb00c628620a3c051071616542c98591033a120c24281470ab6002c49241478b2616442ad8a18807b04140fd832f06520bbc010803d029e08a40ad8147108e20bc31f883a828f056c0a5814682b7164c2c8855b1249052e0b2814b0b8a07844ee414b8b2616442ff82f700fa00ac2ad89d0828f256c47e8953129e0594098c48b04ad00f60108229020a07ec254803d12b620bc47e895312d613144b1813105ee19c431d856112cd04c60b2807d0056253c094c3f700e70edc4ab403d89520084114810503f600f42628a1910ae018e49281e102ca17fc23982f70cd609ec03e863b1126009c51d82370a9223d201ec4a9004208a408281fb065e0ca417784d1007a0b64486891d00e619ac239850900c500f6254853508e619ac2fe8abd08d607ec2ca858f00e600f4126827f09f212a40108129108e24dc425412988d612a40b285f702520c0a01ec4a90a6a11cc33585fd157a07ec010803d00e504a61508023038101ce48a863b12521574490403d8b2200f43fd85050ace28e201ec591007a142442781650ef100f6286884f142205940398937060a103401e41058042136c107408f929624144cf823d1365016606380578c02061c0be87a480ab148c4fe40218402008402a83b313b90156010820102b611cc0fe89a703ce256c0fc898300ae24542c8805d0976018c1ca8a6f00aa0934168814708f2284202bc5950b2201643b282d914de12a40e2814b142100860ad847303fa07e40f38329065e041401082ef00ae023c4828129124a0b6c1ca83b3121904a62c883b3121a01740318a6f049a11e448e408f896216542c880590eca2c5c0e48a6f135e26cc126815080af079c197832903fa008417781f902b6041456a83330b26164447e83b312a6017c4b5855b098a09b4098896311460fdc09489568043079c01083b3028100860f381f903fa056c08284730b26164401080570c4e072429a824d05a2051c04781698996156a047c47314de14d416886270882164c21c84350b2210f42ad84c513ca023c55d414785a2056c0fe814711560ecc047899e828f056c239808103be2312047c08f0219015e0f381f903fa056c0828329065e05c402b82f102a9015e2ca8591153d00860108ac90042079c0fc81fd02b6041423985950b22015c02e814702d209440a889e482d301740bb83210652071c168837b06ea05e43b741478666164c1948591049a09b40e384c505a2156a02bc1e7004207e42ca83330652164402b8a9f04d9015e4a980571146023c069402183ce07e40fe815b020a051c3378abd076605dc197832905e20c842c8837b06ea05ec4b5816900421dfc2a9877a830b2ad44674169860a00860b48021119d05ee02e89ed05b60c140bcc169004223720bbc99f00ba252a0bac95700ba27620b8c52312c505be29d84e30b2d058e2638518820b11cc4a48973020a264c16d8395076625ea082c47312e6078448084730b220ecc4bd8063072a09341688479131610041fb88a712fe0414086415b83f2079c100866b02b6260c0b1894882cf14844bf41638962135424583bf12ed0576290897b098e262a0adc66b03fa07e40f3820106520cbc0a389a712b60ecc4ee815b0a9a08f416d82f1122a008447289a706420ca41bd837502d2) (ReplayFast.packedGroup 6 0x78c00e805512e6266c4d88093036606b4308802b0cda19c455482f70c3a01ec1e780d901de03944398af51155015600e84af0b0a01dc015813102d61844336866b15522b5402a861d0d46113c2104093894a164c2c7854a80ef00744e684a50022078c4bb85930b2214a44e285231392028432540738b26164426682ed0ab5011e2b089d0803b12bc00881e503c600744bb863b0ce20bdc5a9816d1335007600881e500a6078c0158b770ce20bdc236807b02da03dc4b94011804200440fb8047003a25244178073129e01dc4a980930ade25aa049c57b12ce01b4336866b15522b54030805f119e23f40228ab680ef00ac2bd89670ade25ac036866d0ce22aa417b8061119e011415e83ab0272255c09080fb07ba23f2039c01d0022011c0fb89490a5a01ca00ec01d004200442c0885a809b16542c7852d0a52210c004884a803b004403b8047012604bc023804d08e619ac584801c8127011c00e804d08e619ac00881f70af6024c5bb898e8127004402684730cd600742bd80471612122429683b7140101562458b30803b011c00881f7003a053c1db80550a5a057202ac97f13b2131c02a401d802201342ff82f70bf22aa402381f7012600744bb852d1379007602885910056187403d841112fe2764291852913fa00744fc4093802201342ff82f70bf22aa4028804703ee16542c783ab12f626e409385290056187443d89e1079e128412184fe809b004403b8047009a02c40658051002207dc023804d012619c417b81270cd629bc31384b10a6a0b44014824d139222bc43b809901b62c5c484806701fe26e433180d9156a01ec01388d881ff16542c8816281b727242ca859102a22742065c01103ee011c0268093016219c417b8029005609dc09d40b1825e2b6a049c4b100a225dc2458077131e1354336867115520bdc030846d11a6011415e81390242058448040778b26163c15f84a50a9501be5508ada809b011c00881ff03ee16542208335087210d40ce8389094e01bc03b804d019a264c036898f0aea265a026c077029e00a4126897b16ee263c2b1804c80ef053c25880510a6a0b44335867105ee01dc4c584c7098a25ec4c98b171202024c45383f901470edc4bf409380ce043455a80d90216234a03bc3b702cd01be028804714de0edc09980470052093457d404d8b22032a023c01103fe160450e403d829e131c5088983074614944fa401180420ca4197803d00ee004402684db041e256c0a982f1008e27741d2838b02a6286416d85950882164c21a8591033a270403781b1047208dc13f8483141a0fcc44184c707c21fdc5088507100101be50c85930b1e024c47285dd00de28540d981b70a95024e09080a280df05ac2ee85e3142a0a842eb404780ee004426d895b009a054c50c8aeb0bfe0bdc028804702222702023c4db0022013403b8021041e256c0a9839b0b22053c268804704fe0352023ca19008e0a840b685e280d315f44f8404d80220084423857d10b500e62ca8593071602c2008c077007a0084269820f00220134417883b007220fc037802101b62aca031c041046e03fc57a403980421844245805d04ca215c1c284b1033204fc2c285910cda19ac3388aa908e62b540e48535073e093416882d308f2213c20083fd07ee142c41188431676019c59a81070cc6106440f8093005e0e641748ad7089e00e4218811f00c201a2026c0110042134c1078077007a0134031802b091602060b68b1280c712bc4a7810513a2020402984af0b2219ac338847305ee072429a824d05a211e44e48401115e019c59a82c110ed0136008802109a6083c03b819d009a253c0288063020b2bac239866b0962020649b81471389018e4dc85930b22274404084cb090a19442ad404d80ee00f4245804d00c60414554866d09aa2b6c0a08ac912d5041601e8077009a018c245810505ee19c426a8adb08ca259c087812d119d041601e8077009a018c0948105028a259c03088ce828b122c2c9859100a2072c23682d102d605a446e4129807a01dc0268063021e0144088c16d08d9043e09080450b2a110419a8439086a06744a9896b071603340da813880c7122c194832f0a9a12b417884d50cda19ac554847315d6254c4b3806f00c20612026c48b005616542c9858f094a043c25684d50cda19ac3388aa908e60bdc56b8aeb079e152c0d981ad058613fc467895f02d6018c03e800110d6013406c8af51145043e252848b0b2a11042c98335087210d42c7819d021e0e2c24180cd0952135433882f7020a0b0c2a5410f8ac227b2082c96b11ea0144069c16b08d902062ca8441066a10e421a89d113720e2c066401181a60084269820f002202042c883b712ae0fe4451826701a90206094896280230414069814f0042134c1078077007a02042628561029e12a4190832f021e00440238239046e0a2c0888a31049623b2088c401022218ec3358671021a0bdc44d885f02d609ea088c51b1449043e0a784a902420edc08889fd1402100424488b700ce043a088c1110cd618ec1fb8a30822311cc1ca83f905a20fdc0ab806711850206069810500a60e6c0a784a90042134c10780770b22134408881451476020431d41458ae628f2088c0530b2209942438489028e0354512827f008e152415088e902d6178a082c0d3004201dc41781050ae6)))) (q (q (ReplayFast.packedGroup 6 0x2aa433683c70c2227d2010c01500c20082014c7d709da1f3a010c01f00420f1c4fa4023805e15fa00fc5950b1e02e2005c013002a018401183d707b2002c0228001093616542c9819d001e057c1fb8a21097a120c00f8134801f126c2ca858f09ee221a005c3d707b204dc000829f008a00541cd83c9018204d4007803b10e6223c44188650926016c00583f7005221ac08e888a807700040af80fd07f222fa014c3f910bd008e00a806100021f443b0818f0f21004e009858111ed004e00a806111c2008c009857311ed004e00a88e1073600042ca859306420cbc0ce82c9037e004c01d848307920fdc25e88ec80470004190858f065e128425280a511d223c41eb87cf0fa614f43e1401580fa008c014804709120054040804b1369020603e83c310b5012e25784d50cd62b543368aa90ce2275417b8585009501f61e18029008e122401180150b0a159c4e889b310ae1844336866b0ce22aa456a82f70095011e00a83c102b100a600a83c1005228542b08a1880530054014848b008e04ba014c023002a1614584866d0cd619c45548ad505ee00a44d889cd00960f0c429404b895e00ac598804f0d462b5c20b83cb089e0aaa014c023002a000414f8029133623641e1883b00a6009c0b5807c8053000414f8561136623d401483c310ad00a602980d2804700542b7858114790056011804b0a9a0f0400083290b1e16441978573078616fc2c083710052284450a8847134e00544ad82f115d60b6c2fe87cb0f922af429e83008053008c2c08591078615cc0258595025e00a404081a3139102062ca85910346213c04089ae8053008c2b9812f0b020f0c025809b00522bec4d7805d12c5026e4a7805d133500a61268029105e02044a5402980ba20dc01484730c89017602e826480bf16542c882630135008e02583c1143a28e44ea805f145a008c29489968047017c51685910d2a122c00080230106225c1f08b650c39008e0008023005e06f411b889680bf122c00085950b1e16440af84a1028e13dc0548897132e0f3c10f802f15ae18c431a84730bc208ec463811d01aa04944b7404b80be012c291851b132e051c5164077808a29aa025c05f0b1e16442b985bf0b02012c097851b0189017e2a683c100be11ac00085950b1e270450e85730b0228544d3849300ee01140de80cb02be051c27b888313060f3c0178ad70c7216841e1884700a6193a065c5810b22163c2df832106520dec5068581134e16442c785bf1382110421a828d078608dc423888307e605b407683e10e3d012e19083290095017e02f8001033a164c2ca84830b22141437a405f896e15341e083870b1e121425084a5018a146c26e89c1142a28742988581134e01dc1e18847005605b402f863d15522cec56b84ed0d9103161e08a0d138a148c4c38a2d0b0226ac04083c302950206015808080bf017c20089151176019c57e40b189ae120a049c5950b1e13da043c001088210d40a3808707e501860008441086a0fbc0af83ec8097051c1bd403d82fe038c0f887208073002401e40118002110421a803100960fc2004c19d093600e2000c01103d2002400089dd03c625ec00a813c809f013c55f4001833a004404c84a1099e078c0f480011306261c2ca85910a36143c4c54001802207a4000819d013212841d589f5004314a44fc400d95420182000c0090022078c0f4819d0002129404c80a313b90006006801103c607a40ce80010042133c04c814f090a031429389831382245407d802b07ae013c1dd4077942a270450c88e50a6204b2010c00109c600840068009002207940f181e9133e27744bd807702910006010800d001200440f281e3033a024c05884a70132267c4bd89e901f618ec33882f7000102c60498021001a00440f281e3016212840db81b5135627144c38a25029203ec336867115520bdc030811b11d22be448c40b18126002400881e3033a0264051c52d12f502662ca8593071603d2049c009002207a42ca8593033a2774506838b099e12842414021802207a40f18021001200440f1859508820cd421c8435033a024c29684ad12f6264c4c3838b09420332049c0090022078c0f48593130627745068525071612843258a10804314ac2938982801b002400881e303d200842ca8593033a211c419883f0716133c006848280130084004801103d2211c0f188330b2a164429181a3109d0036250852910950026004801103d200342ca85930712129c5718a1107ee00761db89f4801b00440f181e90012079402989c1005600742e985d915aa2af400a8a11080222ec006891500be0562006c983134e0c84194859102da0dec1ba830505a2003450884b30d4601cc50c85530efd007600881e303d22d9c4c140158b2a16440d140098022078c2ca8593095e00741c484a715c600542ca858f126e0154049852313fa002451040938b2a163c4c3800912fd015629685211315005602a8011003a053c26681d503a607442ca8593094e0e2457181e3002a262c1fb80a2802b19ac56a867105ee005403bc67105ee03ec000c16d000100560298015004e01dc0ab8121076e238203bc07700be0edc502401580fa01ec0b5816501b2039400a8077876e244200ac01502ae0344090889a80ab004400e85950b26129c1c48ae303ca078c4b98523135d0076029801103ca) (q (ReplayFast.packedGroup 6 0x3c261800c801f002400383b7001e160c4fa400f8ade00240008007001e0edc5028017057e28044ab84a700ee23844bf848915b619ac338847305ee189c58b88b712220efc1d2884313b205d4013807b01b20432007c007076e003c003400d80120072005c0b30229002600383bf0026001c25380010016003403b801b003e005400480390062283200ac007029e12a400089e113ba23740af8031097a130c013887b12f6279400a8952803f0004003800b0026007c4f080310145007e1d2800680370004003800b0026053c425883f006200242638055108d0036006800b000e053c00d803913ba25ec25e852513c9006e006800b0146001c0a784c700a900360058013000e129c000819d0062278442589ab001202640478a0c80171014003800f0b2a001c1c48593094e002c571814f09860154006400b800e053c253800b106601342928847097a213a005c013000e002c296852500360ef4508401b800e053c25480010b2212f4506895b02be220c012801e8017006c0298013000e053c0008591130e25240af886f004a002c4c1805500f6174c239812501a9002e25e800a803f2c3c010401b8026000407d80f1130e057c4374013880a001c0078527000e0ef4009400f802207b2006c3f71421002e1fb898a800f002c00384cf0741001e003800b0012006c007800d0a4e27044c1895b0056123c1eb80fb00662b5a006c0070016002400d800f001a27044ad802b091e0f5c0288ad70c72168403d800b0012006c007840500c2039c07888bb00c6220a006c02f000f002c004838b0036003c20280610b2a164c0ce800700962714506802b07b2221c0068a21098e120c2528a25003e257c25880510a5a261c03188bf01ce03e200fc04b001600345108009141a003c00080710c320112006c04b001600240208a0c800f002c007840500c200041998329033a001c4e2804709420034281809912ee09b44a782510f7d001e0058009001e10140308007004500561288020800f006c015800f080a018430e863915521684336801f0916001c56d895e800f002c00d819d01321294512806d000e15bc03980151355008e00f8a0c8017006c03a800f080a0f2400580688037002c00d8009004625ec007840500c214ac00f89e08047006c0058009001e101403085950b2200344f0851d0045006e007800b00362774025852713c1006e014803b0082012c2ca801b1441012e007840500c2007a023c38b0b2a164c0ce89c513921284263848280831484007403b8766211a014c3b3005100be293800e8053003c2938846801f00bc007800b0076277426b800b093600a42ca85930b220674241804112f6147c28789e48083126c00589b90002021c04186f107c221ea017c02f001e0104023800b078620fa023c3af02b6213a020c02f001e002c01d89e50052121c005852913e225ec02f895300a216044cf82650ace27b201dc3ab001d00be007851b0053002c00083ab137227840af814710f625ec017802913ba04f4000803b107e038410f815f10f600bc01489dd0916051c4bd801f079e187431a8aa90bc219b411d88b3023a2b6c4a9403b8002057c43d802f005227740a3897b0b2a1644077852313ca007c0d183cf12a61874019c67f027500a60a3897b0002057c43d84a10b2a164c2c8819d01260f1441f80ef0052254c26184830826028435b850513c900a607785950b22014409d85d308e629bc011c59f13c90086077805114b900560278918801f16542c78061001e002c4ec800913ea005400589d9001227d401089bd091616542c884c70a5214444bf823704c621fc4ab806f004500864de80610002163c010887f005227e41f087d309de1eda014c5950b1e03a2010c9bd0002010428081bd054212945008021057a23840458531140a15a450440218016276400489f5000201040de84a51402057c4fc89bd09160e1403085850b1e268c01087d307660f4c1ef88430ed21f5c3ec816508362dbc2174021941200842b38a04804301b429884ad0cd600843db86dd09ce170a010c4e909e61bb42e140158a3627f2009c52b130500362ca858f094208e427f400b802a002c03085950b1e003405c89c4801b005400589bd001a149c4e0400d8936005400589bd0b2a164c0ce851d139212f403c84828017005403080010b2a164c0ce800d0016126c00983d70075004e00580150041002e006800b002a0184000858f00261294019852714021094014403393ea28541eb84250f9d004e006848f001600cc00a8061070e00042ca85930b1e16440ce801313ea0f5c3e986f10dda1f5456b84e5090618c428e84a908e628442e18ae3098a256c50c854f0729004e0068527001a123c00a80010026020c43f80470045004e00680150a5225fa006c01500c216542c7800d001f02e44fc400d80160054030804b001a016c0098493084a007c50683c7001d016e00083d90f9e1e440958760801b002c02586590c220034009404b8ae615dc50e8659145a00040af8896808f2aa43368610808b14b44c34013800228940af888e801f126c000800f02be020c425898700a600ac59880fb0571002e00a839b0016004c01083c880771bc405840218afa2822009c00b002a0184010897f002621fc11b81090179004e005801500c2004c00f89f900020a7c50084930046) (ReplayFast.packedGroup 6 0x60008009002e017a004c34b00d2003c01e800700120f440334009800201841a380b3000e018c1a580650d322a4c0d484e3001a092400a807b04261434081802500d9001601e813f0002001c2098155008a001403d8009001601f200dc063001f003c01e85bb05e60152007c06f03020182004c02d006d001e004802704e2001c00d801300ae017410a8041001e008a00dc0570036001e013800709de007c361828f00a1001e00f8007004e016c01484510b361a2454780330d86173c03f801c8067001c013805b0052114403a859a803f009c02684ef000e0dc4013805b005211442cd868900e6007a003c0330026060400380348067004c0198007850a001a03ac68900e7182401b405b868e0d14027402980b200240208013004e015c03a805b00e600a4021c45108ae010a016c4e10059020e02b803c808b0114187828705b901161878044810316a422f404586da16c418e82f1039a0112029c5bb05e5009e145828d000d00961a48024802705fc0138053050e004a03fc0410011014e0298027851e0a0c0bf809e8037006c0c080788013002401340578012015a000c009000101f6004876c80f700243b8407980121ec203bc0090f4501d6004880480e70024403407180121eba037c0090ef901b6004877280d300243c2406780121dda031c0090f110186004875680bf00243c3405d80121fc202dc0090fdd0156004876680a700243e0405180121eea027c0090f39012e00487b2809300243d5404780121e82021c0090f5900fe0048792806b00243cf403380121ff2011c0091011007600487f280370024401401586361a1a008c14d0bd214e4008401380121cea008c0dd01220b82004c1830022031c0048033009100260c4804b0eb60d04225801300961d6c1a0800901c6005422580470019004e2d1874a80130624004874d007e038c01a801500961d6c1b1844b0b0e173c28380290d32004c00e84e301660a341a5868d04920c3c10980230ea100460c58043009e0164028811900221ca400d8460809f012c0c4875a801b02cc006404b80b216ec02780e28093062402540438312012201fc0090095005606380150b76013a00ac1830312014c02180c70eb21d6c3aa8055007e1d3c01d801480ab00243a6803501ad014e06380518b7a013e1798100808f138c213404582020172021c045000100fe1a08046806f09cc01b40338066016200ac183031206343a98041031a060c019801f002a1e9c1a285a30f5100ce1a48313001216c40714015802a01642dc800906e6038a00ac0590306062c00a80ad009e0d541b4872b007e0142004c051018e038c0198183008206243ad85cf0d322a4c021875900121d2c001874880670c4c2de80330029010e225844d0eb100fe39283f50e6100ce1468380805313bc1a28028802b015400a402d86c20f9a013c033005a0a3c143828d00ae1e4c3ed87bb00b60d840134033805a0a3c14387c0805b00b4019828b0f9900ce0168033050a1f32019c02d04e21ff41b087e700ae200c3ff84ef042a00be01783410b0e02fa017c60b005d00b601681810f4100b602b802d007d00be0648042805b09c4003828b050a0d5c2c38339003e00bc27781810f3e085403082a3005a014a017c35706720ddc31684ef0066017c01740618b0e169415280ab045d00160338ac10009017e10a879e802b0c4c1a680ad0a8e005202bc05700aa01763b3817d0f25016e06487c080ab16f4179405384e616b2027c45900b501361b8801e808f13b4213403f83021ec201ac341068e1d3a014c5070025003e2868052800706b41888097007e05bc0794001809e0164023834b0f020a3402e836904360bac17d875708aa01343c384ed068e00d4001868f0d2215442aa800f013a05cc0068029048a1dcc0d28055000101361b4804c80bb016402387810ee2142420383cb051a0d2c02e837b062a1d9a02ec35506d61e24064836e808f011c027c17f0e41011e02387810eda13c402c875708aa0d0c053800f0aaa1a44184807f0f0d011e3c087710eda101c0274015808e0052008c34d0021016e2de80ae80630c34018405585360ad2029c0c90ba101460c481830e99013e13982e4809b0a34010404b83061d3a024c1830eb1011e191808880830d24020402985d6086c1b4828102260d2c014402784e6009a016c587005900a60148244808b112c224878280871424583402f9526161c017833c80830dac2dd8558806716cc28b803280770a0401cc31301d500de284836104b500d627681a880670cec091403186ce0a0c02182f5039a0cac2a680b704d9008e14e839c80030004011402b84e600aa017c33f017500b6115804880570d14046402980020212013c2150a121a2c2d9402586260dea011c23304820cda010c34d0059007e00f86c303021e7200fc183031a1e6200ec18303121d2a00dc45b0d3d005e2de8034802b16f401b4013819e16aa008c5bd06f1003e20383e2801b0a0454c4009868a13bc225859a800f037c0fa4001800e0edc0068009000227d2006c3bd000d0006004800d14021224000400d801215cc5044001800200244d18007029e0e944ec81ed002225fc29189fd099213144ab805d1409000600480070002129c1c485950b26003c571800d002627f428d89f90a4600c44bf4013876e001a006c007029e))) (q (ReplayFast.packedGroup 4 0x2e025800f00ee001401a800b062e0a74023808300f20c4c01285cf01ae0c945478049002200f40598667007d002e00580470096003c03b8005006a018401e800d00ae01e41a085cf0b120d6c34c869b0d3e0e7430d85eb05c2095408b400b80160c8c025800f00ee001401a835b010601e418983810b9e1a6c547861b0022018400682e1007e070c0d6806b0ae20822008c31b0646013c02d80148017002c0128046801700f402b807900c2003c0058076800b001400e804a800b006400780770036011c14e8017000a1a4c2c3835d0c52084c344824d00260da42dd838100e20bec008401d8032005c21480048037093400980388033005c1a0805b0076011a00bc24d00260da40108078800b003c03b8587002e013c1838061007616ec023804b000a00f200bc4ef0086166a007c08300c2003c01a80450031003e01e8007001e006c00b804e80370d2c01e800707a1005e10a827300f213bc1b0802e802b13bc3018689005602542cc400f85ae011a006c14300ed002e02c8587068205f4002804b0013014c01f400586ba050c17e829d000e108c04086990d36030c064839d0c3600d410982e106d202d2000c00500ce020c02f800100fa0184255801a800b006c000807d0106017c0028699152616cc030400580aa173c03d80050061) (q (ReplayFast.packedGroup 1 0x16400180070079000e01e800900160bec1c0804b000a00d42de80790b9e1a645478a93001a011c0128011007a00fc0218002801b003c03b82fd00c1) (ReplayFast.packedGroup 0 0x605f400080588007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22978 : (runProg 6 (evenMask 217) (s22978,get4 s22978 0) p22978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h56 h64 h78 h79 h80 h100 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u100 Z2276 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2282 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2285 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2288 100) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s22978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5679,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1031,Z6620,Z1031,Z1031⟩,(R u39 Z1996 39),Z3506⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z6078,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1229,Z7810,Z1229,Z1229⟩,(R u113 Z2519 113),Z3857⟩,⟨⟨Z383,Z6248,Z383,Z383⟩,(R (R Z1435 u20 20) u60 60),(R Z2786 u120 120),Z4336⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z6470,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,(R Z1657 u80 80),(R u124 (R u108 Z3097 108) 124),(R (R Z5024 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5958,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,Z6676,Z1101,Z1101⟩,Z2154,Z3589⟩,⟨⟨Z261,Z6118,Z261,Z261⟩,Z1307,(R u113 Z2555 113),Z3886⟩,⟨⟨(R u65 Z434 65),Z6284,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1488 93),(R u56 Z2846 56),(R (R Z4746 u76 76) u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6502,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z1817 u103 103) u107 107),Z3207,(R (R Z5122 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5998,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,Z6770,Z1139,Z1139⟩,(R u109 Z2325 109),Z3649⟩,⟨⟨(R Z299 u78 78),Z6154,(R Z299 u78 78),(R Z299 u78 78)⟩,Z1351,(R u113 Z2604 113),(R Z4062 u76 76)⟩,⟨⟨(R u15 Z513 15),Z6386,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u29 Z1507 29),(R u124 Z2973 124),Z4801⟩,⟨⟨Z934,Z6548,Z934,Z934⟩,(R u108 (R u100 Z1861 100) 108),Z3317,(R (R Z5335 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6034,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1180,Z7523,Z1180,Z1180⟩,(R u49 Z2493 49),Z3759⟩,⟨⟨Z357,Z6204,Z357,Z357⟩,Z1381,(R u113 Z2720 113),(R Z4256 u20 20)⟩,⟨⟨(R u16 Z570 16),Z6434,(R u16 Z570 16),(R u16 Z570 16)⟩,(R u29 (R u15 Z1567 15) 29),(R u124 (R u108 Z3081 108) 124),(R (R Z4943 u20 20) u76 76)⟩,⟨⟨Z988,Z6584,Z988,Z988⟩,Z1943,Z3375,(R Z5436 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5868 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1037,(R Z6628 u64 64),Z1037,Z1037⟩,(R u39 Z2034 39),Z3536⟩,⟨⟨Z179,Z6086,Z179,Z179⟩,⟨Z1238,(R Z7848 u64 64),Z1238,Z1238⟩,(R u49 Z2524 49),Z3873⟩,⟨⟨Z391,Z6256,Z391,Z391⟩,Z1440,(R u56 (R u39 Z2797 39) 56),Z4364⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z6478,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,(R u113 (R u65 Z1695 65) 113),(R u45 (R u29 Z3121 29) 45),(R (R Z5050 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5968,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1112,Z6683,Z1112,Z1112⟩,(R Z2159 u44 44),Z3596⟩,⟨⟨Z268,Z6126,Z268,Z268⟩,Z1316,Z2575,Z3990⟩,⟨⟨Z471,(R Z6292 u64 64),Z471,Z471⟩,(R u93 Z1492 93),(R u56 Z2853 56),(R Z4756 u78 78)⟩,⟨⟨(R Z906 u20 20),Z6514,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u100 Z1848 100),(R (R Z3234 u47 47) u64 64),(R Z5147 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6010,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1145,Z6951,Z1145,Z1145⟩,(R u45 Z2331 45),Z3684⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z6170,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1356,(R u113 Z2614 113),(R Z4113 u76 76)⟩,⟨⟨(R u15 Z525 15),Z6404,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u93 Z1527 93),Z2990,(R (R (R Z4905 u20 20) u76 76) u78 78)⟩,⟨⟨(R Z959 u20 20),Z6556,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u100 Z1867 100),Z3325,(R (R Z5356 u20 20) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6050,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,Z7542,Z1193,Z1193⟩,(R u49 Z2505 49),Z3767⟩,⟨⟨(R u16 Z361 16),Z6216,(R u16 Z361 16),(R u16 Z361 16)⟩,Z1395,Z2743,(R Z4265 u20 20)⟩,⟨⟨(R u16 Z577 16),Z6442,(R u16 Z577 16),(R u16 Z577 16)⟩,(R u93 Z1581 93),(R u124 Z3085 124),(R (R Z4950 u20 20) u76 76)⟩,⟨⟨Z1019,Z6592,Z1019,Z1019⟩,Z1966,Z3460,(R Z5474 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5907,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,Z6660,Z1041,Z1041⟩,(R u56 Z2046 56),Z3543⟩,⟨⟨(R Z188 u76 76),Z6094,(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1249 u120 120),(R u49 Z2529 49),Z3877⟩,⟨⟨(R Z401 u80 80),Z6264,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1450,(R Z2835 u120 120),Z4520⟩,⟨⟨(R u16 Z793 16),Z6486,(R u16 Z793 16),(R u16 Z793 16)⟩,(R Z1734 u36 36),(R u109 (R u93 Z3147 93) 109),(R (R Z5079 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5982,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1119,Z6692,Z1119,Z1119⟩,(R (R Z2212 u44 44) u47 47),Z3632⟩,⟨⟨Z286,Z6134,Z286,Z286⟩,Z1323,(R u49 Z2579 49),Z4013⟩,⟨⟨Z483,Z6362,Z483,Z483⟩,(R u93 Z1496 93),(R u49 Z2895 49),(R Z4767 u78 78)⟩,⟨⟨Z922,Z6524,Z922,Z922⟩,(R u108 (R u100 Z1852 100) 108),Z3246,(R (R Z5185 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6018,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1155,Z7207,Z1155,Z1155⟩,(R u45 Z2335 45),Z3719⟩,⟨⟨(R Z349 u103 103),Z6186,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1360,Z2626,(R Z4132 u78 78)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z6414,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R u93 Z1533 93),Z3015,(R (R Z4909 u76 76) u78 78)⟩,⟨⟨Z969,Z6564,Z969,Z969⟩,Z1928,Z3339,(R (R Z5385 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6058,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1201,Z7553,Z1201,Z1201⟩,(R u113 Z2510 113),Z3799⟩,⟨⟨Z366,Z6224,Z366,Z366⟩,Z1408,(R u56 Z2750 56),(R Z4280 u20 20)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6450,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1606,(R u124 Z3089 124),(R (R Z4974 u76 76) u112 112)⟩,⟨⟨Z1023,(R Z6600 u64 64),Z1023,Z1023⟩,Z1974,Z3491,(R Z5501 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5939,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1062 29),Z6668,(R u29 Z1062 29),(R u29 Z1062 29)⟩,(R u45 Z2095 45),Z3572⟩,⟨⟨(R u65 Z221 65),Z6102,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1253 u120 120),(R u113 Z2549 113),Z3882⟩,⟨⟨(R Z405 u80 80),Z6276,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u29 (R Z1483 u13 13) 29),(R Z2839 u103 103),(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6494,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1763 u106 106),(R Z3180 u64 64),(R Z5091 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5990,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,(R Z6700 u64 64),Z1134,Z1134⟩,(R u109 Z2320 109),Z3641⟩,⟨⟨(R Z295 u78 78),Z6146,(R Z295 u78 78),(R Z295 u78 78)⟩,Z1342,(R u49 Z2590 49),(R (R Z4050 u76 76) u78 78)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6371,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u29 Z1501 29),Z2942,(R Z4790 u20 20)⟩,⟨⟨Z930,Z6536,Z930,Z930⟩,(R u100 Z1856 100),Z3294,(R (R Z5321 u20 20) u107 107)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6026 u64 64),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,Z7390,Z1167,Z1167⟩,(R u109 Z2363 109),Z3738⟩,⟨⟨Z353,Z6196,Z353,Z353⟩,Z1368,(R u100 Z2664 100),(R Z4156 u78 78)⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u107 107),Z6426,(R (R (R Z563 u76 76) u79 79) u107 107),(R (R (R Z563 u76 76) u79 79) u107 107)⟩,(R u29 Z1557 29),(R u124 Z3032 124),(R (R Z4919 u76 76) u78 78)⟩,⟨⟨Z983,Z6572,Z983,Z983⟩,Z1937,Z3355,(R (R Z5406 u20 20) u107 107)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z6066,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u56 Z1216 56),Z7680,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u113 Z2515 113),Z3830⟩,⟨⟨(R u16 Z371 16),Z6238,(R u16 Z371 16),(R u16 Z371 16)⟩,Z1412,(R Z2782 u120 120),Z4316⟩,⟨⟨(R u16 (R u15 Z732 15) 16),Z6458,(R u16 (R u15 Z732 15) 16),(R u16 (R u15 Z732 15) 16)⟩,Z1650,(R u124 Z3093 124),(R Z5001 u76 76)⟩,⟨⟨Z1027,Z6612,Z1027,Z1027⟩,(R u39 Z1984 39),Z3500,(R Z5526 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5745 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1032,Z6622,Z1032,Z1032⟩,(R (R u39 Z2001 39) u47 47),Z3527⟩,⟨⟨Z173,Z6080,Z173,Z173⟩,⟨Z1232,Z7835,Z1232,Z1232⟩,(R u113 Z2521 113),Z3861⟩,⟨⟨Z385,Z6250,Z385,Z385⟩,(R (R Z1437 u20 20) u60 60),Z2787,(R Z4350 u112 112)⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z6472,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,(R Z1658 u80 80),(R u124 (R u108 Z3098 108) 124),(R Z5027 u76 76)⟩⟩,⟨⟨⟨Z35,Z5960,Z35,Z35⟩,⟨Z1107,Z6678,Z1107,Z1107⟩,Z2155,Z3591⟩,⟨⟨Z262,Z6120,Z262,Z262⟩,Z1309,(R u113 Z2556 113),(R Z3974 u76 76)⟩,⟨⟨Z460,Z6286,Z460,Z460⟩,(R u93 Z1489 93),(R u56 Z2847 56),(R (R Z4752 u20 20) u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6504,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u100 Z1845 100),Z3208,(R (R Z5133 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6000,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z6798,Z1140,Z1140⟩,(R u109 Z2326 109),Z3651⟩,⟨⟨Z300,Z6156,Z300,Z300⟩,Z1353,(R u113 Z2605 113),(R Z4064 u76 76)⟩,⟨⟨(R u15 Z518 15),Z6390,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u29 Z1508 29),(R u124 Z2976 124),Z4804⟩,⟨⟨Z936,Z6550,Z936,Z936⟩,(R u108 (R u100 Z1862 100) 108),Z3318,(R Z5343 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6038,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,Z7531,Z1181,Z1181⟩,(R u49 Z2494 49),Z3762⟩,⟨⟨(R u16 Z358 16),Z6210,(R u16 Z358 16),(R u16 Z358 16)⟩,Z1388,Z2734,(R Z4257 u20 20)⟩,⟨⟨(R u16 Z571 16),Z6436,(R u16 Z571 16),(R u16 Z571 16)⟩,(R u29 Z1568 29),(R u124 Z3082 124),(R (R (R Z4945 u20 20) u76 76) u106 106)⟩,⟨⟨Z1016,Z6586,Z1016,Z1016⟩,Z1948,Z3410,Z5441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,Z6654,Z1038,Z1038⟩,(R u56 (R u39 Z2038 39) 56),Z3538⟩,⟨⟨(R u100 Z180 100),Z6088,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1239,(R u49 Z2525 49),Z3874⟩,⟨⟨Z395,Z6258,Z395,Z395⟩,(R u124 Z1443 124),(R u39 Z2803 39),Z4386⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z6480,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,(R u113 (R u65 Z1701 65) 113),(R u45 (R u29 Z3124 29) 45),(R (R Z5073 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5974,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,Z6684,Z1114,Z1114⟩,Z2204,Z3613⟩,⟨⟨Z269,Z6128,Z269,Z269⟩,Z1319,(R u49 Z2576 49),Z3992⟩,⟨⟨Z472,Z6350,Z472,Z472⟩,(R u93 Z1493 93),(R u56 Z2856 56),(R Z4759 u78 78)⟩,⟨⟨(R Z907 u20 20),Z6516,(R Z907 u20 20),(R Z907 u20 20)⟩,(R u108 (R u100 Z1849 100) 108),(R (R Z3235 u47 47) u64 64),(R (R Z5160 u78 78) u112 112)⟩⟩,⟨⟨⟨Z88,Z6012,Z88,Z88⟩,⟨Z1146,Z7029,Z1146,Z1146⟩,(R u45 Z2332 45),Z3688⟩,⟨⟨Z332,Z6178,Z332,Z332⟩,Z1357,(R u113 Z2615 113),(R (R Z4126 u20 20) u78 78)⟩,⟨⟨Z528,Z6408,Z528,Z528⟩,(R u93 Z1528 93),(R Z2997 u106 106),(R (R Z4906 u76 76) u78 78)⟩,⟨⟨(R Z960 u20 20),Z6558,(R Z960 u20 20),(R Z960 u20 20)⟩,(R u45 (R u39 Z1873 39) 45),Z3326,(R Z5361 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6052,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1195,Z7543,Z1195,Z1195⟩,(R u113 Z2506 113),Z3793⟩,⟨⟨Z363,Z6218,Z363,Z363⟩,Z1396,(R u56 Z2746 56),(R Z4272 u20 20)⟩,⟨⟨Z579,Z6444,Z579,Z579⟩,(R u93 Z1583 93),(R u124 (R u108 Z3086 108) 124),(R Z4957 u76 76)⟩,⟨⟨Z1020,Z6594,Z1020,Z1020⟩,Z1969,Z3465,(R Z5476 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5915,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,Z6662,Z1042,Z1042⟩,(R u100 Z2069 100),Z3547⟩,⟨⟨Z194,Z6096,Z194,Z194⟩,(R Z1250 u120 120),(R u49 Z2530 49),Z3879⟩,⟨⟨Z402,Z6270,Z402,Z402⟩,(R u124 Z1452 124),(R (R Z2836 u103 103) u120 120),(R Z4534 u112 112)⟩,⟨⟨(R u16 Z794 16),Z6488,(R u16 Z794 16),(R u16 Z794 16)⟩,(R Z1735 u36 36),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5083 u20 20) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5984,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,Z6694,Z1128,Z1128⟩,(R (R u45 (R Z2312 u13 13) 45) u47 47),Z3633⟩,⟨⟨Z289,Z6136,Z289,Z289⟩,Z1327,(R u49 Z2587 49),Z4014⟩,⟨⟨Z485,Z6366,Z485,Z485⟩,(R u93 Z1497 93),Z2916,(R Z4784 u20 20)⟩,⟨⟨Z923,Z6528,Z923,Z923⟩,(R u108 (R u100 Z1853 100) 108),Z3260,(R (R Z5186 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6020,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1158,Z7285,Z1158,Z1158⟩,(R u45 Z2337 45),Z3733⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z6188,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1362,Z2628,(R Z4134 u78 78)⟩,⟨⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z6416,(R (R (R Z560 u76 76) u79 79) u107 107),(R (R (R Z560 u76 76) u79 79) u107 107)⟩,(R u93 Z1535 93),Z3018,(R (R Z4910 u76 76) u78 78)⟩,⟨⟨Z971,(R Z6566 u64 64),Z971,Z971⟩,Z1930,Z3351,(R Z5388 u20 20)⟩⟩,⟨⟨⟨Z139,Z6060,Z139,Z139⟩,⟨(R u56 Z1205 56),Z7559,(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u113 Z2511 113),Z3800⟩,⟨⟨(R u16 Z367 16),Z6226,(R u16 Z367 16),(R u16 Z367 16)⟩,Z1409,Z2754,(R (R Z4288 u20 20) u106 106)⟩,⟨⟨(R u16 Z682 16),Z6452,(R u16 Z682 16),(R u16 Z682 16)⟩,(R u16 Z1618 16),(R u124 (R u108 Z3090 108) 124),(R (R Z4986 u76 76) u112 112)⟩,⟨⟨Z1024,Z6606,Z1024,Z1024⟩,Z1975,Z3495,(R Z5502 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5947,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),(R Z6670 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2144,Z3575⟩,⟨⟨(R u65 Z226 65),Z6104,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1254,(R u113 Z2552 113),Z3883⟩,⟨⟨(R u1 Z408 1),Z6278,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1484 93),(R u56 Z2841 56),(R (R Z4735 u20 20) u76 76)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6496,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1765,(R Z3182 u64 64),(R Z5093 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5992,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1135,Z6704,Z1135,Z1135⟩,(R u109 Z2321 109),Z3642⟩,⟨⟨Z296,Z6148,Z296,Z296⟩,Z1344,(R u49 Z2591 49),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z6372,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,(R u29 Z1502 29),Z2946,(R (R Z4794 u20 20) u112 112)⟩,⟨⟨Z931,Z6538,Z931,Z931⟩,(R u100 Z1857 100),(R u124 Z3297 124),(R (R Z5322 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6028 u64 64),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1172,Z7493,Z1172,Z1172⟩,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3739⟩,⟨⟨Z354,Z6198,Z354,Z354⟩,Z1369,(R u124 (R u100 Z2674 100) 124),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z6428,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,(R u29 Z1564 29),(R Z3051 u107 107),(R (R Z4920 u76 76) u78 78)⟩,⟨⟨Z984,Z6578,Z984,Z984⟩,Z1939,Z3357,(R (R Z5410 u20 20) u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z6068,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u56 Z1217 56),Z7725,(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u113 Z2516 113),Z3837⟩,⟨⟨Z372,Z6242,Z372,Z372⟩,Z1413,(R Z2783 u120 120),Z4326⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z6460,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,(R Z1653 u80 80),(R u124 (R u108 Z3094 108) 124),(R (R Z5006 u76 76) u107 107)⟩,⟨⟨Z1028,Z6614,Z1028,Z1028⟩,(R u39 Z1987 39),Z3501,Z5531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5845 u106 106) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1034,Z6624,Z1034,Z1034⟩,Z2030,Z3528⟩,⟨⟨(R u100 Z174 100),Z6082,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1233,Z7844,Z1233,Z1233⟩,Z2522,Z3866⟩,⟨⟨Z386,Z6252,Z386,Z386⟩,(R (R Z1438 u20 20) u60 60),(R u56 (R u39 Z2795 39) 56),(R Z4352 u112 112)⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z6474,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,(R u49 (R u1 Z1669 1) 49),Z3105,(R (R (R Z5042 u76 76) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5962,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,Z6680,Z1108,Z1108⟩,Z2156,Z3594⟩,⟨⟨Z265,Z6122,Z265,Z265⟩,Z1311,(R u113 Z2557 113),(R Z3986 u20 20)⟩,⟨⟨Z466,Z6288,Z466,Z466⟩,(R u93 Z1490 93),(R u56 Z2850 56),(R Z4753 u78 78)⟩,⟨⟨Z883,Z6510,Z883,Z883⟩,(R u108 (R u100 Z1846 100) 108),Z3209,(R (R Z5143 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6006,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1142,Z6809,Z1142,Z1142⟩,(R u109 Z2328 109),Z3675⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z6164,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1354,(R u113 Z2612 113),(R Z4080 u76 76)⟩,⟨⟨Z522,(R Z6398 u64 64),Z522,Z522⟩,(R u29 Z1509 29),Z2979,Z4817⟩,⟨⟨(R Z957 u20 20),Z6552,(R Z957 u20 20),(R Z957 u20 20)⟩,(R u100 Z1863 100),Z3319,(R (R Z5345 u20 20) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6040,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1182,Z7540,Z1182,Z1182⟩,(R u49 Z2496 49),Z3763⟩,⟨⟨Z359,Z6212,Z359,Z359⟩,Z1391,(R u56 Z2736 56),(R Z4258 u20 20)⟩,⟨⟨Z573,Z6438,Z573,Z573⟩,(R u29 (R u15 Z1569 15) 29),(R u124 Z3083 124),(R (R (R Z4946 u20 20) u76 76) u107 107)⟩,⟨⟨Z1017,Z6588,Z1017,Z1017⟩,Z1962,Z3413,Z5443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1039,Z6656,Z1039,Z1039⟩,(R u56 (R u39 Z2040 39) 56),Z3540⟩,⟨⟨(R u100 Z183 100),Z6090,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1241,(R u49 Z2526 49),Z3875⟩,⟨⟨Z398,Z6260,Z398,Z398⟩,Z1444,(R u39 Z2807 39),Z4388⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z6482,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,(R u113 (R u65 Z1704 65) 113),(R u45 (R u29 Z3125 29) 45),(R (R Z5074 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5978,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1116,(R Z6688 u64 64),Z1116,Z1116⟩,Z2209,Z3615⟩,⟨⟨Z270,Z6130,Z270,Z270⟩,Z1321,(R u49 Z2577 49),Z3994⟩,⟨⟨Z475,Z6354,Z475,Z475⟩,(R u93 Z1494 93),(R u56 Z2859 56),(R (R Z4761 u78 78) u106 106)⟩,⟨⟨Z920,Z6518,Z920,Z920⟩,(R u100 Z1850 100),(R Z3237 u47 47),(R (R (R Z5173 u78 78) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6014,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,Z7087,Z1148,Z1148⟩,(R u45 Z2333 45),Z3707⟩,⟨⟨(R Z347 u79 79),Z6182,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1358,(R u113 Z2616 113),(R (R Z4128 u20 20) u78 78)⟩,⟨⟨(R u15 Z531 15),Z6410,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u93 Z1530 93),Z2999,(R (R Z4907 u76 76) u78 78)⟩,⟨⟨Z967,Z6560,Z967,Z967⟩,(R u45 (R u39 Z1886 39) 45),Z3328,(R (R Z5368 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6054,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1196,Z7544,Z1196,Z1196⟩,(R u113 Z2507 113),Z3794⟩,⟨⟨(R u16 Z364 16),Z6220,(R u16 Z364 16),(R u16 Z364 16)⟩,Z1406,(R u56 Z2748 56),(R Z4277 u20 20)⟩,⟨⟨(R u16 Z582 16),(R Z6446 u64 64),(R u16 Z582 16),(R u16 Z582 16)⟩,(R u93 Z1590 93),(R u124 Z3087 124),(R (R Z4961 u76 76) u112 112)⟩,⟨⟨Z1021,Z6596,Z1021,Z1021⟩,Z1971,Z3488,Z5479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5923,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z6664,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R (R Z2080 u103 103) u112 112) u120 120),Z3550⟩,⟨⟨(R u1 Z195 1),(R Z6098 u64 64),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1251 u120 120),(R u49 Z2531 49),Z3880⟩,⟨⟨(R Z403 u80 80),Z6272,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u124 Z1457 124),(R (R Z2837 u103 103) u120 120),(R Z4536 u112 112)⟩,⟨⟨(R u16 Z795 16),(R Z6490 u64 64),(R u16 Z795 16),(R u16 Z795 16)⟩,(R Z1736 u36 36),(R u109 (R u93 Z3151 93) 109),(R (R Z5087 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5986,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1132,Z6696,Z1132,Z1132⟩,(R u109 Z2316 109),Z3635⟩,⟨⟨Z292,Z6138,Z292,Z292⟩,Z1328,(R u49 Z2588 49),Z4016⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z6368,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,(R u93 Z1498 93),(R u113 Z2921 113),(R Z4785 u20 20)⟩,⟨⟨Z924,(R Z6532 u64 64),Z924,Z924⟩,(R u100 Z1854 100),Z3263,(R Z5314 u20 20)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6022,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1160,Z7312,Z1160,Z1160⟩,(R u45 Z2338 45),Z3735⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z6192,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1364,(R (R (R Z2652 u20 20) u36 36) u60 60),(R Z4136 u78 78)⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u107 107),Z6418,(R (R (R Z561 u76 76) u79 79) u107 107),(R (R (R Z561 u76 76) u79 79) u107 107)⟩,Z1553,(R Z3021 u60 60),(R (R Z4912 u76 76) u78 78)⟩,⟨⟨Z972,(R Z6568 u64 64),Z972,Z972⟩,Z1931,Z3352,(R Z5389 u20 20)⟩⟩,⟨⟨⟨Z141,Z6062,Z141,Z141⟩,⟨(R u56 Z1210 56),Z7599,(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u113 Z2513 113),Z3823⟩,⟨⟨Z369,Z6228,Z369,Z369⟩,Z1410,Z2780,(R Z4312 u20 20)⟩,⟨⟨Z688,Z6454,Z688,Z688⟩,(R u16 Z1623 16),(R u124 Z3091 124),(R Z4991 u76 76)⟩,⟨⟨Z1025,Z6608,Z1025,Z1025⟩,(R u39 Z1978 39),Z3496,Z5508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5954,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1091,(R Z6672 u64 64),Z1091,Z1091⟩,Z2145,Z3581⟩,⟨⟨Z247,Z6106,Z247,Z247⟩,(R u29 Z1255 29),(R u113 Z2553 113),Z3884⟩,⟨⟨(R u1 Z415 1),Z6280,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u93 Z1485 93),(R u56 Z2843 56),(R Z4737 u76 76)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6498,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u39 Z1783 39),Z3195,(R (R Z5097 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5994,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1137,(R Z6712 u64 64),Z1137,Z1137⟩,(R u109 Z2323 109),Z3644⟩,⟨⟨(R Z297 u78 78),Z6150,(R Z297 u78 78),(R Z297 u78 78)⟩,Z1347,(R u113 Z2602 113),(R (R Z4058 u20 20) u76 76)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z6378,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,(R u29 Z1504 29),Z2965,Z4799⟩,⟨⟨Z932,Z6540,Z932,Z932⟩,(R u108 (R u100 Z1858 100) 108),(R u124 Z3303 124),(R Z5325 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6030,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1175,Z7504,Z1175,Z1175⟩,(R u49 Z2490 49),Z3741⟩,⟨⟨(R u16 Z355 16),Z6200,(R u16 Z355 16),(R u16 Z355 16)⟩,Z1370,(R u49 Z2682 49),(R Z4253 u20 20)⟩,⟨⟨(R u16 Z566 16),Z6430,(R u16 Z566 16),(R u16 Z566 16)⟩,(R u29 (R u15 Z1565 15) 29),(R u124 Z3079 124),(R (R Z4940 u20 20) u76 76)⟩,⟨⟨Z985,Z6580,Z985,Z985⟩,Z1940,Z3359,Z5419⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z6070,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1222 u20 20),Z7761,(R Z1222 u20 20),(R Z1222 u20 20)⟩,(R u113 Z2517 113),Z3848⟩,⟨⟨Z380,Z6244,Z380,Z380⟩,Z1416,(R Z2784 u120 120),Z4328⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z6462,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,(R Z1655 u80 80),(R u124 (R u108 Z3095 108) 124),(R (R Z5007 u76 76) u112 112)⟩,⟨⟨Z1029,Z6616,Z1029,Z1029⟩,(R u39 Z1989 39),Z3503,(R Z5537 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5846 u106 106) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1036,(R Z6626 u64 64),Z1036,Z1036⟩,(R u56 (R u39 Z2033 39) 56),Z3531⟩,⟨⟨(R u100 Z177 100),Z6084,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1235,Z7846,Z1235,Z1235⟩,(R u49 Z2523 49),Z3868⟩,⟨⟨Z389,Z6254,Z389,Z389⟩,(R (R Z1439 u20 20) u60 60),(R u56 Z2796 56),Z4362⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z6476,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,(R u49 (R u1 Z1675 1) 49),(R u45 (R u29 Z3115 29) 45),(R (R Z5049 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5966,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1111,Z6682,Z1111,Z1111⟩,(R Z2158 u44 44),Z3595⟩,⟨⟨Z267,Z6124,Z267,Z267⟩,Z1315,(R u113 Z2558 113),(R Z3988 u20 20)⟩,⟨⟨Z469,(R Z6290 u64 64),Z469,Z469⟩,(R u93 Z1491 93),(R u56 Z2852 56),(R Z4754 u78 78)⟩,⟨⟨(R Z904 u20 20),Z6512,(R Z904 u20 20),(R Z904 u20 20)⟩,(R u100 Z1847 100),(R (R Z3232 u47 47) u64 64),(R Z5146 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6008,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1143,Z6876,Z1143,Z1143⟩,(R u45 Z2330 45),Z3682⟩,⟨⟨(R u39 Z310 39),(R Z6168 u64 64),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1355,(R u113 Z2613 113),(R Z4088 u76 76)⟩,⟨⟨(R u15 Z524 15),Z6402,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u29 Z1510 29),(R u124 Z2985 124),Z4840⟩,⟨⟨(R Z958 u20 20),Z6554,(R Z958 u20 20),(R Z958 u20 20)⟩,(R u108 (R u100 Z1864 100) 108),Z3320,(R Z5354 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6046,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1184,Z7541,Z1184,Z1184⟩,(R u49 Z2497 49),Z3765⟩,⟨⟨Z360,Z6214,Z360,Z360⟩,Z1394,Z2742,(R Z4261 u20 20)⟩,⟨⟨(R u16 Z576 16),Z6440,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u93 Z1580 93),(R u124 (R u108 Z3084 108) 124),(R (R (R Z4947 u20 20) u76 76) u112 112)⟩,⟨⟨Z1018,Z6590,Z1018,Z1018⟩,Z1963,Z3427,(R Z5459 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5899,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1040,Z6658,Z1040,Z1040⟩,(R u56 Z2044 56),Z3542⟩,⟨⟨(R u100 Z186 100),Z6092,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1244,(R u49 Z2528 49),Z3876⟩,⟨⟨(R Z400 u80 80),Z6262,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u124 Z1446 124),(R (R Z2834 u103 103) u120 120),Z4420⟩,⟨⟨(R u16 Z790 16),Z6484,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1712,(R u109 (R u93 Z3141 93) 109),(R (R Z5077 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5980,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1117,Z6690,Z1117,Z1117⟩,(R (R Z2211 u44 44) u47 47),Z3620⟩,⟨⟨Z285,Z6132,Z285,Z285⟩,Z1322,(R u49 Z2578 49),Z3996⟩,⟨⟨Z478,Z6358,Z478,Z478⟩,(R u93 Z1495 93),(R (R u56 Z2864 56) u64 64),(R (R Z4763 u78 78) u112 112)⟩,⟨⟨Z921,Z6520,Z921,Z921⟩,(R u100 Z1851 100),Z3242,(R (R (R Z5178 u78 78) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6016,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1154,Z7165,Z1154,Z1154⟩,(R u45 Z2334 45),Z3708⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z6184,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1359,(R u113 Z2617 113),(R Z4130 u78 78)⟩,⟨⟨Z536,Z6412,Z536,Z536⟩,(R u93 Z1531 93),Z3012,(R (R Z4908 u76 76) u78 78)⟩,⟨⟨Z968,Z6562,Z968,Z968⟩,Z1924,Z3335,(R (R Z5383 u20 20) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6056,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1198,(R Z7545 u64 64),Z1198,Z1198⟩,(R u113 Z2509 113),Z3797⟩,⟨⟨Z365,Z6222,Z365,Z365⟩,Z1407,(R u56 Z2749 56),(R Z4278 u20 20)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6448 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1592 93),(R u124 (R u108 Z3088 108) 124),(R Z4968 u76 76)⟩,⟨⟨Z1022,(R Z6598 u64 64),Z1022,Z1022⟩,Z1972,Z3489,(R (R Z5489 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5935,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1056 29),Z6666,(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u45 Z2084 45),Z3566⟩,⟨⟨(R u1 Z206 1),(R Z6100 u64 64),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1252 u120 120),(R u49 Z2532 49),Z3881⟩,⟨⟨(R Z404 u80 80),Z6274,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u29 Z1469 29),(R (R Z2838 u103 103) u120 120),(R Z4604 u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6492 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u100 Z1751 100),(R Z3179 u64 64),(R Z5089 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5988,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,(R Z6698 u64 64),Z1133,Z1133⟩,(R u109 Z2317 109),Z3639⟩,⟨⟨(R Z294 u78 78),Z6140,(R Z294 u78 78),(R Z294 u78 78)⟩,Z1335,(R u49 Z2589 49),Z4048⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z6370,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,(R u93 Z1499 93),(R u113 Z2933 113),(R Z4787 u20 20)⟩,⟨⟨Z925,Z6534,Z925,Z925⟩,(R u108 (R u100 Z1855 100) 108),(R u124 Z3291 124),(R Z5318 u20 20)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6024,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1165,Z7323,Z1165,Z1165⟩,(R u45 Z2339 45),Z3737⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z6194,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1367,(R u124 (R u100 Z2662 100) 124),(R Z4148 u78 78)⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z6420,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,(R u29 (R u15 Z1556 15) 29),(R u124 Z3026 124),(R (R (R Z4916 u76 76) u78 78) u112 112)⟩,⟨⟨Z979,Z6570,Z979,Z979⟩,Z1936,Z3353,(R (R Z5401 u20 20) u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6064,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u56 Z1211 56),Z7625,(R u56 Z1211 56),(R u56 Z1211 56)⟩,(R u113 Z2514 113),Z3826⟩,⟨⟨(R u16 Z370 16),(R Z6232 u64 64),(R u16 Z370 16),(R u16 Z370 16)⟩,Z1411,(R Z2781 u120 120),Z4314⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z6456,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,(R Z1628 u64 64),(R u124 (R u108 Z3092 108) 124),(R (R Z4997 u76 76) u112 112)⟩,⟨⟨Z1026,Z6610,Z1026,Z1026⟩,(R u39 Z1983 39),Z3498,Z5523⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5956,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z6674,Z1095,Z1095⟩,Z2146,Z3585⟩,⟨⟨Z255,Z6114,Z255,Z255⟩,(R u93 Z1281 93),(R u113 Z2554 113),Z3885⟩,⟨⟨(R Z429 u13 13),Z6282,(R Z429 u13 13),(R Z429 u13 13)⟩,(R u93 Z1487 93),(R u56 Z2844 56),(R Z4742 u76 76)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6500,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1789 u36 36),Z3206,(R (R Z5110 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5996,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,Z6766,Z1138,Z1138⟩,(R u109 Z2324 109),Z3647⟩,⟨⟨(R Z298 u78 78),Z6152,(R Z298 u78 78),(R Z298 u78 78)⟩,Z1348,(R u113 Z2603 113),(R (R Z4060 u20 20) u76 76)⟩,⟨⟨Z512,Z6382,Z512,Z512⟩,(R u29 Z1505 29),(R Z2970 u60 60),Z4800⟩,⟨⟨Z933,Z6546,Z933,Z933⟩,(R u108 (R u100 Z1859 100) 108),(R (R Z3314 u112 112) u120 120),(R Z5331 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6032,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1179,Z7514,Z1179,Z1179⟩,(R u49 Z2492 49),Z3756⟩,⟨⟨Z356,Z6202,Z356,Z356⟩,Z1380,(R u113 Z2708 113),(R Z4254 u20 20)⟩,⟨⟨Z567,Z6432,Z567,Z567⟩,(R u29 Z1566 29),(R u124 Z3080 124),(R (R Z4941 u20 20) u76 76)⟩,⟨⟨Z986,Z6582,Z986,Z986⟩,Z1941,Z3373,Z5434⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z6072,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1228,Z7789,Z1228,Z1228⟩,(R u113 Z2518 113),Z3854⟩,⟨⟨Z382,Z6246,Z382,Z382⟩,(R Z1434 u20 20),Z2785,Z4334⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z6464,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,(R Z1656 u80 80),(R u124 Z3096 124),(R Z5011 u76 76)⟩,⟨⟨Z1030,Z6618,Z1030,Z1030⟩,(R u39 Z1990 39),Z3505,(R Z5603 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22978 ok22978)
