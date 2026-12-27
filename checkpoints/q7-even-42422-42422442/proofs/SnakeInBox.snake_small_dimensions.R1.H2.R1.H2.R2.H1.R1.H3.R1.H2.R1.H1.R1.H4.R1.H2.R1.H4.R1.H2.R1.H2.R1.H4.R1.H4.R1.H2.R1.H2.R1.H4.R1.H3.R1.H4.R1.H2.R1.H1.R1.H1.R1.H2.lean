import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s35367 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 1108015258624950299) (lf 57349)) (node (lf 101166882275492) (lf 963875884313002048) (lf 1107975676206120996) (lf 101166882275492)) (node (lf 97926681115941660810297348) (lf 774706002963824670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 1080987069562224716) (lf 7315693637) (lf 7315693637))) (node (node (lf 11208417415) (lf 3514795) (lf 8781623031379431981064) (lf 11208417415)) (node (lf 8781442908838841073806) (lf 138554572562556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 7379562415175108132908) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 792718755963994124) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10035389090457605734408) (lf 10939432976) (lf 6493920524759159963662) (lf 10035389090457605734408)) (node (lf 1499191) (lf 900819985864507408) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 1080976072432517166) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783975) (lf 1130534358286712852) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269899) (lf 131954482855966) (lf 8707836061681529323540) (lf 1269899)) (node (lf 2056363) (lf 810743593928343580) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 9371846809433940754486) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 1062946279485440048) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3522881) (lf 639585919246123016) (lf 1335431)) (node (lf 26941055082509) (lf 109956800512067) (lf 9076680886557006659632) (lf 26941055082509)) (node (lf 15503909063) (lf 819741999237611550) (lf 15503909063) (lf 15503909063)) (node (lf 843815) (lf 9372081014206750490710) (lf 843815) (lf 843815))) (node (node (lf 11476787339) (lf 3285391) (lf 666609716033650700) (lf 11476787339)) (node (lf 12953460911) (lf 5637373968) (lf 12953460911) (lf 12953460911)) (node (lf 1062970472097415308) (lf 1080976072298299436) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194343) (lf 1130537656284774412) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801187861) (lf 89620801110044) (lf 7969732108252646506510) (lf 46732801187861)) (node (lf 100617327796375) (lf 918844280247222288) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 9372080992216517935150) (lf 53332287348821) (lf 53332287348821)) (node (lf 16510779576) (lf 1062934734277804054) (lf 16510779576) (lf 16510779576))) (node (node (lf 1573022) (lf 131954482970668) (lf 7231916392896497319958) (lf 1573022)) (node (lf 12953559213) (lf 131953475354652) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 1144046258962284598) (lf 8523603999) (lf 8523603999)) (node (lf 3490065) (lf 1062950677531951160) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 675614716265152520) (lf 2483200005)) (node (lf 130303739076749) (lf 131955087138892) (lf 7969885260326791331908) (lf 130303739076749)) (node (lf 44535120437257) (lf 9371864810638310735902) (lf 44535120437257) (lf 44535120437257)) (node (lf 197918938923080) (lf 747682759421771784) (lf 197918938923080) (lf 197918938923080))) (node (node (lf 918828891447050372) (lf 3375485) (lf 7231862344203410636812) (lf 918828891447050372)) (node (lf 16308953267) (lf 1144001175226662928) (lf 16308953267) (lf 16308953267)) (node (lf 1513262256791060552) (lf 1144046258291195948) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507124990128) (lf 1130522263255973902) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 118208171532435) (lf 109964249595932) (lf 675621313334919188) (lf 118208171532435)) (node (lf 106115288719541) (lf 138546787287056) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 9298059832039456702516) (lf 761939) (lf 761939)) (node (lf 1139548161054703836) (lf 1130522264732368932) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414894044026257412) (lf 864790095440904244) (lf 9076861016248450646038) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 131954280759324) (lf 8523341855) (lf 8523341855)) (node (lf 15101305049) (lf 1135012667535818816) (lf 15101305049) (lf 15101305049)) (node (lf 3440927) (lf 1062957274601717828) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543577607) (lf 3408215) (lf 7969876220142187741192) (lf 1543577607)) (node (lf 61026049777679) (lf 1008923977362178134) (lf 9076861042636729712710) (lf 61026049777679)) (node (lf 118760746303624) (lf 6715425585324827770924) (lf 118760746303624) (lf 118760746303624)) (node (lf 68726792233005) (lf 972862740790706184) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671480967) (lf 86865915133968) (lf 7231952416195958210572) (lf 10671480967)) (node (lf 93091568025198314593222676) (lf 963865983540641808) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 1080963977804431406) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 828747553519894548) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3825377289) (lf 138551552344092) (lf 7231916391796985692180) (lf 3825377289)) (node (lf 1007679) (lf 86867055984668) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 1135039059573309492) (lf 1810587) (lf 1810587)) (node (lf 8523849793) (lf 1071947981182058534) (lf 8523849793) (lf 8523849793))) (node (node (lf 12282355879) (lf 963870381587324982) (lf 7231952429390097743908) (lf 12282355879)) (node (lf 12953559217) (lf 117653516222492) (lf 12953559217) (lf 12953559217)) (node (lf 1925351) (lf 1080981571735568456) (lf 1925351) (lf 1925351)) (node (lf 3375405) (lf 1130538759688732742) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 90119) (lf 3277113) (lf 1130537662861443182) (lf 90119)) (node (lf 101166882259080) (lf 131954280783936) (lf 9076770951952484466724) (lf 101166882259080)) (node (lf 918844288368394372) (lf 7379481342685233922078) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6778560549) (lf 9372081008709192351820) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140924423) (lf 3178857) (lf 5460875833932270125068) (lf 1140924423)) (node (lf 1450033) (lf 139654083887171) (lf 1450033) (lf 1450033)) (node (lf 100344827939107644646129676) (lf 1080969475228434476) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368016167116) (lf 882782497342185484) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10134659219) (lf 123156241842192) (lf 6124994650483552600078) (lf 10134659219)) (node (lf 31339772698647) (lf 1008906378532012048) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 1008901980485746734) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 1130493676490096662) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164998020038606860) (lf 1144001175226966046) (lf 6789140491931134230550) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 963865983540641820) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 9298077847537477845046) (lf 6241755165) (lf 6241755165)) (node (lf 3227913) (lf 1098975073886666779) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3227973) (lf 6493920521460625080328) (lf 1597579)) (node (lf 90671650296583557193433100) (lf 963880284506996808) (lf 9002983982254581809200) (lf 90671650296583557193433100)) (node (lf 44535120453701) (lf 7379562407478526738462) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 1144052859924365436) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143932939) (lf 3228021) (lf 9002677717688710758412) (lf 42333143932939)) (node (lf 16174686381) (lf 138546786828304) (lf 16174686381) (lf 16174686381)) (node (lf 14966907023) (lf 1008900880974118956) (lf 14966907023) (lf 14966907023)) (node (lf 17114718443) (lf 738668412469018638) (lf 17114718443) (lf 17114718443))) (node (node (lf 98966046916740) (lf 107213926793244) (lf 9076536752677232869390) (lf 98966046916740)) (node (lf 7010591510958326464662) (lf 131954817695760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 1080963978207084596) (lf 5973401673) (lf 5973401673)) (node (lf 2056315) (lf 1130538756467507222) (lf 2056315) (lf 2056315))) (node (node (lf 15033958558) (lf 1144008871808360492) (lf 828744800177422358) (lf 15033958558)) (node (lf 16980091053) (lf 900819985864507420) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 8265042170506912530496) (lf 15101321375) (lf 15101321375)) (node (lf 3408153) (lf 1098979474550980664) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 7231871349203642138632) (lf 10000343173)) (node (lf 8707655931444491223180) (lf 1144026466477916236) (lf 972885277557784644) (lf 8707655931444491223180)) (node (lf 5973352521) (lf 1134993975838146590) (lf 5973352521) (lf 5973352521)) (node (lf 7449976939) (lf 1130500272620437512) (lf 7449976939) (lf 7449976939))) (node (node (lf 25839664226311) (lf 3473789) (lf 8707601870102859120652) (lf 25839664226311)) (node (lf 31339638579237) (lf 900814488306286608) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396644407632368042000) (lf 7379508373079091216430) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7986913395) (lf 1130534357884059662) (lf 7986913395) (lf 7986913395))) (node (node (lf 819742003734659206) (lf 5637693468) (lf 6125057704176870785044) (lf 819742003734659206)) (node (lf 12953526455) (lf 1135024762163740688) (lf 12953526455) (lf 12953526455)) (node (lf 778323) (lf 1080976072835170356) (lf 778323) (lf 778323)) (node (lf 9335178535360133824700) (lf 792724804284579878) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12148056197) (lf 963869287243235380) (lf 7305658340891777351716) (lf 12148056197)) (node (lf 17114341567) (lf 109956800512028) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 9371909865326282195008) (lf 942181) (lf 942181)) (node (lf 3178789) (lf 1098986069003108379) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3277145) (lf 9076680864566774104072) (lf 2617368583)) (node (lf 91277957943850287122137102) (lf 1135024764781297750) (lf 9076861052532334362712) (lf 91277957943850287122137102)) (node (lf 5167996939) (lf 7896017206044386557996) (lf 5167996939) (lf 5167996939)) (node (lf 139104396091627) (lf 1071941932593037320) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 26939175854093) (lf 107213926793232) (lf 882782498147827724) (lf 26939175854093)) (node (lf 101716973625493) (lf 1144009971319816208) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974708232082422267924) (lf 7527136368864564609070) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549813) (lf 882790749048438804) (lf 16980549813) (lf 16980549813))) (node (node (lf 1261038683465875464) (lf 810737553727979550) (lf 9002803822876323872788) (lf 1261038683465875464)) (node (lf 1548467) (lf 783720896249823260) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 7527136373262611120182) (lf 1826971) (lf 1826971)) (node (lf 211114689265728) (lf 828759092217905179) (lf 211114689265728) (lf 211114689265728))) (node (node (lf 127005875364007) (lf 1135007172595253302) (lf 8781478931584518651940) (lf 127005875364007)) (node (lf 581699) (lf 139646433132572) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 9371954905720602493000) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 138004682096720) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 5460866824533992112136) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 1135014321366990912) (lf 882796791798988838) (lf 11611234443)) (node (lf 1630279) (lf 7379508364282998194206) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 131956428505172) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004101) (lf 3309929) (lf 639588118269378572) (lf 13490004101)) (node (lf 35737416605713) (lf 1144052856904466556) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960629957) (lf 900814489111822380) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 1130512367516958732) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161207443) (lf 16106676240) (lf 7969669057857863204878) (lf 14161207443)) (node (lf 65424633159703) (lf 900825483422728208) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 1080981569990737966) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310323383) (lf 828747553654112278) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10551960965571011592206) (lf 864785697394393132) (lf 7969732112650693017622) (lf 10551960965571011592206)) (node (lf 4094074925) (lf 1144009971319816220) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 1144014369366638646) (lf 16980353229) (lf 16980353229)) (node (lf 3195149) (lf 882806686598234139) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3162439) (lf 666607517010395144) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 1135017068199903304) (lf 882806687403638840) (lf 90673421238057828838834188)) (node (lf 48933703852103) (lf 7896107270340352737310) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 698136016694919176) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3228023) (lf 7231799293808627335180) (lf 42334217805837)) (node (lf 1466419) (lf 810734797835190288) (lf 1466419) (lf 1466419)) (node (lf 130855441318030) (lf 8265105209906579554348) (lf 130855441318030) (lf 130855441318030)) (node (lf 140203773452463) (lf 1130500273023090702) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3691175955) (lf 98960543219740) (lf 891790796914212878) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 963882476215304208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 7896071253637961613364) (lf 6510288969) (lf 6510288969)) (node (lf 2072827) (lf 828752501791981604) (lf 2072827) (lf 2072827))) (node (node (lf 1351843) (lf 918841538044854318) (lf 882787995705966614) (lf 1351843)) (node (lf 4362592303) (lf 1008906378532012060) (lf 4362592303) (lf 4362592303)) (node (lf 2089183) (lf 918839882737614912) (lf 2089183) (lf 2089183)) (node (lf 3375389) (lf 891820483057057819) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3293521) (lf 792708306576998408) (lf 11074117765)) (node (lf 1433647) (lf 16106815555) (lf 8707836088069808390212) (lf 1433647)) (node (lf 99135164195684672269221896) (lf 9298167906335885885470) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726059) (lf 882790748243132424) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448974183116652550) (lf 3383707) (lf 6494001588452941152268) (lf 9961448974183116652550)) (node (lf 64324987412517) (lf 1008900880973791248) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 1080962878292787246) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 1130485979774369812) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870386419851398) (lf 123156241842204) (lf 7305649324896429572116) (lf 963870386419851398)) (node (lf 1515701) (lf 1144037459110920208) (lf 1515701) (lf 1515701)) (node (lf 1007699) (lf 131953475616820) (lf 1007699) (lf 1007699)) (node (lf 115457101795695841518534718) (lf 882796796832153638) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526040113556504708) (lf 1144013272338382900) (lf 6789194542823244169252) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 1135017065582231580) (lf 12819226783) (lf 12819226783)) (node (lf 876611) (lf 918844280784126024) (lf 876611) (lf 876611)) (node (lf 3309861) (lf 138001997496390) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3473755) (lf 9002902895471056437256) (lf 4765048839)) (node (lf 131403519221927) (lf 1144031961552699459) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663115) (lf 9371756731943835041836) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 1107970729612066824) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44533509398543) (lf 100060054863888) (lf 972854491232206860) (lf 44533509398543)) (node (lf 134702859460757) (lf 918833285130780688) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254343) (lf 9298023799943902789678) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975162423) (lf 85222083919892) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1261056277933621256) (lf 864777994370547742) (lf 9002839851673342902292) (lf 1261056277933621256)) (node (lf 1564851) (lf 900814488306286620) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 9298023804341949300790) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 882802294390292528) (lf 3195139) (lf 3195139))) (node (node (lf 11208532105) (lf 900825483422752832) (lf 7969876235535350530084) (lf 11208532105)) (node (lf 1630403) (lf 131956428505116) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 963882476215369804) (lf 1990819) (lf 1990819)) (node (lf 3178801) (lf 1062968266563715099) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 7969624018563054534664) (lf 1335429)) (node (lf 8633859947400709554314) (lf 918844286085726280) (lf 7969822198936891752496) (lf 8633859947400709554314)) (node (lf 14430052551) (lf 9371756724247253647390) (lf 14430052551) (lf 14430052551)) (node (lf 1892455) (lf 1080987070233313366) (lf 1892455) (lf 1892455))) (node (node (lf 80396297311661228071944203) (lf 3244397) (lf 6493920523659648335884) (lf 80396297311661228071944203)) (node (lf 1369129474381414416) (lf 100059182235664) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 990904631520952460) (lf 9371846803936382615596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1648378493627318318) (lf 972862741059141644) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 5704425491) (lf 138551552344080) (lf 6789140487533087719438) (lf 5704425491)) (node (lf 93696104703966975552176150) (lf 1008911876090232848) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571222) (lf 9298167915131978907694) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896633) (lf 1130512368188047382) (lf 16577896633) (lf 16577896633))) (node (node (lf 12819095703) (lf 918841537910636588) (lf 6789149499130388987926) (lf 12819095703)) (node (lf 8389107757) (lf 918833285130780700) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 1080987068085829686) (lf 8523620447) (lf 8523620447)) (node (lf 3244303) (lf 1130512370469748792) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 6493929528659879837704) (lf 4630585349)) (node (lf 97318390243469) (lf 1144024269602144328) (lf 1062950674377605176) (lf 97318390243469)) (node (lf 48933166964745) (lf 918821191039942686) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 698140414741495816) (lf 15503777959) (lf 15503777959))) (node (node (lf 94567463469188) (lf 3342711) (lf 8707538819708075819020) (lf 94567463469188)) (node (lf 12282405043) (lf 86867055984656) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 1080987067414741036) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107185) (lf 1130511268139532302) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838921751) (lf 105557613084700) (lf 6124994653782087483412) (lf 5838921751)) (node (lf 3825655861) (lf 1144026463994478608) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 7527172400960118521908) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 1130512369127571492) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1135002771931029550) (lf 972859988790345750) (lf 1351717)) (node (lf 4228309023) (lf 900825483422728220) (lf 4228309023) (lf 4228309023)) (node (lf 6510338137) (lf 9371864829330008408128) (lf 6510338137) (lf 6510338137)) (node (lf 3490077) (lf 138001863278660) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3473749) (lf 828737103596027912) (lf 13221798021)) (node (lf 61026184060967) (lf 138551552344148) (lf 1062958370958999622) (lf 61026184060967)) (node (lf 119310502109321) (lf 7895990184446622285868) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 1130512367248523272) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911371) (lf 3244417) (lf 792710505600253964) (lf 96217938911371)) (node (lf 64324987297813) (lf 810743593928343568) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 7379517380278345973806) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415253) (lf 1130494775867523092) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5972877333) (lf 16106676252) (lf 7231871355800711905300) (lf 5972877333)) (node (lf 499755) (lf 774706000279355420) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 9298122882434240004148) (lf 1827037) (lf 1827037)) (node (lf 1148555360443547838) (lf 137999850012710) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10847144912193109418018) (lf 864791188510081078) (lf 7969786163542802956324) (lf 10847144912193109418018)) (node (lf 4362543153) (lf 1008918473160097820) (lf 4362543153) (lf 4362543153)) (node (lf 1925349) (lf 9371864833728054919240) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 1062958374113345606) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 1071931485487497224) (lf 13355786375)) (node (lf 105015105872015) (lf 131956428505155) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162629) (lf 8264961094718503436332) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 666609718919331852) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44533509398537) (lf 109962102112272) (lf 1107962482066587660) (lf 44533509398537)) (node (lf 9002857885867424759956) (lf 131953475354640) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 1080973873409228846) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798700558169410289718) (lf 1130522263658627092) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 221203) (lf 963857187447791646) (lf 9076680871163843870740) (lf 221203)) (node (lf 1466539) (lf 1008900880973791260) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 7896107283534492270646) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 96767425773616) (lf 3326211) (lf 3326211))) (node (node (lf 12416589989) (lf 918841539252813888) (lf 972867685371740196) (lf 12416589989)) (node (lf 46734412161093) (lf 139654083887132) (lf 46734412161093) (lf 46734412161093)) (node (lf 958565) (lf 1144026463994544204) (lf 958565) (lf 958565)) (node (lf 3391797) (lf 1130538760896692312) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 1108015261108060268) (lf 90117)) (node (lf 96768164659336) (lf 963875879145463872) (lf 8707836070477622345764) (lf 96768164659336)) (node (lf 97926681115943859833552900) (lf 7895981169550786134046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 9298167931624653324364) (lf 7315693605) (lf 7315693605))) (node (node (lf 13355901063) (lf 3539297) (lf 9002983960264349253640) (lf 13355901063)) (node (lf 8781505959783715651726) (lf 138554572243011) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 7527136367765052981292) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 1130500272888872972) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 5637693456) (lf 666610815545278478) (lf 1204243)) (node (lf 31339772796967) (lf 918834384642424848) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 9298077843139431333934) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 1130537656821645332) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478020865789331144716) (lf 1134996726899245086) (lf 9076861015148939018260) (lf 10478020865789331144716)) (node (lf 2056347) (lf 819750793317302300) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 918834385179476022) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 1130533260654116912) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 3547567) (lf 5534689829625983565832) (lf 1597575)) (node (lf 59926672416805) (lf 109964249694280) (lf 891809488611885104) (lf 59926672416805)) (node (lf 15503777927) (lf 1080963976730689566) (lf 15503777927) (lf 15503777927)) (node (lf 7986864231) (lf 1135039062526099552) (lf 7986864231) (lf 7986864231))) (node (node (lf 7453250302387237781643) (lf 3342703) (lf 7969660049559096819724) (lf 7453250302387237781643)) (node (lf 16174686383) (lf 117653515763728) (lf 16174686383) (lf 16174686383)) (node (lf 16040681671) (lf 9298077842039919706156) (lf 16040681671) (lf 16040681671)) (node (lf 17114734831) (lf 1130485979371716622) (lf 17114734831) (lf 17114734831))) (node (node (lf 98966046916740) (lf 86865915133980) (lf 8707601871202370748430) (lf 98966046916740)) (node (lf 135801968418967) (lf 109956800512016) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106603593) (lf 7084369478396991160372) (lf 48934106603593) (lf 48934106603593)) (node (lf 135256306548920) (lf 1130533258909286422) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1835166) (lf 1135001675037114412) (lf 7969786155846221561878) (lf 1835166)) (node (lf 16980123837) (lf 1135006070465789980) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 7527172407557188288576) (lf 15101321431) (lf 15101321431)) (node (lf 3522833) (lf 1130533261190987832) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 7969669054559328321544) (lf 4630683653)) (node (lf 130304812884109) (lf 1135019267223158860) (lf 8707755023276515573828) (lf 130304812884109)) (node (lf 5973286981) (lf 963857187447930910) (lf 5973286981) (lf 5973286981)) (node (lf 197918938923080) (lf 1130494775062216712) (lf 197918938923080) (lf 197918938923080))) (node (node (lf 112161729912964) (lf 3391869) (lf 7305649320498383061004) (lf 112161729912964)) (node (lf 16308920467) (lf 810742494416699408) (lf 16308920467) (lf 16308920467)) (node (lf 1513254010118275088) (lf 9372080991117006307372) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16175186096) (lf 1062934733740933134) (lf 16175186096) (lf 16175186096))) (node (node (lf 100615985488007) (lf 112155286855708) (lf 7969669061156398088212) (lf 100615985488007)) (node (lf 12416639157) (lf 139646433132560) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 9371846808334429126708) (lf 761931) (lf 761931)) (node (lf 1139548161054703804) (lf 1062939682415673380) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12148121765) (lf 900818892459933748) (lf 6494001601647080685604) (lf 12148121765)) (node (lf 12953575607) (lf 1135012667535654940) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095064) (lf 1144019866924777536) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473695) (lf 1130533261996294212) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 8707745983091911983112) (lf 2617319431)) (node (lf 91276186993368266130636814) (lf 131955757965398) (lf 1062968266563715152) (lf 91276186993368266130636814)) (node (lf 118760746287240) (lf 7379508371979579588652) (lf 118760746287240) (lf 118760746287240)) (node (lf 13429788191944845590604) (lf 1130522262853320712) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11745353871) (lf 107212987154448) (lf 828739302619283468) (lf 11745353871)) (node (lf 101716973740181) (lf 1008901980485435408) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 9297978763947629002798) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549875) (lf 828743703551475732) (lf 16980549875) (lf 16980549875))) (node (node (lf 5972860937) (lf 139648916504604) (lf 7305703368091958116372) (lf 5972860937)) (node (lf 417835) (lf 963857187447488540) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 1144046258828066868) (lf 1827027) (lf 1827027)) (node (lf 8523620417) (lf 1130534359494672422) (lf 8523620417) (lf 8523620417))) (node (node (lf 15503581351) (lf 131953610481718) (lf 7305739405685070168100) (lf 15503581351)) (node (lf 12953526449) (lf 123151745450012) (lf 12953526449) (lf 12953526449)) (node (lf 1990887) (lf 9298122893429356281928) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 129752774836304) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548871) (lf 3359035) (lf 1130538762373087342) (lf 548871)) (node (lf 1400875) (lf 131954483134528) (lf 9076861023945032040484) (lf 1400875)) (node (lf 8412634141899923931268) (lf 783713202218582046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 131955757334612) (lf 16443613413) (lf 16443613413))) (node (node (lf 4899086345) (lf 3211625) (lf 6051171644292049518604) (lf 4899086345)) (node (lf 35737416622125) (lf 139654084452478) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114897932) (lf 9298023798844391161900) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167084) (lf 882790748511567884) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013707411) (lf 123151745310736) (lf 6789077437138304417806) (lf 12013707411)) (node (lf 65424767508519) (lf 131953609588752) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 131953072963630) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 1130494776001740822) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663780156267462668) (lf 1144021518340046878) (lf 7231862349700968775702) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 1008901980485435420) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 9371864823832450269238) (lf 8389369885) (lf 8389369885)) (node (lf 3293449) (lf 1098975076504469552) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3260741) (lf 6789068426640514777096) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 131954818441288) (lf 9076770958549554233392) (lf 90673421238059478307651620)) (node (lf 48933166964805) (lf 864777995511398430) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 137999849668635) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957921293) (lf 3277173) (lf 9076464693983683182604) (lf 24740957921293)) (node (lf 132504104607917) (lf 139646432673808) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040648847) (lf 131952938745900) (lf 16040648847) (lf 16040648847)) (node (lf 140203773485231) (lf 747682759824424974) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12080816260) (lf 95662008287260) (lf 792711605111881742) (lf 12080816260)) (node (lf 9076653869361651925158) (lf 1135017065582231568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 7379562419573154644020) (lf 53332287332425) (lf 53332287332425)) (node (lf 1024123) (lf 747687708499165220) (lf 1024123) (lf 1024123))) (node (node (lf 1835200) (lf 1144021519279570988) (lf 7969822184643240591382) (lf 1835200)) (node (lf 1135012671898681516) (lf 918834384642424860) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1827031) (lf 1080973874617188416) (lf 1827031) (lf 1827031)) (node (lf 3424537) (lf 1130537659237564472) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3539277) (lf 7305658325498614562824) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 1144026463994478659) (lf 1062957271447371844) (lf 8707709976289488486540)) (node (lf 48933703852041) (lf 1144001175227105310) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261412394) (lf 828747552714588168) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 25840603766799) (lf 3506557) (lf 8781388846397831544844) (lf 25840603766799)) (node (lf 31339638579221) (lf 918828887084204048) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 7527082325669036064814) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 1130537656418992142) (lf 16577896691) (lf 16577896691))) (node (node (lf 963857191810515078) (lf 13086916636) (lf 6493992585651732906004) (lf 963857191810515078)) (node (lf 1515703) (lf 1144031961552699408) (lf 1515703) (lf 1515703)) (node (lf 778315) (lf 9298077846437966217268) (lf 778315) (lf 778315)) (node (lf 2089087) (lf 1130500274633703462) (lf 2089087) (lf 2089087))) (node (node (lf 15369412773) (lf 131953476263988) (lf 747687703466000420) (lf 15369412773)) (node (lf 12819292335) (lf 963880277192015900) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 1080987068756918336) (lf 827459) (lf 827459)) (node (lf 3195173) (lf 1130537660042870852) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 891787498379329544) (lf 4764852231)) (node (lf 91277957943849737030778894) (lf 1135024762163740739) (lf 9076870070726705397868) (lf 91277957943849737030778894)) (node (lf 1679563) (lf 8264952087519248678956) (lf 1679563) (lf 1679563)) (node (lf 132507057873101) (lf 1130534357481406472) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361898509) (lf 98966985670672) (lf 7969876222341210996748) (lf 44531361898509)) (node (lf 134702591025317) (lf 819754091852234768) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726246480931749908) (lf 864786791604420654) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443547829) (lf 1130511268542185492) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261056275651919880) (lf 810734798842003486) (lf 7231952420594004721684) (lf 1261056275651919880)) (node (lf 1548459) (lf 810742494416699420) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 864791189650931766) (lf 1728715) (lf 1728715)) (node (lf 211114689036352) (lf 828759098861748272) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 8486322024707295297670) (lf 1144014371850010678) (lf 9076626836764408348708) (lf 8486322024707295297670)) (node (lf 614467) (lf 131955757334556) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1135039060915486792) (lf 1925315) (lf 1925315)) (node (lf 3408175) (lf 138005084799056) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 5534653800828964536328) (lf 1106053)) (node (lf 15772000427) (lf 1144019869408149568) (lf 891803991053746214) (lf 15772000427)) (node (lf 12027736550504451858498) (lf 7896017198347805163550) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 1135030259721961556) (lf 16443547813) (lf 16443547813))) (node (node (lf 109960357789828) (lf 3342697) (lf 5534689831825006821388) (lf 109960357789828)) (node (lf 1369129474381430828) (lf 86863432089616) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 121509793800333) (lf 7896107278036934131756) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007367613317292) (lf 85221547048972) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161436819) (lf 16107724816) (lf 9076473702282449567758) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 918839882200645648) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116066455) (lf 9298122879135705120814) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 1130504671606538262) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10551960982613777399830) (lf 864785690951942188) (lf 8781388851895389683734) (lf 10551960982613777399830)) (node (lf 4094074909) (lf 819754091852234780) (lf 4094074909) (lf 4094074909)) (node (lf 138553499295948) (lf 1080981570527608886) (lf 138553499295948) (lf 138553499295948)) (node (lf 3244301) (lf 882806692436803640) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3211591) (lf 7969660047360073564168) (lf 872488965)) (node (lf 90673421238059478307602444) (lf 1135017065582231619) (lf 7969876246530466807864) (lf 90673421238059478307602444)) (node (lf 5436416071) (lf 1080973872335487006) (lf 5436416071) (lf 5436416071)) (node (lf 16040911015) (lf 1130481580922486792) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 7305586270103599759372) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 819741997224149008) (lf 3691421747) (lf 3691421747)) (node (lf 130856783528078) (lf 1080981569856520236) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040911023) (lf 1130504671069667342) (lf 16040911023) (lf 16040911023))) (node (node (lf 3691241495) (lf 100066497314844) (lf 972855590743834638) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 1008918473160097808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438565960) (lf 1080969475765305396) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2089211) (lf 1130504672546062372) (lf 2089211) (lf 2089211))) (node (node (lf 1368227) (lf 963865983540813870) (lf 8781532967083465801750) (lf 1368227)) (node (lf 4362592287) (lf 131953609588764) (lf 4362592287) (lf 4362592287)) (node (lf 1826975) (lf 7896125303430559924288) (lf 1826975) (lf 1826975)) (node (lf 3391773) (lf 891820488761327684) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 7969786148149640167432) (lf 13221601413)) (node (lf 26941189349415) (lf 16107724884) (lf 8781623064364780814404) (lf 26941189349415)) (node (lf 119310502125765) (lf 1135039058096914462) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 1130511267736879112) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961448981879765196810) (lf 3408255) (lf 6789149493632830849036) (lf 9961448981879765196810)) (node (lf 31339638464533) (lf 131952938418192) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 9297969756748374245422) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 738675560972320788) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551422750854) (lf 123151745310748) (lf 738671708118220820) (lf 7896026205551422750854)) (node (lf 1581241) (lf 138554572242960) (lf 1581241) (lf 1581241)) (node (lf 679963) (lf 1135006070466052148) (lf 679963) (lf 679963)) (node (lf 140204310388927) (lf 1130511269750145062) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1368103) (lf 1144013269854871604) (lf 7231916400593078714404) (lf 1368103)) (node (lf 17114325167) (lf 1144024264971190300) (lf 17114325167) (lf 17114325167)) (node (lf 942147) (lf 7896125307828606435400) (lf 942147) (lf 942147)) (node (lf 3326245) (lf 972886377069330459) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 9076689871766028861448) (lf 9597689991)) (node (lf 131403519221903) (lf 1144031966183538774) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 7379517379178834346028) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1130538755527983112) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175837705) (lf 105564055535632) (lf 1062926485121794060) (lf 26939175837705)) (node (lf 134702322458773) (lf 98961684070416) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 9371810776238875213870) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975031351) (lf 137998642053140) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269787) (lf 900806791725080606) (lf 7305793440084505690132) (lf 1269787)) (node (lf 1564843) (lf 918828887084204060) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 9371810780636921724982) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 1130511270421233712) (lf 3219847) (lf 3219847))) (node (node (lf 12416589991) (lf 900827140743299136) (lf 891802891542118436) (lf 12416589991)) (node (lf 1663171) (lf 1135030259721961500) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1008918473160163404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211569) (lf 1062968269717995608) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 5460875831733246869512) (lf 1597573)) (node (lf 1417261) (lf 918844280247222339) (lf 7305793455477668479024) (lf 1417261)) (node (lf 15503794375) (lf 7084369466302363254814) (lf 15503794375) (lf 15503794375)) (node (lf 909415) (lf 9298167937122211463254) (lf 909415) (lf 909415))) (node (node (lf 9597722763) (lf 3309933) (lf 6789068428839538032652) (lf 9597722763)) (node (lf 11879702701) (lf 105557411463184) (lf 11879702701) (lf 11879702701)) (node (lf 1062962225558880396) (lf 918828887621337132) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203907735787) (lf 1062934733606715404) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3557007381) (lf 139648916504592) (lf 7231862345302922264590) (lf 3557007381)) (node (lf 93696104730989123407757334) (lf 131954280759312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076770979996205891734) (lf 9371954891426951331886) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577667257) (lf 85222218137622) (lf 16577667257) (lf 16577667257))) (node (node (lf 14966579351) (lf 94568939421740) (lf 7231871356900223533078) (lf 14966579351)) (node (lf 8389107741) (lf 98961684070428) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 9298167919530025418806) (lf 6510338079) (lf 6510338079)) (node (lf 3408145) (lf 138001057972280) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409392645) (lf 3375433) (lf 6789077433839769534472) (lf 1409392645)) (node (lf 130304007577765) (lf 112161125466188) (lf 9002983986652628320312) (lf 130304007577765)) (node (lf 4899528713) (lf 7896125284738862252062) (lf 4899528713) (lf 4899528713)) (node (lf 1108016365720617126) (lf 1130485978969063432) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112159649513604) (lf 3449251) (lf 6125057699778824273932) (lf 112159649513604)) (node (lf 12148170899) (lf 963857187447488528) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 9298167914032467279916) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175186156) (lf 1130512367651176462) (lf 16175186156) (lf 16175186156))) (node (node (lf 30238650327059) (lf 107215269134364) (lf 6493929535256949604372) (lf 30238650327059)) (node (lf 4362543159) (lf 117653516222480) (lf 4362543159) (lf 4362543159)) (node (lf 15101272265) (lf 900818887158333492) (lf 15101272265) (lf 15101272265)) (node (lf 8389566573) (lf 90170356006948) (lf 8389566573) (lf 8389566573))) (node (node (lf 10773132750418740527108) (lf 1144009973803499566) (lf 1062931982679932950) (lf 10773132750418740527108)) (node (lf 8523341879) (lf 918839882200645660) (lf 8523341879) (lf 8523341879)) (node (lf 6510288977) (lf 963875879145603136) (lf 6510288977) (lf 6510288977)) (node (lf 3522845) (lf 972885277557686299) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7231862348606289805445) (lf 3490133) (lf 7969822176946659196936) (lf 7231862348606289805445)) (node (lf 61026184060943) (lf 139648916504660) (lf 1098987168514834502) (lf 61026184060943)) (node (lf 118760746303684) (lf 1080959579623637036) (lf 118760746303684) (lf 118760746303684)) (node (lf 68726792478797) (lf 85221278613512) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671480971) (lf 3277185) (lf 7969786150348663422988) (lf 10671480971)) (node (lf 93089501971846011145191444) (lf 819750793317302288) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 819750795330633774) (lf 48933972254741) (lf 48933972254741)) (node (lf 64329148440629) (lf 792718756500865044) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3825393673) (lf 16107724828) (lf 7969741118750436147220) (lf 3825393673)) (node (lf 1007677) (lf 819741997224149020) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 9371909858729212428340) (lf 1810643) (lf 1810643)) (node (lf 1148555359906676926) (lf 1130522264866586662) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10847144907794593103878) (lf 918834384642531382) (lf 8781442902787499622436) (lf 10847144907794593103878)) (node (lf 11806208975238779568176) (lf 131955086163996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 131954817794120) (lf 1990885) (lf 1990885)) (node (lf 3260711) (lf 1130533262130511942) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134610055) (lf 3440993) (lf 1098953083654373384) (lf 10134610055)) (node (lf 131403384938639) (lf 131956429316192) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 1080963977670213676) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 698140415009931276) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10035244958226898321416) (lf 109964249595920) (lf 8707836057283482812428) (lf 10035244958226898321416)) (node (lf 9002839869819446395028) (lf 1135006070465789968) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 9298059828740921819182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783987) (lf 1062934734143586324) (lf 17114783987) (lf 17114783987))) (node (node (lf 221195) (lf 1008895937332641822) (lf 891794095449096212) (lf 221195)) (node (lf 1466523) (lf 131952938418204) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 8265042165009354391606) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 138000521101360) (lf 3350935) (lf 3350935))) (node (node (lf 11879620745) (lf 105558753935395) (lf 1062939679261327396) (lf 11879620745)) (node (lf 55530505183301) (lf 1144052852273938460) (lf 55530505183301) (lf 55530505183301)) (node (lf 827461) (lf 1080981572004003916) (lf 827461) (lf 827461)) (node (lf 3424565) (lf 1071986464089030764) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 1108015258960576620) (lf 155653)) (node (lf 101166211170440) (lf 1008911880586788928) (lf 8781623046772594769956) (lf 101166211170440)) (node (lf 125907840344261) (lf 1080958479172468766) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 1135039061183922252) (lf 7852564549) (lf 7852564549))) (node (node (lf 13356032135) (lf 3195235) (lf 9076770936559321677832) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 138554572824700) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827885064449117683724) (lf 864785692092792876) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307497500845) (lf 828747552983023628) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1543675923) (lf 117653516083216) (lf 7969660050658608447502) (lf 1543675923)) (node (lf 31339772796951) (lf 100061195714576) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 9371864819434403758126) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783927) (lf 1130538756333289492) (lf 17114783927) (lf 17114783927))) (node (node (lf 10478164980977407000588) (lf 1134993975838007326) (lf 6125057705276382412822) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 864786790262095900) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 7896125297933001785398) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 1071953478740197424) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3178821) (lf 6051198663690790535176) (lf 1204363)) (node (lf 59926672416781) (lf 963880282359513160) (lf 972874282441506864) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 9297978755151535980574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 1144046261780856928) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3482023) (lf 8707529812508821061644) (lf 1155085)) (node (lf 132504104607919) (lf 123151744991248) (lf 132504104607919) (lf 132504104607919)) (node (lf 13624729743) (lf 9371864818334892130348) (lf 13624729743) (lf 13624729743)) (node (lf 140203907735727) (lf 738668406630473742) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10000416900) (lf 94568939094044) (lf 8781388847497343172622) (lf 10000416900)) (node (lf 135802505322647) (lf 963880277192015888) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401685) (lf 7379517383576880857140) (lf 5973401685) (lf 5973401685)) (node (lf 16510550200) (lf 1130534358420930582) (lf 16510550200) (lf 16510550200))) (node (node (lf 15033958558) (lf 1135014320024813612) (lf 7231952421693516349462) (lf 15033958558)) (node (lf 12685058221) (lf 1144013269854748700) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 900825484228100160) (lf 1843423) (lf 1843423)) (node (lf 3391763) (lf 1071957876786708536) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4630814725) (lf 3440973) (lf 7305649318299359805448) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 1135019264605519939) (lf 9002902928456405270596) (lf 6936768500368374268044)) (node (lf 48933166948361) (lf 1008893184392724510) (lf 48933166948361) (lf 48933166948361)) (node (lf 24160026696) (lf 792708304429342728) (lf 24160026696) (lf 24160026696))) (node (node (lf 1171471) (lf 3416479) (lf 738667310071709708) (lf 1171471)) (node (lf 8929043885775664726162) (lf 819749693805658128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513262256791060496) (lf 6715425586424339398702) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16175169712) (lf 1130533258372415502) (lf 16175169712) (lf 16175169712))) (node (node (lf 118208171532423) (lf 112163272884252) (lf 9002686729286012026900) (lf 118208171532423)) (node (lf 12416639157) (lf 1008923970718318608) (lf 12416639157) (lf 12416639157)) (node (lf 1007709) (lf 918833285667848244) (lf 1007709) (lf 1007709)) (node (lf 1139548161054572732) (lf 1071946881670430756) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11611185285) (lf 98966985932852) (lf 6789149506826970382372) (lf 11611185285)) (node (lf 12953575599) (lf 1144019866924613660) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 1080981571198697536) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 1071964473856475204) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 8781532959386884407304) (lf 4764803079)) (node (lf 91277957943850287122169894) (lf 131955757334595) (lf 1108004263508508752) (lf 91277957943850287122169894)) (node (lf 1663051) (lf 7527082324569524437036) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590572) (lf 1062934733338279944) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 783713206178758790) (lf 94568939094032) (lf 8707691942095406694412) (lf 783713206178758790)) (node (lf 99517816152213) (lf 131953072652304) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 9371765740242601426990) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662517) (lf 1130504671472320532) (lf 16443662517) (lf 16443662517))) (node (node (lf 5973155861) (lf 139646432993308) (lf 792714903646765076) (lf 5973155861)) (node (lf 94905178124558540946620442) (lf 131951998779420) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 9372080995515052818484) (lf 1827019) (lf 1827019)) (node (lf 8389402689) (lf 1130537658029604902) (lf 8389402689) (lf 8389402689))) (node (node (lf 12282290311) (lf 131953609695286) (lf 828752496758816804) (lf 12282290311)) (node (lf 869299194305118384) (lf 16106815516) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 9371909869724328706120) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 138004547862608) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 1130538762775740532) (lf 155659)) (node (lf 3154485291) (lf 1135012670153392192) (lf 7969786164642314584102) (lf 3154485291)) (node (lf 1026930679425286276) (lf 7895990176750040891422) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 1135024762163740756) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205138888510980100) (lf 3228009) (lf 6493893502061884063756) (lf 9740205138888510980100)) (node (lf 26941189365777) (lf 1144052854756982908) (lf 26941189365777) (lf 26941189365777)) (node (lf 130305886871749) (lf 9371810775139363586092) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 891789696731144204) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161191059) (lf 123158389325840) (lf 7231799294908138962958) (lf 14161191059)) (node (lf 65424767508503) (lf 1135007169977434128) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 1135002771931168814) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310421719) (lf 792718756635082774) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302559) (lf 783720904101576748) (lf 7305649325995941199894) (lf 1302559)) (node (lf 4362575901) (lf 131953072652316) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 131953609834550) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 1130537658700693552) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3293509) (lf 7231790284410349322248) (lf 1597587)) (node (lf 90673421184014633310388236) (lf 131954817695811) (lf 9076861030542101807152) (lf 90673421184014633310388236)) (node (lf 4899528773) (lf 7527172388865490616350) (lf 4899528773) (lf 4899528773)) (node (lf 6912794663) (lf 129752774959212) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143965709) (lf 3309941) (lf 6051207673089068548108) (lf 42333143965709)) (node (lf 16174817457) (lf 774706000279355408) (lf 16174817457) (lf 16174817457)) (node (lf 130856783528134) (lf 1135001672419541036) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040943791) (lf 1130494775464869902) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 107214061027356) (lf 7305793436785970806798) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1144024264971190288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 7527136372163099492404) (lf 6510288981) (lf 6510288981)) (node (lf 1040507) (lf 792723697592205339) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 810743601377476654) (lf 9076626829067826954262) (lf 303139)) (node (lf 1564735) (lf 100061195714588) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 9298059838636526469184) (lf 17114587351) (lf 17114587351)) (node (lf 3490073) (lf 1107986673805738040) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3178833) (lf 747672310303211528) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 1144026468625399884) (lf 1098986069003206724) (lf 8707709974640019669132)) (node (lf 5436416009) (lf 1080981568916996126) (lf 5436416009) (lf 5436416009)) (node (lf 16040960235) (lf 1130504670667014152) (lf 16040960235) (lf 16040960235))) (node (node (lf 81604190059559036492267526) (lf 3539325) (lf 9002749775282748817420) (lf 81604190059559036492267526)) (node (lf 64325255864371) (lf 94563637493776) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839167571) (lf 810743596075876398) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 1130538755930636302) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870386419851410) (lf 117658683621404) (lf 6789140490831622602772) (lf 963870386419851410)) (node (lf 12953526453) (lf 131956428505104) (lf 12953526453) (lf 12953526453)) (node (lf 1007711) (lf 9371864822732938641460) (lf 1007711) (lf 1007711)) (node (lf 8523800687) (lf 828753601303609382) (lf 8523800687) (lf 8523800687))) (node (node (lf 15369281669) (lf 1135006073083625524) (lf 7969741127546529169444) (lf 15369281669)) (node (lf 12819292319) (lf 1008916274136809500) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 1135039060378615872) (lf 843843) (lf 843843)) (node (lf 3227941) (lf 1130538759554515012) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 7969885227341442498568) (lf 2617434119)) (node (lf 97318524510351) (lf 1135024766928781398) (lf 9076897092324469669996) (lf 97318524510351)) (node (lf 15772262603) (lf 1080962878158569516) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 1098963530357309448) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175854089) (lf 98960543219728) (lf 891789697402585100) (lf 26939175854089)) (node (lf 134702591025301) (lf 864790088797028368) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400518164) (lf 7896071250339426730030) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135041812513980596) (lf 891797948303196180) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1261056277933637652) (lf 819744752982736926) (lf 828743700665794580) (lf 1261056277933637652)) (node (lf 1548443) (lf 819749693805658140) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 7896071254737473241142) (lf 2056403) (lf 2056403)) (node (lf 211114554818624) (lf 1130504673351368752) (lf 211114554818624) (lf 211114554818624))) (node (node (lf 11879637157) (lf 1144014369366499382) (lf 7305793448880598712356) (lf 11879637157)) (node (lf 680003) (lf 1135024762163740700) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 1144046260170244168) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 135250333057104) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 6493884492663606050824) (lf 1138821)) (node (lf 11745452171) (lf 1144019866924638272) (lf 9076861025044543668262) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 1080962877219045406) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369543845) (lf 138554572243028) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3506539) (lf 6051198665889813790732) (lf 1138699)) (node (lf 1369121227842879504) (lf 94560953008144) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 130305886822541) (lf 1080973873275011116) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 137998105182220) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 138549404860432) (lf 6125057700878335901710) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 105558753935376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 9371909855430677545006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372058511608756486326) (lf 882790749182656534) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551960982613777399822) (lf 900814494413422636) (lf 9002749780780306956310) (lf 10551960982613777399822)) (node (lf 8389107765) (lf 864790088797028380) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 9298122883533751631926) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 1130511270958104632) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 9076464691784659927048) (lf 1409359877)) (node (lf 97318390292621) (lf 1135017070347386952) (lf 8707746009480191049784) (lf 97318390292621)) (node (lf 44535120453641) (lf 9298059819944828796958) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 698139315229851656) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017446539126980612) (lf 3277175) (lf 675616915288408076) (lf 81000834017446539126980612)) (node (lf 3691405331) (lf 900806791724777488) (lf 3691405331) (lf 3691405331)) (node (lf 130856783495310) (lf 9298122878036193493036) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718383) (lf 882783596853813262) (lf 17114718383) (lf 17114718383))) (node (node (lf 5838725143) (lf 100060054863900) (lf 9076861011850404134926) (lf 5838725143)) (node (lf 1515577) (lf 131955086163984) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 9298023803242437673012) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056435) (lf 882795697320525860) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 131953073610798) (lf 9076680872263355498518) (lf 1400995)) (node (lf 8523358271) (lf 1135007169977434140) (lf 8523358271) (lf 8523358271)) (node (lf 17114587295) (lf 1080976073640476736) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 1130512371275055172) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 7231952413996934955016) (lf 11074183301)) (node (lf 26941189349391) (lf 138549404860500) (lf 9076861041537218084932) (lf 26941189349391)) (node (lf 110514274869385) (lf 1144046257351671838) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 891787497707888648) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448981879765196806) (lf 3441023) (lf 6789194529629104635916) (lf 9961448981879765196806)) (node (lf 64325255864357) (lf 1135001672419213328) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089988771729391762) (lf 9371756733043346669614) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9224480056519836713138) (lf 1130493676355878932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675913) (lf 123158389325852) (lf 7969732111551181389844) (lf 1543675913)) (node (lf 516157) (lf 139654083887120) (lf 516157) (lf 516157)) (node (lf 614427) (lf 1144013269855010868) (lf 614427) (lf 614427)) (node (lf 1148555360443678942) (lf 1130512369261789222) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 30239724199943) (lf 1144021519816441908) (lf 7305703376888051138596) (lf 30239724199943)) (node (lf 17114325151) (lf 112155823800348) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 1080976074177347656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 1130522267014070342) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 972852292208951304) (lf 10134560903)) (node (lf 96218744414351) (lf 131956428505123) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388921925) (lf 7527091331768779194412) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104396091621) (lf 698136016963354636) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44531361882121) (lf 105557613084688) (lf 1071933684510752780) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 963869282075574288) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 900815588623450158) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086116386390102) (lf 972858889278283796) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 237595) (lf 918821190502998046) (lf 882786896194338836) (lf 237595)) (node (lf 1564827) (lf 94563637493788) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 7527172402059630149686) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293443) (lf 891809493645049904) (lf 3293443) (lf 3293443))) (node (node (lf 11879637129) (lf 918839888039215168) (lf 7969885242734605287460) (lf 11879637129)) (node (lf 1728707) (lf 1144037459110920220) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 131955086229580) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 1130533263338471512) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 5534662808028219293704) (lf 1138823)) (node (lf 26941055131685) (lf 918844288233209928) (lf 882802289357127728) (lf 26941055131685)) (node (lf 13490512007) (lf 7379517371482252951582) (lf 13490512007) (lf 13490512007)) (node (lf 974951) (lf 1135039061855010902) (lf 974951) (lf 974951))) (node (node (lf 11476770955) (lf 3162479) (lf 7231790286609372577804) (lf 11476770955)) (node (lf 106114751783085) (lf 109955994845200) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062970472097464460) (lf 7896125292435443646508) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194347) (lf 1071941932861472780) (lf 16175194347) (lf 16175194347))) (node (node (lf 5704491029) (lf 139646432993296) (lf 7305649321597894688782) (lf 5704491029)) (node (lf 101717107859607) (lf 1135012667535654928) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 1135039059170656302) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443449529) (lf 137998776270870) (lf 16443449529) (lf 16443449529))) (node (node (lf 8191210140077751713934) (lf 94563637682220) (lf 7305658333195195957270) (lf 8191210140077751713934)) (node (lf 95509714830349899516968988) (lf 963869282075574300) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8523604055) (lf 9371954895824997842998) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 972878684984377400) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483134469) (lf 3408201) (lf 7231799291609604079624) (lf 2483134469)) (node (lf 103915728511117) (lf 112155823800387) (lf 9076861034940148318264) (lf 103915728511117)) (node (lf 48933703852101) (lf 1080976071358775326) (lf 48933703852101) (lf 48933703852101)) (node (lf 197918938923080) (lf 738675560167014408) (lf 197918938923080) (lf 197918938923080))) (node (node (lf 918828891447050372) (lf 3187075) (lf 6493992581253686394892) (lf 918828891447050372)) (node (lf 16308936883) (lf 131951998779408) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 9371954890327439704108) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507124990128) (lf 85221681266702) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 47832447049751) (lf 109962102112284) (lf 6789077440436839301140) (lf 47832447049751)) (node (lf 4362543157) (lf 123151745450000) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687688) (lf 7896107282434980642868) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852565098911132447113276) (lf 137999715794980) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10773348923200854310916) (lf 1144021519413788718) (lf 1071939182068891670) (lf 10773348923200854310916)) (node (lf 4228243487) (lf 105558753935388) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 1008911876090396736) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359007) (lf 1130522266879852612) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3539285) (lf 7305793433487435923464) (lf 1105927)) (node (lf 25841409253391) (lf 139646433132611) (lf 1107994367903793222) (lf 25841409253391)) (node (lf 110514207752328) (lf 9297942734051098345516) (lf 110514207752328) (lf 110514207752328)) (node (lf 68726792478765) (lf 137997836746760) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11745222795) (lf 4496523280) (lf 8707655913298387664908) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 900815587817930768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610133) (lf 7896026214343152943150) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329169461) (lf 1130500273425743892) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5972877321) (lf 138549404860444) (lf 9002758786880050085908) (lf 5972877321)) (node (lf 516147) (lf 900806791724777500) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1080987067951611956) (lf 1810635) (lf 1810635)) (node (lf 9408965512754617893054) (lf 1062940781927301158) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10847144912192639614982) (lf 100061195821110) (lf 9002803831672416895012) (lf 10847144912192639614982)) (node (lf 12953575601) (lf 1135019264605519900) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 1135017065582329928) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 1130534361642156102) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 1107960283043332104) (lf 11208351879)) (node (lf 7010555477762724118670) (lf 1135030262339436640) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 9297978762848117375020) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091565) (lf 738675560435449868) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10035389073414974177288) (lf 112155286593552) (lf 9076861010750892507148) (lf 10035389073414974177288)) (node (lf 9002857884217955877012) (lf 1144013269854748688) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511405016791359471638) (lf 9371846805035894243374) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880279) (lf 1130533258775068692) (lf 16577880279) (lf 16577880279))) (node (node (lf 1302683) (lf 131952335372318) (lf 972858889278717972) (lf 1302683)) (node (lf 2056371) (lf 1135001672419213340) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 1080973873946099766) (lf 8389402717) (lf 8389402717)) (node (lf 3449251) (lf 972874286937866288) (lf 3449251) (lf 3449251))) (node (node (lf 12416491657) (lf 105564055699520) (lf 1071946878650286116) (lf 12416491657)) (node (lf 97926681115943860034904130) (lf 7379472335485979164702) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 827429) (lf 9298122895628379537484) (lf 827429) (lf 827429)) (node (lf 3506485) (lf 1130534364192292972) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 548869) (lf 3506487) (lf 1130538762238869612) (lf 548869)) (node (lf 101166882275464) (lf 131954281570368) (lf 9002983975657512042532) (lf 101166882275464)) (node (lf 1026932878649893058) (lf 9371720695450234617886) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564517) (lf 1144046260438679628) (lf 7852564517) (lf 7852564517))) (node (node (lf 1122313) (lf 3260771) (lf 9076861008551869251592) (lf 1122313)) (node (lf 8781505959233624260750) (lf 139654084190334) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 7896071249239915102252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 828739305504964620) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 82814444134824463330082835) (lf 117660831105040) (lf 6051207674188580175886) (lf 82814444134824463330082835)) (node (lf 65424767508531) (lf 963870381587218448) (lf 65424767508531) (lf 65424767508531)) (node (lf 122610110881991) (lf 963865983540953134) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 738675561106538518) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164998020038606868) (lf 1135014319085289502) (lf 6493992586751244533782) (lf 10478164998020038606868)) (node (lf 1548349) (lf 900815587817930780) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 1080976072969388086) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 1130534360165761072) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3195205) (lf 6124985639985762959368) (lf 1335435)) (node (lf 59926403915789) (lf 963880277192015939) (lf 1062946276331094064) (lf 59926403915789)) (node (lf 1646665) (lf 9371765731446508404766) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 9372081019704308629600) (lf 7449927719) (lf 7449927719))) (node (node (lf 42332338626571) (lf 3195253) (lf 8781316788803793485836) (lf 42332338626571)) (node (lf 12953460909) (lf 16106356752) (lf 12953460909) (lf 12953460909)) (node (lf 16040845511) (lf 963864884029325356) (lf 16040845511) (lf 16040845511)) (node (lf 16175194287) (lf 738675560569667598) (lf 16175194287) (lf 16175194287))) (node (node (lf 12080816274) (lf 94562496643100) (lf 9002749776382260445198) (lf 12080816274)) (node (lf 135801968320663) (lf 1008916274136809488) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 7527091336166825705524) (lf 6510288983) (lf 6510288983)) (node (lf 16376332472) (lf 1130537656955863062) (lf 16376332472) (lf 16376332472))) (node (node (lf 15033958558) (lf 1144008874291871788) (lf 7305739397988488773654) (lf 15033958558)) (node (lf 16980091061) (lf 864791188308672540) (lf 16980091061) (lf 16980091061)) (node (lf 17114603743) (lf 7896107289032050409536) (lf 17114603743) (lf 17114603743)) (node (lf 3375385) (lf 1130534360702631992) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 738665111048454152) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 1135019269370642508) (lf 9076689904751377694788) (lf 8707709976289488486564)) (node (lf 4899512329) (lf 131951999221790) (lf 4899512329) (lf 4899512329)) (node (lf 24160010312) (lf 792718755695558664) (lf 24160010312) (lf 24160010312))) (node (node (lf 25839664226315) (lf 3441021) (lf 7969732107153134878732) (lf 25839664226315)) (node (lf 1482805) (lf 864785690750451728) (lf 1482805) (lf 1482805)) (node (lf 1513262256791027728) (lf 7084360467899201519662) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1990771) (lf 1071941932995690510) (lf 1990771) (lf 1990771))) (node (node (lf 118209782210711) (lf 10939432988) (lf 9076473705580984451092) (lf 118209782210711)) (node (lf 12953526455) (lf 131955757334544) (lf 12953526455) (lf 12953526455)) (node (lf 761883) (lf 7896125296833490157620) (lf 761883) (lf 761883)) (node (lf 1139548160517701820) (lf 1130537657895387172) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15369347237) (lf 98961684193332) (lf 7231871364596804927524) (lf 15369347237)) (node (lf 12953575583) (lf 918844280247222300) (lf 12953575583) (lf 12953575583)) (node (lf 876645) (lf 9298122889031309770816) (lf 876645) (lf 876645)) (node (lf 3522847) (lf 1130534361507938372) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543626759) (lf 3539287) (lf 9002893888271801679880) (lf 1543626759)) (node (lf 91277957943850287122169870) (lf 131955758227542) (lf 1108015258624950352) (lf 91277957943850287122169870)) (node (lf 7181279307) (lf 810742496564248620) (lf 7181279307) (lf 7181279307)) (node (lf 13429720636300764741676) (lf 1130533257969762312) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9346855575561) (lf 94562496643088) (lf 7305793435686459179020) (lf 9346855575561)) (node (lf 103916265447573) (lf 1135002771930857488) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632852) (lf 7379562416274619760686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549861) (lf 882786895388696596) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155849) (lf 139651063988252) (lf 7969786154746709934100) (lf 5973155849)) (node (lf 1564861) (lf 1144001175226662940) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 7379562420672666271798) (lf 2056415) (lf 2056415)) (node (lf 211114689265760) (lf 1130538757541249062) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 15503646887) (lf 131954483052598) (lf 7969822192339821985828) (lf 15503646887)) (node (lf 565315) (lf 138546787287068) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1080987069293789256) (lf 1892515) (lf 1892515)) (node (lf 3506477) (lf 130852286480464) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 5239505895649074839560) (lf 548875)) (node (lf 11745468587) (lf 1135012667535679552) (lf 7305793449980110340134) (lf 11745468587)) (node (lf 1026932878448541828) (lf 1080959578684112926) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 1144031961552699476) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490004103) (lf 3260777) (lf 6789041407241773760524) (lf 13490004103)) (node (lf 35737416622097) (lf 1144052852273938499) (lf 35737416622097) (lf 35737416622097)) (node (lf 112713566560397) (lf 7527172396562072010796) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368015970476) (lf 891797947766325260) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013723795) (lf 16107462672) (lf 675618014800035854) (lf 12013723795)) (node (lf 65424633258023) (lf 1144014369366392848) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 1144009971320127534) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421687) (lf 1130500273559961622) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10551816850382935736334) (lf 878297596391964716) (lf 738672807629848598) (lf 10551816850382935736334)) (node (lf 8389140541) (lf 1135002771930857500) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 1135007169977679926) (lf 16980386013) (lf 16980386013)) (node (lf 3490059) (lf 1130538758212337712) (lf 3490059) (lf 3490059)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7305577260705321746440) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 131954818703432) (lf 7305793459875714990136) (lf 90673421238059478307651596)) (node (lf 40136939708425) (lf 900806792530427934) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 698134917183275016) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217707533) (lf 3162487) (lf 6789077436038792790028) (lf 42334217707533)) (node (lf 1080969475564880044) (lf 783713199668314128) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122059348295822) (lf 1144008871808499756) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114718439) (lf 792718756098211854) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080563219) (lf 98966985670684) (lf 882783597659455502) (lf 2080563219)) (node (lf 9076626847213796245654) (lf 112155823800336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 864790090139303988) (lf 5973385289) (lf 5973385289)) (node (lf 1007723) (lf 792723704772952100) (lf 1007723) (lf 1007723))) (node (node (lf 319523) (lf 864786796906020910) (lf 7305793441184017317910) (lf 319523)) (node (lf 4362592311) (lf 963870381587218460) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 9371846814931498893376) (lf 14967038111) (lf 14967038111)) (node (lf 3522841) (lf 1130538758749208632) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 6789194527430081380360) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 117653516222531) (lf 1107993268392165444) (lf 8707709976289488437388)) (node (lf 5973286921) (lf 9298122870339612098590) (lf 5973286921) (lf 5973286921)) (node (lf 15906726091) (lf 882780298318929928) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961376916589078724614) (lf 3359103) (lf 9076536751577721241612) (lf 9961376916589078724614)) (node (lf 29140480991253) (lf 963864884028997648) (lf 29140480991253) (lf 29140480991253)) (node (lf 7718232147) (lf 8264952088618760306734) (lf 7718232147) (lf 7718232147)) (node (lf 16443662515) (lf 698140415546802196) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870385950048390) (lf 117653516083228) (lf 7231862348601457147924) (lf 963870385950048390)) (node (lf 12953526453) (lf 1135030259721961488) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 963869282075836468) (lf 680011) (lf 680011)) (node (lf 8523800639) (lf 1130504672680280102) (lf 8523800639) (lf 8523800639))) (node (node (lf 125906229502117) (lf 1135014320561684532) (lf 8707610890496253411364) (lf 125906229502117)) (node (lf 17114325175) (lf 131954817695772) (lf 17114325175) (lf 17114325175)) (node (lf 942187) (lf 1144046259633373248) (lf 942187) (lf 942187)) (node (lf 3260709) (lf 108862053679174) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 8707754990291166740488) (lf 4764917767)) (node (lf 97318524477583) (lf 1144031964036055126) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925323) (lf 9297969755648862617644) (lf 1925323) (lf 1925323)) (node (lf 139104127639757) (lf 1130537656016338952) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361898505) (lf 107214463729680) (lf 7969885229540465754124) (lf 44531361898505)) (node (lf 103915996881045) (lf 900818886352863248) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1080969475362652206) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1130512368053829652) (lf 2023543) (lf 2023543))) (node (node (lf 1261056277933637640) (lf 864780749256523806) (lf 7969822183543728963604) (lf 1261056277933637640)) (node (lf 2056381) (lf 864785690750451740) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 1080969475899523126) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 882802288551657499) (lf 3162371) (lf 3162371))) (node (node (lf 12416508069) (lf 1144021519950659638) (lf 882795692287361060) (lf 12416508069)) (node (lf 1614019) (lf 1144031961552699420) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 9372081006510169096264) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 138005219033168) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 630578719991365640) (lf 1204357)) (node (lf 15772016811) (lf 1144021520621748288) (lf 828759093828583472) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 9297969747952281223198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1099008066820014244) (lf 139654083887188) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1006739467) (lf 3195245) (lf 6124985642184786214924) (lf 1006739467)) (node (lf 1369129474381430800) (lf 98959536390160) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1062970472097464516) (lf 9298059827641410191404) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1648386740300103782) (lf 972854491231772684) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1946329107) (lf 138546787147792) (lf 6493992582353198022670) (lf 1946329107)) (node (lf 93696104730989123407855638) (lf 963875879145439248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 1080987067548958766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896665) (lf 1130511268676403222) (lf 16577896665) (lf 16577896665))) (node (node (lf 10671546511) (lf 918828892922937388) (lf 9076536757075279380502) (lf 10671546511)) (node (lf 4094009373) (lf 900818886352863260) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 9371909859828724056118) (lf 6510338135) (lf 6510338135)) (node (lf 3211535) (lf 891813891691561016) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 6124994647185017716744) (lf 2483101701)) (node (lf 130304007577771) (lf 1144024264971190339) (lf 891813886658396216) (lf 130304007577771)) (node (lf 5973286983) (lf 9371846796239801221150) (lf 5973286983) (lf 5973286983)) (node (lf 16577781927) (lf 1130484879457419272) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 3309943) (lf 7969669056758351577100) (lf 112711552835717)) (node (lf 7717969971) (lf 918821190502694928) (lf 7717969971) (lf 7717969971)) (node (lf 1071978770662473870) (lf 9371909854331165917228) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9372026984762366017710) (lf 882790748645785614) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5838659591) (lf 105564055535644) (lf 6051207677487115059220) (lf 5838659591)) (node (lf 35737953558581) (lf 1135019264605519888) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272279) (lf 9371810779537410097204) (lf 15101272279) (lf 15101272279)) (node (lf 2056427) (lf 891802896575283236) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 1135002774548742190) (lf 891795194960723990) (lf 1466531)) (node (lf 4228309039) (lf 1144014369366392860) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 9298077853035035983936) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 107762542051396) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 7305739390291907379208) (lf 13221666949)) (node (lf 26941189316623) (lf 138546787287107) (lf 972886377069412422) (lf 26941189316623)) (node (lf 119310502125705) (lf 7527055302971760164908) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224444023324234301610) (lf 891797947497889800) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961448981879698046982) (lf 3506559) (lf 7231916387398939181068) (lf 9961448981879698046982)) (node (lf 64325255864341) (lf 1144008871808172048) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 7084369475098456277038) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 747682760227078164) (lf 2007157) (lf 2007157))) (node (node (lf 3825393685) (lf 16107462684) (lf 8781388850795878055956) (lf 3825393685)) (node (lf 499763) (lf 1144052852273938448) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 1080981570393391156) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1148555360443678910) (lf 91269867634726) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10846928735012479320070) (lf 864791194952532022) (lf 792723699739787300) (lf 10846928735012479320070)) (node (lf 1581121) (lf 963882476215304220) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 9298077857433082495048) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 1062958370958917659) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 1062924286098538504) (lf 11208302727)) (node (lf 131403384971407) (lf 131956429054048) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162635) (lf 819749695819005996) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057823949) (lf 698139315498287116) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44533509398541) (lf 107215269134352) (lf 1098955282677628940) (lf 44533509398541)) (node (lf 9002857885867424759972) (lf 1008905279020367888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 7896107279136445759534) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798732086116386390070) (lf 972862741596012564) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 253979) (lf 86867056287774) (lf 7969876226739257507860) (lf 253979)) (node (lf 2056383) (lf 963864884028997660) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 900819986669961270) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 1130512369932877872) (lf 3318163) (lf 3318163))) (node (node (lf 12416508041) (lf 918839882200670272) (lf 8707755005684329529380) (lf 12416508041)) (node (lf 1613893) (lf 138554572242972) (lf 1613893) (lf 1613893)) (node (lf 893029) (lf 1135019264605585484) (lf 893029) (lf 893029)) (node (lf 3375413) (lf 1130537661385048152) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 6493893499862860808200) (lf 1204359)) (node (lf 24741897609229) (lf 109962102210632) (lf 7969876242132420296752) (lf 24741897609229)) (node (lf 127008023060679) (lf 7527091324072197799966) (lf 127008023060679) (lf 127008023060679)) (node (lf 843847) (lf 1144046261109768278) (lf 843847) (lf 843847))) (node (node (lf 13624254603) (lf 3244399) (lf 7305577262904345001996) (lf 13624254603)) (node (lf 132503030849709) (lf 112155286536208) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854107422429315212) (lf 8265060173910305767468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735783) (lf 1130534357749841932) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5704687637) (lf 139651063988240) (lf 738668409583337486) (lf 5704687637)) (node (lf 135802102669463) (lf 1144019866924613648) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 1144046258425413678) (lf 1777753) (lf 1777753)) (node (lf 16510779608) (lf 1130522263792844822) (lf 16510779608) (lf 16510779608))) (node (node (lf 15101075615) (lf 131952939393068) (lf 747680006884605974) (lf 15101075615)) (node (lf 12953559221) (lf 1008905279020367900) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 1135039059707527222) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 1130522266074546232) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 7305586267904576503816) (lf 4630618117)) (node (lf 130304007577741) (lf 112163272949836) (lf 891820483728162884) (lf 130304007577741)) (node (lf 5436416069) (lf 9298077834343338311710) (lf 5436416069) (lf 5436416069)) (node (lf 24160026724) (lf 1130493675550572552) (lf 24160026724) (lf 24160026724))) (node (node (lf 112161729912970) (lf 3219847) (lf 6789140486433576091660) (lf 112161729912970)) (node (lf 12282388627) (lf 1134993975837704208) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 1135039059036438572) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507124990128) (lf 137998239399950) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 100615985488019) (lf 109955995164700) (lf 7231799298206673846292) (lf 100615985488019)) (node (lf 1405158271937331252) (lf 16106815504) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 778333) (lf 1080973873811882036) (lf 778333) (lf 778333)) (node (lf 139104664527069) (lf 972867689868099620) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10773348927598900822020) (lf 819754099167117364) (lf 1107967979624726550) (lf 10773348927598900822020)) (node (lf 8523341871) (lf 963875879145439260) (lf 8523341871) (lf 8523341871)) (node (lf 15101321433) (lf 131954280923200) (lf 15101321433) (lf 15101321433)) (node (lf 3408159) (lf 1062957271447273499) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 882780299124572168) (lf 1006706695)) (node (lf 34637770711055) (lf 139651063988308) (lf 8707836089169320017990) (lf 34637770711055)) (node (lf 972888033719779464) (lf 9371729710346070769708) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68726792429613) (lf 972852292208517128) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96217938911367) (lf 13086457872) (lf 9002803818478277361676) (lf 96217938911367)) (node (lf 93091568025196665124454420) (lf 918829986595848208) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327672045637) (lf 8264961095818015064110) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781798452) (lf 828743699054944276) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5973155863) (lf 138546787147804) (lf 6789194534027151147028) (lf 5973155863)) (node (lf 516139) (lf 918821190502694940) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 9298167918430513791028) (lf 2056413) (lf 2056413)) (node (lf 8523849825) (lf 1130533259983028262) (lf 8523849825) (lf 8523849825))) (node (node (lf 88859811120685952352403462) (lf 963870386754863158) (lf 9076590807967389319204) (lf 88859811120685952352403462)) (node (lf 12953559225) (lf 1144026463994478620) (lf 12953559225) (lf 12953559225)) (node (lf 1876131) (lf 1144024264971288648) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 1130537660177088582) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 8707836055084459556872) (lf 13355835527)) (node (lf 8781505959783715651750) (lf 1144037461594194016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 9371765739143089799212) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 747682759690207244) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10035389090457605750796) (lf 112163272884240) (lf 6051198666989325418510) (lf 10035389090457605750796)) (node (lf 9002857885867424645268) (lf 864791188308672528) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215052822) (lf 7896125293534955274286) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880247) (lf 1071941933398343700) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269907) (lf 131951999082526) (lf 1062930883168305172) (lf 1269907)) (node (lf 1400987) (lf 1144008871808172060) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 9298059833138968330294) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 1130522265537675312) (lf 3514795) (lf 3514795))) (node (node (lf 12416589961) (lf 105558753960000) (lf 1098968476817162276) (lf 12416589961)) (node (lf 97926681079912863791333380) (lf 7527046288075924013086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 9371909871923351961676) (lf 7852630117) (lf 7852630117)) (node (lf 3522869) (lf 1130537662727225452) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p35367 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21e42de53f9832e447a9fbc25703b54fd641b93e103b54fce40b883926b54fc60b391e4a7df013c990462987d218a42788416a7db4eec0ed537da6fa472c8c791e506124fae17f93bba7761f7a940c01300464a029f4c013003e04929f3c23d046a0e129f2c0c700214f8e1768128a7c321d43ee53dfa6fe20929eec23f092a02f29edc5f70c854f669e98642a7af190c9ead35927a74cb444453d184b2076a9e7c3e70c0a136420053cd8f1a205c41c93588a3b0fc422a933a8a37146c2b1851ca7971b2c30885f2a79312ac8fe53c789b610029e2c07701254f0e308933ca7830fbc94053bf809e4d9a9dec31105fd4eee40b88930c7d4ee621384530c8617ec8f753b787c606829dac037006643129d9c62909ea105a9d8c04f004a02741718384a75f066c9c453ad90ea1e2a198c63500f21092197c32f06e20cc29d5c04726e54ea6033809700214c960d6932485ff06bc17f53a7829e005c04953a5835e0c2c0ee93470c894e8e0d7825703b603349d0c7d9273f22cc3cc539d8bde178c9cdc50b08494e6600b801302914e5e009814a85ff188403681dc85f70bfc1b482faa72b16ac20c8514a61316c43518754a5870f4c96141518abe15641e78758829b054400f814c8d271c14984468f88d612ba2ecc6930bb21a3a3adc36f06ce1d6a464c8c90fcb22943f253938c3e190a9c8c20d04cd4e3e30a81d0a71b026c05c41eb879a0f440f5538b87960ca29c4c10902954e1e2eb85d90d6d4e160578bd8a707205c44953818c1a4a8a9bfc8bd10624d629bec61f0c42484a0dec1ad007a089c0de537b821204a29bcc6c526ef19343485375813603929b9c09b01794dc6084809b005d4dbe0d9936d8c6e07aa9b5c3ef0b1a103a46ac31711aa201645d8804a6d30fbc30a840ea6cf026c05d5365830202ea9b1c88b114f22fc45342e385c6048a9a2c06526894d860d7935f861607729aec0210be54d6e316935987d210529abc3e900e2105a3e7c7cf11572284455535580ae04929a9c1b30c6617ca9a8d27d0f091416088850509a94d3e2d284ae8f9702343e588bf0f0d4d3644687f591661fd29a5c6412693076c9a3d27d1111214643a88508fe322f43f8484da65a21329a2c3e9082a023441888bd0f094d0e22684331cb14d067d582d31e05231e46388579176215a99fc0e5095d4cf61f784592677013420653398be61cd43688574a66f015c206533580221f2445e876ea6670f9c1ff5331807a011484e532f87d2104a996c8bd10614cae0d681bca65301d404946cd8e6a1b32993c3e70bf610fc1ff46cd8d9a15d2992c2d30bfa01040df53238bf6110c321532182120492061c5b507aa1d6a05fc0bf002a030a98fc7330b5a1c4c3ac531d82ee0ee40998192a6370f2439986fb0eb11d1e39983c90b4e1d6431783a30b1e1d1c32681268917169c98c4485890a150c24553198e660f243ad531789f64c563be87c09b97372c71287611c454c4e2c88746825711bc39b85b10d521d6c1b98656824f1cc43a287470d96182c2f9400d824e005c0954005801a001423d80b2a623015c204477380221dcc3b8530f8e661bec3ac85630da91eae45d87aaa61b0f4c3ae530b8bfa06f2984c3cf0ead4c1e30d864484eb028413a80e4a60b1be42e48642a607065c97e815102960f2c136810f070a0f840d052e180160004970530185720caa97ec19725fa039297fc05702514bf6012814aa5f722f444452f98212053a3aec7330eb920264508808a5ef0fbc0d88059005d4bd63068491080d4bce3068491081d4bc69778642915b222444ec8bd11391dde3bb88ac9d8f3b247638574a5df4b9c44552ed8c2a016420552eb90ea20b2974c1970292009407252e7917e1f2a972c10b07094b8e08480550fa70bcc094477b8ef61f4a051c18101454b862fd8643254a100296fc0ad015e2dea434c8a110d14b762c692db88d61262963c75f197d1ef696387bca5b3183c34652d78e661d6a96ac73303d618cc31b875ca5a706cc0f552d1873e0f92967c10f02914b360848148a597083c14d8282a593038c14152c791a221da962c0e3041e0a0a961c7330b621ad43ad52c1836618e40f552bf8cfe126a3c9c8b30f2522664598898a57b067c61e52bba576388c33f8cbaa57719ec3438cb88fff163424c47818f021ffa46cc8b311b14ae63988746a56f22fc41352b580160004300866707fe22644598828a56721dc42fc8d110bd21963d088788fc723143f14863910221923bec77d10c54ac615083e4a55f20b443a87d0a5370e8494d52ad8ff622ec3da52ab86a61c923abc7330ead4aa600580010bf60ffc953c643254b209c45f888aa547193434552a18ff622ec463529f841e09fa465d27511954a760da81b707094a6e107824aa5332ca41488c94a52f0dac13f5283875e4a0a3d9c81b0f4323143d9477f8efe1e8294ac1c3074a0912949c38f0716325a3fcc8c50ff14a461f983f50ae94a3e26684faa51b0ae4945c20f074a0e12944c1750b16061a943c4d50ae91e0e3c1885f09f54a161d883af19b14a0e1598316a5031844206527f8f9249f645e87d490431e0441047ed914a1fb23f4c8d10fd149ee084802e918723144615279903249de46887bc8f8b22043e248cf91a2233a93ac77f0f7149ce0ba80ab031203fc938c7b3118a1e6a937c46f0959) (ReplayFast.packedGroup 6 0x17e48fd91ff2796193420ad30723f9100604a91d7208e105420084ef0a12142c900918f00c2056c8f288b704da1e3245bc3110f19100604a91d7208e4b3c20080630f1b07cc8e54401a59e105404a91d7208e3cf479d9421231e020c3c694112402187445b9153006a0234981911f0e3a47fc2fc8643111222f43ea84010c7218c48e591fd0ee306bc13081da880322dc8a9808307e210940f991cb035e114c9dc91ef111622241f385fb117e22f441387710faa10040ed811927c922de04192f906020c748e581af116e07723c6c4152842463c04183f10f1a1e2c9d8881710ea472c44987dd035e18840ee8301029e005c32193b90bea17ec20691eea8570f9c2005421a59e4ec48e58621282248049de88b78fbe205c44988b70c85504638d92cea76351c4967d04723ca4b3c02e806100be463ca08911ea59f4794a25841501064b3ca159046a59f10541f8809523ae411c3c692cf102e0174031806100be224c8e5918f223e18e4137842526da480430e93b8a59f10541f8809523ae1e343c5881710ea224c3ee92cf01064ec4900861d26be4ee48e5863908494ec631a945d2772186c31091fd287a472a982c1af03b91e560d78621285d105682391f307d2187c0328795082a13bca348416916f17e4a2342378ca208da20ad1f3208e019445b918f28e6472c9828415208e01940a69421106e21d444893b1276a4fe2a10d421208d4ec69c985fb23de014c9d844158c3e0fa4180841527f94c1698291f2a8e747cc3ca9471812a07cc8eb48b7916e48048f98795208e01941f493b328d320dc43a889107be511e38e91fea87b09c49b653f5835e506413093f4916f47cc38d8794882b1f7c40b84148f2b479482380650c3e0fa4102879509de105c41b883110ea22f444888b70f0a511c8c7850d010248040b0939322a6172437c93ef06024ed4a1e4795840a47948238065289602043ca88170f1a50ae0b091532712503e0cb911f27de4ed686293b52813039c0464415907210529b6c08103660c9c9b653b187de187c9c993db0bea50ac8fd5305a08e019445cc78d102e1e5641c82e78c3e4d62136c621035e07743ef8817112622e49824095a812411c136946909de503c8f983f1089e0a2479e8f3b040606cc042815d231e144c18e920125821874128816322a60424966818d0332065c88f805f01da02540468031276a00bc9d882e726f502563c68785102e22f44498795264603348f7809500ae00baa37c5c70c81503e22783e90c3e019420b8837106221d445e816702ba058c448878523ca463c8a9810907be47fc176940f01e64314a36c04f024551ae991864323de17e48ff82ed25fd51a6823826d05125024101945f02ba463c040831d25f1519e2798416a813411c9f8826d84da47e29e8c1af27a14ffe0418424a50f1634212801f08d6169494353fb8c424fda967d3ff208d22be2fd861b0c811bd6079808c87ff4fec42a43df8bf24e4a13cc61f27a909d644488bd10621052136d0470512080c104871b0e3a0d2c1a8920123fe18742fc86c90c7e222444888bd10ea1e5441888af0f1609d48f983f1010a18e4960825104da109c21284ef0a161bd437c918f0e9a01848fe84ab223e03b409980d484db021431c92010c3a17e431f826d0a16463c0aa800d22a509b61f8888b117e209c2fc842508a647bc1f38039080213848a9826d00c2502213ac61d07d210ec0328417276613bc8c78081029e04248a9806508760c740408f3d1e7600d404680ed223e065c97492cf04ea09e41c283df034109b601c85fb07ce222c44888bf10ea209c3c583ff011a11cc079826d218951969529392a7071e349c18640a8c74e0c3c654618d6a4c32a2fc16322a512a62548574a8bb0fc404185130849516e03c8092a8b30f5c0d04897917e225a25ad44f23dd12c625885650969515e30284e10dc1515645e8794913f22cc44f5425844a180423f9424905b20b48a95435835e50d2451c6990fbe205c451544da89a4792a29c1970295514612b81db0fb222cc3cc945301a2025ca28545381d25146a1890c4a89f0134049544d82c2454a405c8d110160d92a25d18f28934794a23c15b208d511639d8ca2a8870e9417e53f7835e4fdaa20c139082d50fe2d285c2a87b4fe49665439a872024aa1dc70b065d50e6024815722a550a68fc816522a64fce0248092a75301c4a14479780e24fcc9af47798c5a01c40d783e9012e095c9d487790eea1dc440b8875117e20e43ee8797082e077c09e80cca86f0fbc206543583b60a5c3f8c7f10fa950ce1b5827ca863011c049542f86120772a16c56b0a2950ae24a840ea83b0fbc029941ca85318a49f0935ea84f11ac259535f835e4d7aa12c6490ccd1a5e3a68696a84717942f3802ea84301949ad541f87d20c449d993fd27c34f8441b541d892a102aa0dc19702994fce9f987dea83318949ac426d809e03b49b3911e846f09b411b80a10431505e2468574a82b01949ac54138df617caa08c16122a6065c9c4540f811a059c0ae8163006247948c7915305da4dea442c8bf110a1752416c155231d1dde3bb882c846b22f4457409d809e027411a80b8a81b06bc031935f8c564d7aa05c3e700721002a04d2f9231d501e27794058602053aa01c7a10f7d500601c93cea7ff056c8c753fd835e18b40ee53fb918a)) (q (ReplayFast.packedGroup 6 0x21d44489393264617d48f783ef2675077612780d723e60bc403891cb012a01d49d381e1012a093c06b91f305e201ac88f807525f9035e04a824f01ae07dc8f281dd08ae47e40b2915300924c820eec095049e07dc8f2863907e201d4212850b2851035e04a80d708aa47bc22b91f9084e472c310824f0c524c8c8a98889021222f43ea8621035e0254127807508321f7c0a581dd032e01a488f40d7a396035c8f28621035e0fc404a824f00ea205c8fc934b0a1610949d3863103fe0c048fe879923ad205e3108095231e12ac8fe88b923de110c99186291116454c45f882703fe205c8eb8001250d463e8c7911e81af472c1f88095049e01d48ff8331084a480431891fd01ae447c049801728a5463e0348095231e18840d781ff23ae095c9f651ff849e142c8fc91cb0c42025403a8093009a01248f79153218b110c314479984b24eec0ec40d7812a093c03a806904c24d7c3ec88b30f32024c00b8047029643140c680d6a31f02542fc85fb23fe4d248f74f3b8d961c5240bc24f0212025402493c8881b18840d7840d03b91f7e04a845523de115c8fc8427083218841808095049e01d40a781090c52454a127c095231e1f7c03b881723ca055c8a993f3102e47948c7815f23f2025421384571e7601bc8f9424984920dac127537d8aba12ca9a4c6110a39224e3b18d62902f02540fb87dfa31e472c9a4937d23f205648a9809500da0bc40ff91d726fa47e431081af278e447c12b81db0fbe205c44993b5012a115499191eea78f0bc404a804900f218840ff91d70126109c22a91ef0bf64f1a9e4d3cf27c647fa9e3c82d27914ed604a806d05e201e431081af28a14df604a806d05e2188420a920106220bfc3ef881711264d2c31f5349a31e472c0369349084e479404a91cb00da0bc403c9438a6933cec8fc918f02be479299bc09701a147ee02191fa9e7b048c01280b89e77463c79d809505e21054900934b1e7a4bce30e840d27793cf604a81f723953cee04a82f1082a480430e934b231e479428791cb012a115c0ab91530a2301249e2441588ae0fc42848330864b193434442f1812a4bcc8fc851105e2454c0b281ff23c90bc604a937d231e01d48f992f323f210dc9a4861f1e7a3cec0248109276a17e42fd91ff23de0fbc09482ed05e247949d49337240222f44448325253a1052192c325033205229dad37d231e042404a807523e64bcc8fc843726924bee30f933725f64e4a06bc09701ad14468f992f323f210dc30f93b525e647e49a491d726fa463c8f98437035e187c1f48510a76b22f44448644a6fb47cc97991f9086e4d240af8831283e47942fc92010e3247fa979d37d0e36480404a91f325e610b48f7804d084e4d2c9a4861f0c7e222445e87d5277a4ed29dcc60d283920c60d7861f07d24e4c44488bd0faa20c4a2081dca51b0f2c946537da692074c8f9809523ca4bcc213842d23de01349be915302ae4ed6994918ea6fb02549a5930326f94bce9a592f2a69347cc04a91cb00ee4d2421384b5885a12d23dcc7b906ca220440952f3a5e647ca986c10926194e6e1638128a69702542fc85fb23fe4f0c8f75349a3e609d630f83e904ea1912967c8170fbd105621b861f259e18bc20a5337835e0fa43ea883103ba501c20b530d864e053a981c04926514bce30f93d6a50f06bc98382592691411e235849c9173025445bc04d10ab01cc049482d835e09649a545118faa20c40ee81db082e0c0412b84ef0a211f6e2d6930c8f1b18bc32685f28c53010c99192a523f5143e9af840da68e190a200c5b304db11ac2564095a08e09b421384470876113c8f791f323f20fbc04a805d00c601848e5918f0c724e6a04ad04704da111c8f783ef089e47e421d91f3084e02548eb8f3d1e7610042878057262210342ed85d70c2247fc31484ef0a12142c900918f0c3a22dc36486f9116a22843ed82ff0f1918a6943853c8a1f1004823826d088e47bc1f7844f23f210ec8f98427012a475c287850b010607cc21291cb0c3218a43ef881711261c748ff878b8bf218fa314c3ef0106109431891fd035e18640ee81db06020984288d3f90299143e41690468803411c136844723de0fbc22791f9087647cc213840100ae10342eb9449231e142c9ff4401a89a411a171c8c510a909b682392f32396018c97991cb0c4222e41f882e309de10048fc904727e2454c9dc918f0a1e144c2888083240209b418092cd260647bc3c58628a6074c8c3c5c89110ea1e2ca0752f3a8e24c0a8fdc3e70bf64f1a45cc2e309de10048fc904723e611841f4861f00ca105c41b88751122058c8a99393264617d48f783ef266d18a602b8f3d1e76190c9ed85f523f6103c9799416863f06340d342e3880247e404a91d7208e4c0c9f282e32402187418f81090c52020c0f992f923960c040d7806303ba1f7c40b889328d518a618f82e3240218749f29303080247e482391f308c2019431484f1106e28a443a834b11224be49918643002647bc2fa840c863f411c200945f23f10b8e9f29303012a475c8238f3d1e760c7c9f8915302124be40a6801d00260174041807b033247cc88f88b9276a0b8ca08d3e701714fc620091f902c6411a9f2d3b9231d1ece3d983daa77310048fc815d208d4ec61f49466a60710048fc93f1208d0446366857502221352967c64327b6) (ReplayFast.packedGroup 6 0x47f606b8105220e49cc04a931f26220cc431093c32252449c18885f927d50416082807723f249cc04a93b5009a14f49858408898b0d9c19941df8d4e12c2082c105012a4c3406b93e323fa07fc033931304ae18840ed87d9102a1fd407893b5009a024c00e9331012e077ca1a829507ae086c05e8473261206340d485b709894cc631080f123294c3621991c8a3fb025408293b5009a035c8fe8092a61716fc34751fda7c64fa4998815723f94a0e09a8b0683bf10cc8614105812a035c93980792692109430c81df00ce04142eb81ff28624cf498593a701e2025c986919584ae4a0a0efd3fd230a464c9e1806904c246542fc93bb03b5041619880792692109430c81df065e50c404993f30062013498693a701d6025c9e38105087e453a0efd18927fa46148c993c9278601a413081df232a49f42fc88890c7d49ce04a927327ea5066026945aa82f17d4205540fa7a61912a03d18500d246349009186a7ff0c2497e409f813e02ea8f3d1e1229a43148f353fd887e462a9efc61f00d600fc9ef92f4a7f720544145197a312462c8cb91850bf601a428753f98bf6143a9fac449087e47c2323c8890c8b191c2e28644a7e3183482353ed8b6a06729f2c5a70b854f8e219918ca78f01a49f193c723120c448f553e380d24f1c9e4c3090616465a9e3c1af11e24c143ba87dca76711ec999533b81e203ac85e40d7a652011c0268031002e01d404a814b029e063418093b301ae4f1c88e908b2236187c99d53c781ae025403a9329009a011c00b814b031a053c18093b300924f1c97e93c9279703c407590bd03ea42ea9e4c07506024ecc035861f26b220d4996939f1112033c04b934b21814f1e01890c323da4544075809708f64bd441487930166047459140d7812a01d4994804d008e005c0a5818d029e0c049d983cd009200c4212862923f24d242d98619096611ac06b908b22364cee97a92a52695035e03a83012766035c07590bb218201a49829157a68e4d2a06bc07506024ecc59080d70696478423d90be81af0cd406b832b04020a1c15c8aef153a0cf408d8b112292455c156933aa7674c449d380eb012e4ecc9dac433087e47b29d9c42523f218649868069260a4ebe3ec939f019d4e9e21f90c0a74b4d2c2fd804311164adca1553a386024be29cec109275e00bc23884b2a71f0d2c0a6536980d24fea9adc62103b54d2e2fd8640a69318c4212533b84c233e2998c43323c54c7e219911ca62710cc8ea5311887e446a986c43f238d4c2e21f91d2a61301a412b81db2742035297ed11f27c2472a97ac47b264d4bb639386cb0e494ba641c911ea5ab0c9c9b686b5259f1c54365872689e3187c3228889265a4d64997806b224213c489452c18ac615ac257528788f600fc2fd92a7264d4a0e06893a103b549ce224843323e9480688f862d04ae20e641c92cf03b547be2ac91eea3ff169434751fd886645428fdc89f0d3147e631c8424a3e7195435b51ef8aba12ba088d29102211de607487789e7b01a49d148db80f64e9a468c621274923161cb9272917f013c79e482d8c4220b2287c6210a1d22f631293f4917701649b448b580f64ba2459c07b25f922960d992d4914302049864895886e0f7a443c05f27f5220603193f690ff0fbc9e5487580e2507a439c3e9276521c60d6930a8e8f1d1c245418782ea061a0c7c177031d06560bb81948e7b1cac39e41c1835a07020ddc1ad037506fe0d681be831305d40c4418b82ea062a0c1c175030506160ba818487fb0f9c1fe440387ce100a437c3372505064e0bb8192832305dc0c841df835e077a0ebc1af03ad105e1f4841683b706bc0ed41d9835e07623a8c72d0ea1208e22191fa8f8f208c3e347bb90461eea3d7c8230f5d1e8e41187a28133220404c486d910221fa42dc88110b5212644088488f5b22043d6477590ea1dd241bc875106d211e45288468f3f22943cf483f917620fa3fdc8bb0ff52036462880c8edf23143b74107918a041a421c8c51085203e468880e90032344400439d91420e72435c8a111b5213e45088b4902b22cc4274791917e1e42008c8bd0021192e44a864a8bab221c2ea455790e6155a409c86f0aad20464388556901f21ac2ab480d90da155a1cec81507390d9640983648f4b203c1b2478f90220d923b7c80d06c9041e3d2810681331e3c04c40118ede00423bac775002147960359418a3af020c9ce51cb80e24ff2198c3f1066107ae0d981eaa31f06c49c741bd8c0606f2282c3f50a09454e3999308a23f01c49ad475b8b4e1d6a45cc0412661209e3989312902f0fbc98847df87de4bd236ac7350da908660da82188eab1ccc3aa47598e661d620e8c1b103a110261f78408881f0fbc20746578e6e195a3a2c7310e891d0e39887428e831cc43a0442587e21092162c1b7058913561fa84d4833b05f40ce47498e621d22205c3ef0815101e1f784068fab16c4a3046298c6a517211bc1b5046d12d61e7931e81871ccc0614413810a4b02178c3ef25d9077631090c481af0de41b9832a812b077421380d723e60fa430f809509de104c41b8875049f2244322409581ae47cc1788071239601ac88f8095049e01d40cb92fd03c205320eec1dd09de035c8f98095049e01d431491f9269612d43ccc61f07d24f64209462989de025406b91f30c3e0fa421b8413106e))) (q (q (ReplayFast.packedGroup 6 0x109c0ee882900ce033c13a91c883bb109c22b845503ba4454890911b00da18842fd932325e61034447912910d21c64299912683bb07748e191cd112b03c408241dd80ce18840ee91d923a617ec99192f3081a223c8ef88690e324774299c4d90b7604e4299408f800a035c04780948983455c9b4408f8402109c04784c110534454986911c898320a4067c1dd261a4752047c08f0122109c22b8455019e441c88a91212236188486290ff02124be41a18128819f033c8c291c3239a471c07886451116223495b88151046131c8a485b725f20d1c0d540cf83ba476406791d283bb47ec9b440cf8c4201a42fd9323218a1034444830124fa4da48c392f92295001600281ff01ae109c0679115223201b4310879506121f7441b840d084e17e42fd912722364f0c22a912127624472067c00503fe035c04a80cf238a130430f91c908ae0772260c1ff238a22548e385fb00ce109c3218889265a13049ac91c8898307fc8e28895238e17ec213864311164adc97a90bb111a205422b91cd0b7613042398479239e08fc05f489588b207760af91cc819f3cec0ee81ff23c217ec7998f310c42019c04884270c861034979888b11120c048f592b724fa4cb497a81db223e42fc13091e323d2115c44a8635019d0776033842703b93cee0ff842708aa3cec98691e29e77019c0eed1fb0f29001606b8095000a441c88a81dd223a109c9864f3991123c26996911e83bb188422b84552242446c862932321fe222c95b92f527de422a002c0d7084e0254002918503ba46343a9d11f265a1b46444823d884e19120eed1850c4201a40ff8f071e120244213845708aa46448cb918b0c6a49cc8629323060244dc44592b723264bd485680cf819e0492085c6d109a9033e012810b017208f49f3800d05ee1d4c79d400581ae023c0488427000a07740678f392392471c03590c98c3e431e9ac932d11124d2a79cc62100d23ce40a78301218e4c1279cc069004a05fc0878109218e4c14180814d261a3ce48f691510bf6010c321888b03324adc9f3933308e602f2863c7dd24fa20dc444911f269647b2067c1dd000a035c21380cf10534f1c8e440cf8c42023c21380cf060220a40a740cf80d2033a414c091084e00940bf810f27ba431c180814d261a3ce441450c780d2103498285f70fba47dc41b911e83bb00140ff80d7011e0244213845708aa07748e291e100d217ec44a8109029e4306180840c912b18848f341dd812a07748e6816527de45220eec0690c4207748f885fb24e60c040a78643004a042444590c122aa4adc021932683bb01a40b281dd112a49ca0eec1dd2746453a860c47308f202f411f9202912b0c040a7814d004a05fc08781091daa20a60cc941083bb1884067d1fb260900160ff80d7011e109c04a8005112a077486080cf23924f7c8e340cf835e033c41483e723d9430686190bb2182447c2fd90bda65a22249c94829812e01a431080cf23da00fc85e41dd884e023c22c81dd105122568f191c5019e42fa414d1f5239a033c86341dd83ba430c85d806b2752187c88f88bd25fa433c99690cb060218bc444814f112a4f6c01590cd2192193443f41dd81d60412067c069012e03ac88f92fd106a0c049cf814d031a033a002c1ff01ae023c213809508ae115489180050212053c18081dd275e42ea0eed2f500774adc4458644800b00149c491c503ba4532002c3e7239a455486381af00d200ec075809725ea209441480110f26045c002538982ca452484a8621250d448e8f091f102ca453c0849389029e06341809122a75f01a4939c5fb0819448e8e390c100d2188498280eb012e4eba85ed2f5104a49f4008930502065012082c5bb2796131a06bc09501ae041489190bd220e01dc8fc911d00de07d488b861f0c8a222c444888d256e4cb440a841709e64484a18908b01ee4bd488d804d0a7a10242db84730991213642684c2a17b025406b810522464f24033807723f207dc0fa93e124e647440af91d90c3e50c49ac90bd10664cb495b888925ea474c9e193b4a7c349cc8ea52f5807e4bd29e5c815111a19129e4c07723f246349e3c06b04e94c461f2836906511816302942aa4e703c49395309a61230c40998d78a61304e409a8c1ca3f749f43235123a612035c88a81052622445c8918094a24b4c149f08416a247441c892911d0c4247ec88f80f7265a422c444934b0c82446c2fb93b92245449603c9124a66304e420b51fba4e6441a892c62100da0cc49a49129224a4ef412c882d0fb2171c8fd5311a612035c0829107222a4c4488e81ff27fe4462988c06d066244a446881ff22314c26984810501ae0254988940704024cc407891d52386187c88f8875265a477c4448719276b47749d3c5f90c814cc69399406a627130c3208473282d4c46984810501ae4c440ff810501ae02549399313008e024c00e931f0b661a3c05d531f83420a9c05c531381d64f2c86193ff217d4c468c69185261b503c88f530980f2109430c9349020a035c04a9193261a07fc984530d80f24d2421286192326019c198832f2862024c026930b01d64f2c86090cf27f242fa985cb2502722c02984c0790126011c99d9273964a04e409a8b01156a47f62d983cd0339464e8c2919300d209840ed87d924fa227c444946f0d31041604a810523fa445403b91f9263d) (ReplayFast.packedGroup 6 0x44d41f88075025e4854994842708aa495493385fb0c421904943888b21fa4adc04d8f411046482c8c181b124f504be03a809303660fc403a842708aa4954933864511164adc41192f523064dc487e40d380ce49a40629329084e115492a85fb112a4854322888b256e4b9c4119183021207c441a406780ce498403c80d3025e43f40239107238223f49344067a382034c89a806724d213cc13d921503e2187c21b920b082e17f485e427b89e6019c754922d04ae18b421b8839082d034e09790fd238249a4592920b2186109c88e921503ee17f4069926100de13cc30f90bd082d034e0d98427013601cc02383f108aa49547a0861b24d613c413d80d2a23b109c592920b223a498422a92550c423d0288ecb25241618b478488891d49430e09790fd00e650c2845c25911424982592c1fd218504be8e09269025e44d4592908aa237012c049508b80e6422a87fc60926564abca154f3d887a499a592d269084e4704754922d11fa48540af923d03fa482c01e82210bfa18843bcd2f110e104be8e092691d5248b404b80e9025e06343bc921511fb07dc86147799d5248b43108f3c825f2c942138ea9245a03a404b91c100ce49a447e92610a3613cc0af8abb247a04bc87f877903ee485287fc03d03fa482a47ec0a508aa4954933849b07ce00fc23d92f511fa2adc412812f00212c96754922d01d2031405291c124d2446c87f91c1164a057c294923d15760d2c0999282964b2c9409a8ab4a2374704934911b223a057c985834b24794476754922d222a0d9c1b983d1078e092c2948acf162e0a2c570511ba38249a487fc51b00f2422e049804902b2460a79fc37304953aa679f90ff2116460c0ff81fb247a482c310932525de3aa288bc5fd25e143fe87f92668f2b513c3ca8075238143fe2138433087e4984a0c9254a117422c930807921fe49a422b93f2a117422c89a806b03ea485488b93f303fe01d40fd923d2382482c2fe91190866499a88cc3090819445e87f926908b24954845913500d6109c86450ff8092422c89a90ff238201d4084911724c201ac049842703ea07ec90a920b0bfa4bea88bc51f00ea422c0fa91078126485444ac42708aa225287fc1ff2187057c91e508ba186495484590cf887e499a845d0c321164952861d0c303ea485445b842708aa498479c8ea8a187188479f508b83ea4854845862121fa3aa444592b725ea499a845c04724ce07d40fd9215241618848459255087e3d02845c0732116109c049508b8bfa1884039864111123c24930845501253d0602285fd0c82222c95b92e726664cac239821b27553cfe0fa92149d5307ec9058ea58bfa190a450c4ab24d52256048925524d244d4260922d00d217ec31081ff247a49cc86286430612460c44591c125ce04240fd8835a41601149cd81be898318842604811884e114c9a592548943200c18b449b8936157425040d783660fc431c80d501ae4b4a404c5fb28ca4bd234cd2db08d6156425645938c3e10cc9ac8835265a2054444931289e309ec263c63325a5035e017813f01c903560f080e30299034e01780e5057e023e1e6832c800b035c00280d3011e447406a910708ae44840fb84c6867f0b1c00640d588ae115488d9121084e0244322888b256e208c99090fe811f034c00280d7084e07dc30f864511124cb406a9121020a023c883410580de4ec2047d121084e023c27840d581ae034c002809501aa116488d842703ee44640fa91170c8a223c404888d11b22224996888b256e0414883806f04e9041607b908b0c3e109c08284bd26b24b849f790ff09c2449c38b9129265e047c19f44a78dc617ca19fc3d90ed61bcc19f4105a64e010c9f790fe81ab034c06b8105223a129c06a44c782be446206ad10700de0352253c0d3020a44747528ea9000a074c06b8427012a07dc0fa9119222e19144458889111a4adc99687f5102a129c890845922364bd425886950c3e4cbc9ac84c709864b842cb857b08f211d4266880f10221f843f683d9052e0a64106823106aa09aa253c51f0e4a023e88c88a1011d041606980d7084e025422b810522410c7e1e183e483d71f943c741dd8b8e1a62069c0d301ae01ac06ac42704e9034e06b80d308ae147c0ee8005084e02540fa91d501e21914445888d256e205497a84c7218616dc02380d481a700140fb914f01ae109c04a80d323ea22548ea40d5a296068c2d984ae81a7035c048800500ee18e422a914f084e025406a81dd23b203c43228889111a51543fa8815098e130c2db847308f2480c069825104b6481425184a7063e07ac0d1431fa6da482430e831f2642455218fcf411e7e4e94270920702221cfc2c940d3852e034c1eb831e81ab025406a915101e2433a8a5c46b013d07ae0f5911481ab0fc40d9809522a203c499d91d322ae03548ef861d218a4fbc8a55157a73a476c8a5861b21894546082809481ab18e496a40d381aa0024069514f83ea00128a4c84d26b144de2b48573095d1a6612d8698a247178434451158b660672867d18702be47420d2c5b70349433623c9326a1974fec26141dda196115c0ee50cba3ea11548f850bb8b52170a856c46b092d3cee2db81a28927124c20748698b1e1d02414d1ef287d14ce0368794819f203c3d8408f82ca43fa002c0050402035c04a80cf011d077622c91ec819f)) (q (ReplayFast.packedGroup 6 0x188406a80570612470432181090bfa17e490587d324d92206404921500ce421c89a8621049e1e1493e8881232e48b206ac067210e460c8a5918300ce421c89a9003232648b440492150c42019c8438035226a017c06a808d232f4eb44488641232b17f40fc920aa327202490a8067210e00d489a805f01da4da43ee93ad0113022404646cf8d9e0b1244ec5b10eb1202606a8067210e44d402f889d245a03b44049255007246328a4c86109ed20268a4926100ce421c89a889d245a03b402f8808a323014c204480981aa019c8438809231b09ec046480981aa019c8438031006e482c30a880922af114ca1b514980ce421c44e922d226a03b48ab914924a9455e30f8067210e10ec44e922d226a03b48ab4809a4d209ec404514980ce421c02f90c72416187c21d88bb08e64524933480980ce421c046803702ce2024905518b8bfa2282863c61f087600dc861c5fd01ad195632a8218913b44d40339087113a0224033908700be07b49058037011a400e0779266913b019c843808904f5124e1e7875884f74eb413d424f8066017ca044003849e124c8e080d5000643f4935861b00ce421c44e805d00c6017c0329215226a4984933928724aa401c93481972005401e285845323f1400e033908702c6059c8c1923d063a4b3244ec0d500ce421c00190fd0066023407a9266892703540339087000643f40198061113a482c127808d02b603cc249424f81aa49ac30d93ad049d3aa630a8059286d227693580d50bfa019c843800321fa018493385078066186c07a80d7a706023206ac0670112421a04ec5070a0615d2001c067210e000c044c44d24cd000e04e920b0bfa49ac30d80892706000a044c067210e0174030806300be02248e09215226a431c930819726ea09bc35f8b2908320352001c00300ce421c04680d703bb48b407c926681af027490585fd0006431c930926b0c36019c843926701de190489a888b111201fc973927d10e206fc10d82c7117e460c0b08811247a4dd40f9918a813b000c0339087013a460c06b913500be0774046816101da124e91e81f92459077606b913524d6186c3c293ad09262274448922d03ba1902408c067210e055486140d780a2431c930809b013a460c001918d24d6499c03f861b00ce421c14480f90d7e2ca420c816324d2204444893ad011a018403191c101ae4852404c1ef24790276033908700a2431c93083f10362027489a807f013600bc08491c100c2000c404808d0f12205493384c308e64d9a404c0512322499a04ec0510006202404e922c9013019c843805f24d6186c12d80ed011a1e249d687f511220a549a58641043649542fc918f05e649b204ed007200608e404e88bf05de0b94404838523820f740cc81a08927019c843805f24d61e1493e81ed242a0346130935a8007431c930926b00ce421c8039003000200c40018037007200d490592552306499c8c88493226a3aa40f6921504c203449d0935a9d5349ac30d8067210e48b435f91951652485422981ef1d51124e30a809b00fe4bdc086849309514646033908701de03e489a918da45a08e49c650ff82120ba409150c780ce421c032926b0c3643fc02990c724a9462e128935b242943fe87f8411096143fe04d8067210e0194935861b21fe00dc90580bb271a11cc11c9267245a03e48a450ffa4ce019c843806524d6186c8c393450bfa03e4905922d03f243fc91e51878c364f5a8c2c0572781455e01c9344a2ab181c45044a9894a12a28a8c62727a1453e3049332a297058491e51298c124eca893c625006603d49a2512188da195a88ec2b90659441e7848784a1ff026c033908702b605848e09183032e013c98f50c3832e47027a0c25101c93cf641b93589d5348f40b392689013019c843815b02aa48f417491828a2316dc0d5406780ce1444404926100f2115ca1848098c3e3aa49168f3d101201dc0399215226a4da493e888921852026288804701263cf4033842708b2499c92a90bd10123d0444450c3a4ce42f621986408a23144487e508b902a130a288c511247a3aa491681fd03ee482c90a85fd0442188445087c90f9a4b9c93e87f511164da489a926701ee190414a843321153d067849214901310fc40448a1807a0884995479580da0c2498245119d5248b4288921500ce18843ca926108ae3cf431f888924fa4da4450913500da12ac8e0926b0a1609640ec830111b53cf603385fb0bf249549e1926c914318849b481db226a096445047958a224854310806700e23cf492a93c308b249b42fc93bb0f293cf62889215164b01c431085fb085a4f5a288c0670a22109c22b845924c2499c92a861f1013202487e90c900d644d47a081f1241523f603790c8912b215c409451183e2482c44a82d30a22460a44ad3c5009a012c92a920b0bf601140df92e71116433c3224839808a10b40df92ef272520be14a934d0c891dee2ac851884f7224432240d3905e1dec0df4067a4d2019c06992611072482c30f84370bfa09ec44a923d0c86222c44492e7265a4c948c18109273606fc000935884f73aa49168031009a0124023827b24a922560fb8835242920e6069926124d220d40f89214906b10dc98640d3a4d23aa491680d3006201340258049008e4954905827ba30643f426d82211e7a43fa097c42721fd034e033926901a6) (q (ReplayFast.packedGroup 6 0xdb41bf824b0ae605fc2b0818103624bdc017849f1ee211fc4cc8945015623fa3bcc36d06fe092c2b9817f06ea15840c0877911ca3cf413e8f4103624bdc017849f07e23d5c73f8e751d163a3c034842d24013d5e1128fb313193d061ba836d06fe092c3bc8f3d04fa23942b9817f0ac206047ab82251e82263401783ef093e3ece4cb847f1ea2095c75b4f579cfe39d473e8257044626327a0c8e5044a0db41bf824b11ca3cf43bc85df0ae615a42b0849d095e265c7a089249e7b23941b6837f04961de42b98561093a12ac0bf81811e7a08944cb892508fa0fbc97b8f571f9e00bc04a862d00e2177c0de840b0f92109c9bf4f3d82fe06040be8fb31cfa088c4cb892507de00bc79e899e9f6705fc0c0817d03624bdc017892514823cf635380e4932f05fc0c08997133200ba492c92508fa11e474549259d2611fc7db48e586da0dfc125817f03023cf40178e9b03623d0c11089251f66265c05688e49f6715cc2b0849c9e8315cc2b08f41093a102a7a0c45504053cf61b6837f04961de47ae83f11fb201c431683ef1f8210b479e80710c5a06040be87dd26d2076c7a08ec28ef315cc0bf8561030206cc01783ef07e2127c3bc8e9b1f823f6401f8fb31e8607c473280f325e7111c30f93449f67088497947798ac215cc1f7849f07e2263c111860313323ecc7458e8f008a187c21687789f6700f423f822307e20fbc7d986030c3e4c2e43892e7111618fa4c7c98f044a4bce4cc892925e302b4474498f82fe39f40f781f11d0a38bc0b081251ced20b674e8e9b0bee0db41bf824b1d0205fc1ba81811cfe09fc12c898d044639f40d892f7005e3a2c1f88e8f00e210b4416498d82fe06044c7898d005d4bbe1118e7ca5c306040bf92f71d16186c0d992d5005e0fc4747842d03e2505471752d5809601547178e7702c207bc7424191826a0642957c0b1031119ae33586770be54a862d7870b028e14620efc41901c6077a941c8051039194e39b86530ae949ee2bf90fc828b05040a2802ea4db0bcc916526b87de0fcc24b48838cea19a42f947a38afe49a2119c7a3110508b61198359045949a61cb80ab0311499e11182e0a4c3160c36e873d118e4956266852509cd48161c5828b240948f62f486eca45b184c0e852158a9e11d4272520b8dae139a142c7030b5a1d62140c28506e60a02904c70322a51f5638187d4a40f01fc2125205841a08ba901c67b092d47ee0f0832ea3eb1a948fa51f78b4e47d61e992d68fef20043fb51f18b1e4ae28f5c6dd05b947a61d192b8a3cf18a48fc832a814711c40514881872e220436e87bb119a47428f1c21d05b547862d89318a3bf1c143ac51dd8e5a1cac6f751db8ede200c18947ef8f8a1fba8ecc1e104fd47560e98200a3a71fa4133485b85ba1fdc3fe880b10b6154c27351d18cc2161c39e51cf810e08128e6c35d05b9472637487448cdb19e433685f2a26b0ea489a51c783860bd28e2c70b0a31470e15c82f8a3831834a1b41e583ca0ca28cec3a9232f163c3a2519583a60c528c9c8050f8144d62c79134a3071eec42e514b83860bda89ac67d257144961df83c1181143f608d8186a19f4a8416e508785fa412e1bc8246a06f0dcc12350058cc22fda801c2b3101522861688230909b213424148818722160405881210315213642387b69063218c46b48118f421ea23f0c1e104f9035606a87e100e201bc81b47e181aa412c036903e81ab018403180652339022630488a080cf042497b40038112000c033908701aa01943f040d58112000c3f0861f00ce421c21d80d5006a460c9ac8067210e10ec30f88371122204490593a72295035603390870876187c408920b279a0352278c6550709077603e84f081ab019c843808d03ba0224033908703f207b491e921502b605848e0918300f60352408c5fd110249844188810906717f401b87870f0a4b9c93e8871037e4d6c1c8820d109920c6044807b238201f490a8067210e10ec03288309023019c843888124c210ec30f80650bfa00dc0448003268a4d64933883301ea03e497390fd245a21c40df809b04e6086c16380e5117e20448c15001806e03cc3e5918a910302242558002909b1884031935b260a0acc1db82670fda1e3a404c5a70eb11f8625592608c0b138430240d5821218b4033908700c602240cb9453259a13bc1809124811303540339087226a017c044925500721f8404693ad11224d2c404862124291f863f0913481ab022486792548113202490a8067210e44d402f9001200a220406a920b006e097c04487e180ce400c843425f8bfa00dc310805f0f0e1e14973927d10e206fc443935b260a0acc1c8825d04be1f4e40587e1045d0356404921501aa015c3e9926900ce421c89a86151176455ca1b847324c2109c933911f01de21323e9c067210e44d422790030fa6035402b8067210e44d402f808d02ba059c01b91c1247a43fc905514ba4da0bcc00647d3901248540339087226a017c3c293ad24fa2244310844f110e452c982922d232a1f4c91e514ba75a2244404921500ce421c310844f0c85220606a805711024f0493685f900ce421c89a80e70066017ca1b86152416452c3c38088a297019c8438033067f4b9c19f81be9103202490a8067210e188489a8427049e1e1493e805f260a4eb444887d3110248f23e9c809242a) (ReplayFast.packedGroup 6 0x1fcc9798fd909563fec30d92871fc51fce030862505323f0474d84471d86093c3c392b725ea3f8a18ed1291fc50a660188059009a015c7a08f431cca3bec0b18ff302aa3c8443887c924fa05fc0be81612732052c7d083010a160c747ec91cb1eb9045e08e8b7280c30db41bf824b0c4a018408b82250ae6158414c849d1cb611f43f94299822e15cc2b0804d093e20bc02680491dd208944928298905f15842b9804d093e0124112847f05323bc43f9c0f715950a665b9811d1935045e0188e2f009a012c7458f411cfa21c43e892eb219a3a4a054c42d272501860308625006205fc0c08e9301f202a497b8e8b124a180422090cb266502a60308e9301f21894018817d1e8239f430180a90f9a1fd4a2c829881533d049958e7c80c303cc11280610c4a0db41bf824b0ae6158424e81170fe611f44928fcf00b202540d6918b0f9212ac75e805f015120b6255845c822f15cc2b0849d044a18941b6837f0496045c3628ca0822f0194079847d124a01648638094815300c45658a9511ce11f449280a900ae004408b8ef08fe703cc112836d06fe092c2b98561093a2b2a3f8c76119811de608d8b728ccf138464d429391364bac999406186fe0a4c128862500620db412580610ef21fc43c482230c064cac3e688990cce39a40268fc48ccf1e2430182230c92199c416804d12491fc61b6837f049609443bc85730ac20fdc24f87f10fe620b671780f71cb51fce0258e7d01ee02523f8c6010062088c99587cd0fa2226497587f11d3a39a423f804916e6228c20147f18c020fdc32489250ccd1de601887790fe238bc026804b1d163d0473e8601052a4cac97387f28fe3089414a87f3112e4b9ca1281bd0f131e2402c804d1c791e26728804b1e691de62b985611d3a39a4112804d093e3f1423f8aca80c30dfc1ba829304fe0944312803100c23d043bc860326561f343fa8789052901861bf8375052609fc31280610f1303e40798e9280c301540c0817f25ee0944018817d00c21fc43c4882d044a0a543f98897284a3ba40aa81611e2a3e4c18e93988f1302343c28789265a1fd414a822525c11fc61288e9d1f8a0894223882e80c306040bf92f70fe20184032818102fe4bdc0be88e5125a052c0a4898d063a3bb40b08f96931b018449681ef131a142c0b081671ded24b63248e7b125a3c524c6c6491d0a3e4c496c22508fe4ad2472ceff02c207bc7d247f180121fc4416ce8b08823a4a3f8c225052a1fcc3c8892501691de67a08e7d1e8a03cc14a87f3112e509479a80571da605fc0be816102aa3cc4783831d02910a4e312836d06fe092c3bc8f41105a0a4c472892d1c7a03cc4c687f11e5526363bc8293125a239471e80f306da0dfc1258625105a3d04018898d25a600c471e80f304120c747838061131e023422381551e6a015c769498f8bee19243c388970cce11f404a498d8c3218e479b80650bee10ec06b492d91ca0a4c1b6837f049618943bc882d1e8206040be81bd0f9a1fd4496898d01ca38c24c6c8e506da0dfc12586250ef220b43248f410c0606f43e688990fea1994079829901e63d041b6837f049615a41ba92d70ec22b5a472c29306da0dfc12586250ef220b47a080311cfa38bc301932b0f9249f44728e7f00c64542472ce7d0c0600c499592e71116186c32084470876113c7458e8f1d32015c8038e7702aa39ea149c36d06fe092c3128779105a3d044728e7d0c0600c40be932b0f9a1fd479e8e7504b6516414948e58ac215cc312804d093e0db41bf824b0ef220b47a0818102fa23940de87cd11321fd4a12892d01ca3ada496c25b01d20a52472c04d030205f479a847f18ae096c0728ea6905b3d047a286031d3a15cc2b081bd0fa24bac416804d1cd203cc24e8fe708fa2b2a416ce9d006215cc2b0849f1f8a11fc5b99333080620b473480491147047477f482d88823f9a3bcc62506da0dfc125857302fe15840c092f700aa127c3bc8fc51d3a3bfc23f822516e6072408d8c648ef315842b9818102fe4bdc24f862506da0dfc1258055009606040bf92f7006207243bc8225105a394477480f311463d443f8c2590c4e018c14a87f103b5228e0c0817f25ee07bc0b08f92905b089423f8601284a2dcc632889b25d64ccc2018121088e38d23bcc649009638bc3bc92d51cfd1de612c862700c6228c0ed462586da0dfc125857302fe15840c08779134206c40dc92f711ca00bc24f898d0c4a08944c7882c8c4b0fc42b08573093e0dfc1ba8e9b1ff63f047ec862504fe3d7412c89b1016224b2312c625007e07c473280f3085e01940469463269526361b6837f049626840c0817f036200bc2b0857325ee127c4cb89291eae0db41bf824b0ac215cc0c0817f13424bdc24f81b1005e23940dc877906ea263c13f898c93431de41b6837f049605fc1ba81811d5e3d04755827f036600bc35f89a09eaf4bc474d4eab9e8226364c68f3d0ae605fc2b481811d5606cc01783f1096d3d067a092ef1d353d0611082251e853aae755825b04ae3d82755c5730ad215842b78eab04b23b1a79ec18102fa0392757c77906da0dfc125857302fe0dd42b0818102fa3e047408f851e5e3cf4113849f07de00bc0d9827f1e92263413080e51d5d1de61b6837f049615cc2b087791f023a04472849d1e7b3cbc113899708fa3de2472ce811f02))))) (q (q (q (ReplayFast.packedGroup 6 0x249412882711066390247ec31d2772315a43fc0090c9a0db42b0887f07e223f42fa85df0c1a183c0938e51063a38f46f58bcf0c8a011444592b725ce4ccca158871110206fa47ec87f0012193425583f111fa0c74492800906da15845948a2b1342049c3f9850691fb00249dc887f09561934492836d0ac2396c4d08b290892398438b85090e361d149a4868b010a08ec102487f8012100c306887e8807395c4928e51080617ec9c988891e123904a1e88fd1c7121fe1f780090c9a24941b683750ac20dec4968a2b024e21fc2f9868b261e0a6c35b415380f6054a62bc9a1266e38ba419c071106522f603888bc81a7181416c80d294330114304932a9147060412080b8910f008c9ae48338c5a4ba23f9c689016e1a2a3eec11f023a2a5a3e5c11b03051e1e9ea93a68f0b17ec99947778e8a1a2a283c1810a0d02d602b80b48e271c4c19946278eee515a283c23f01710dfe0ac8f9c852b05fc0c088a284df0db42b085d90d1a182c3a2425f82fe06042f585ed005d05ce0248124827701f41378f3c812f04c43b9400980123f8a01bcac301622bc2004c5730ad204ec257829500123a6c029803708aa516a01bce65089a0a541f780091d36014c1bf84c11eba399409d8ec300be03bc04b8f43006e38b40b9825f011913060bf818103660214017437f827644da14ac5610ae6125c7e0813b1d86025c7a180091d3603349b2821b008e3994077844100be182402287cb265504ee14a813b1f020bfc03e8f5d1fb204ec7c082ff00e6399421a807b1e4205f49ff93b71f410bfe2b98569030205f4072827309590a560048e9b02763e04066818102fa01fc14d80e48277025c0048e9b06fe0db41448247019b15cc2b08181017e02e40298496812f002474d857302fe15840c08051012e0a542b98569095e002474d8051030203347c08239017103360398e65019a3d7414a8fd9027603e4883805d011a00d49f48efa852b04ec0668f5d00123a6c02885730ac2060403f8ec3052a3f0424b80c1047213047c04295810601fc03c8e6500ba3b0c0778f21027603347ae80091d3601440ad8fa103f23e0412b88870fb21f743fa93ad052a023410d8035231e0ba477d413b82761134732413b827601e42198fd88277002474d8051036205fc0c092f7005e0fc47e084291fb103362b98569027601f4066413b80123a6c0c080510ac215cc0bf8097a5ee125c9b24009814a025c76182ff0276141c7ae807d03da002209dc2ff027639942b98561014a1274213844105e23f02283c13b1cca03d40198063011a1e14996927d0f0e4adc17f80971d8605fc0c0862125ea4c147e092f700fe01ec7ec93311e410bfe09d8e65006603d404b8e2d02e63d0c22685fd05fe3d740318507011a400441942ff812e3b0c052818102fa01f4004826f01c907ce031808c8277025c76185730ac2029424e856900e6315c004827304de3fec7ae84ad02763f0431381d7887e4a1a04bc0971cca03142b98561014a12741bf817f06da15a40c084af07e201e409d8fc108f60bfc0eb81f3005e012c12642ff8ae61584052849d012e39942b480c5095e04ec7e0847b01d6109c86592f483e715cc2b080a5093a025c7328569018a12bc09d8fc101d610fc3e841d7887e286209dc079009a1fcc22a85df0815025e04b8924819b02142574097819a3e8404b803302fe11340f6824f1e861e1c2fe92b725ce06fc8949325058e3f0497f8efa819b07cc04bc44d049e4d4404b80eb00be3d7409d8f210066093c3c280cd04ae3e0417f803306123e840fc8e471e8504ee7ae805f089a093c3c2862124fa4c141808785265a05fc0be911f1fb2020c0a440cd835e515493e81db03ae03342e6813b0021391e22686212185323e2d0819498af06040be807301c92b2e31a84249363206c1ed49a1934226c407380eb1cb526c671780ef1d2526867188e7501ea3af24cbc17d0341263e1a783e4931b10d4893492d9cae10cc72d492586da0dd40be81a111cb0d4c1f248a38bba177c017489b87b227ca417c3f10959209608f92608fe705fc0c083ef009a00ba3e8cb21153a02c456447cd895609fa3c9c69509591de637186d48e93055478d46678dc61d12312cae5163618061458ad28bd3015493644039cae10b4728431d863a111c2268fb6863b396c21f8e5085db17a4348429980ca105a0e0c64d26a506f60bf817d0a16052a08bc61d0c8502d60bf812480c305fc0c0942280b7178434840098c4a01847c08e8100b63dc402c8f2f044e01347238031037a1f343e88793275a3de423e80f5089a02d4004808c80b701847408f810c4a180423f805b044e3cbc02580551c8e3b6c08b81631ef9045e0258e470062111c999882524fa015476d804b1c8e05fc0be815502c23c347b59399029607bc180850b1e92472c7ba405b8ac215cc1fb849f00c23a047c0847f0c4a0db41bf824b00b6012c02a8e471db6045c0b08f6a822f045c76d82eb0ef2319208bcedb0cce3e2a02dc5610ae60fdc24f80611d023e0423f86010c4a0db41bf824b022e016c104800d05da1d24a228f8a822f3cbc5b9803100923b6c08d81c10fa24bac08b840281132b245b880ad191d018603086250fe639940258f4305323f0474d8031011210fc7f1408981121f44975831c8fe7018431282991f823a6c01880f3088e) (ReplayFast.packedGroup 6 0xef47864f9d81563ba47cbd2051f271f943db4f8b9dd22ec27c2c5b10d464b5a388c20d0e223ba27c0c7e90f610c6609683189efb13849d248a581b600ba03ed36d114a01f42014f7983ba2294040819c9eeb02943c44f7186f20dac17b4f6b857a1b52313c6270085207e3d6881e94ef29dc53d85f29ec30af4372930e9ebb0f4c07192ca8fb71c0c3ed446f88de195a7abc6eb0e413d461d2928b253a0af42f94711a3a61ec2387c7110e1d03362b08573019a12727a4c05308c53d1609c84fa9e870fbc1f8845a9e83032c0ca4df397c613246f9424d849a0bf279ec385253a084c2f9482f87e620ba79bd27907b53cd6029840e9e5f00940a74f21814208623aec5b507aa1d7278dc6b10be51c3e38785f29e2b1f640d44ec38cc23b0a786c59f03291dde06587769dff0f341c24efb827a167c0c94eed874a070c15490868faf0aa43eb4ee98b1649a276dc4050c2d07a62f98ed303d20caa126c37904993b4e37f87090be53b0e057822e9d7b1a7435085f2811f0ae40474eb783860822757c5ab09653aae21482789d3b16944514871878a21c218dc42d0635097e227825e80c310cc0304e9b8c424f6a2a1c54324293a6621991869073182441c4e8f8c3e42f2745c42d2191315e2358c56906f165c41b4e858bf2045a09dc607027518061478600904b0e5441241918b3e0642740c39321f939fe03d945281a3018c068472f80d24fda325c72f0c95041e0bc8106813305ec04c4e4b872e392a73ec5a5284d39ee2d2892c902b0e9c40a478987361e22380c5b10e0139de2c690469cd301148a74605888a5002021c0430c0939961cc91d09cc3015c8ab487380de21ca6f3c5b31bcd0cfe307833e837b18440de4e57874647c2042c08523f1394602c918e8f1b0f2498c878d0eb1392e2c492ae9c8f16243d992ae9c83160c08e839b030d38f60f0938a9c631bfc384866a8927169c2494e2f87160a441ed4e2d8b0a49a2264c5890991379e1e880e30339315e9f8849894571a9406149a1828e47f2496c58d0b8523f698b8192914712cc2ae85c290ff167c09a819290e30a9494b83e4906f148494747e187961f82419c5b507aa1d6240ac6e90e851f6635180c28faf0e941a881c32096452a3c4c58b03111c0635787010ea91dde099818e8ee31c0c3aa475387920f540d044c1898212ca343c687104d186e35485f2899302b40c444c1a6ea01fc25644918e02504a211c3d50b6a030c3ac869f2825100e1ea93ec86070d8c1d783db0606098a19fc0510482074218ec48d092215d218dc61f0bf64e4c01c888b11124adc996942b0a4a0a6218cc31b06ba0c62137c06326b5097e2fd92a7280106f602b840e830301d497c413b85b206fa01ec925007a05f415681a081a714e4392406180e2461a01ec0d30c3200f472b806100ba24b49eb803d00c224b402e80d3124a17f42fc8e3d1cda07e40f68e4b1c82132431788d11ce10186492803d1cae04ec06980610c32396c2198180827701c40358e41027638c20c0d359219220dc3c488910bfa4e4a01ec0d30846034c01e81bd1cc2186472d84490ea6034c3188e5b007a06f47308449099217842eb800906da15843bb403d81a6018401883750c6a39c431c8e410bc2175c004837b1c720ccc18893bd0fae4adc973803d0d1a11cc72d9327176639443c480570bfa06fc71a81211b19034e069831d01a6109c0bf818104be17f42fc8e3d1cda4a0497b425f81a6109c1378e690c3615cc2b4825f1cda396c21984491cae398494084250a12142c2598e711c7218fc492888924fa4ef409d8e4084bf0fdc1378e6904be1e2419f92e71116186c31f425f81a6109c8e0800881a709bc734861b001205fc0c08e5b0ea6132473685f90c82222c44692e7102a034c72883ef0c1a100c71e84c1067e00bc12f8957133e1a3423984951c5e02ac26144c18c361904444927d002601748c38e57098201fc72087711c61100e30d8641111249f4492817f03024bdc0fc81ed00ba392c72091870f2a395c0418e3881a7186c2fc864111164adc00480d3250e38f4717840311451326734861b1cb61d4c2648e51250e4d2c717888b256e4b9c41987d91c7920ce0c085e900a238d4060804308e64c9a3ecc5fb02fe0114a1581bf058e51b408f8e34899313243ec88328ea724943a98008906746145e78ddb023a38d23ecc5730ad2114c25644c98012182c7348e5b0ad2158473085c30b764c1c6f38bf11116223423192e7102a00f465c84c91c0202c420780531c5d13262398495099202ac7174753847600f488b8e3c880700c402a8402867f00c402b81bf05b238d2069c04501a60cfc71a4507810606f2201c6051c6909be1378e710c3a002432689250ad20dd43ac86b704a209c41398e411c6201a40ed87d924fa4e7c4448645084e23f4718426f801219341b685690ac221fc213840307e209bc30684531cc2396c2e185bb0c8a29dc445812725ce00f4345426f880621fc20e8e511cb6109c004864d124a09bc3108e4104e24b4c38286b684df17ec4928009250e1904717888b047e4adc13784730f0a00c4283403d924a002410d823f0079100e72b887f084e100c3a98e40807b08ec7178e3d007a21c2201c0090c9a21fc2138e5710661adc20181b30c9a0db42b4856107de18349a981270e1e1a240ee868e9067)) (q (ReplayFast.packedGroup 6 0x8a411580a50caa196424d800d17c6394408f914ca1ab435445f915ea5074a0c43753d5824247aa9e8c58b1d014a0e94183daa79b0e4c2c28121030d3bee1dc8efaa7970e549e58ee8845b02ac774873b04594f2e08d93c98f6a1fec16d5193827a167c18b919303254d161529344a70708341cc8ee9076e1cac9c153c7a55a0b729e2c0c91ab942362c5839b211a1e2278dc027003202ea355c6ab1e354f0e32784b6a76f0be402a82f6a76b007400980bca76700a400d80b8a75f16841e08192991f0f0464746d1a4fa1b429d2c7bb10cd4e8e39d8230a7431a9ca13501f9cde1cec733427184e21a4a064c0c9035529fe1d783da819303241508351203d2816502876114fd028e10a80a2a03f407c0d5539f8de61d429bfc2b90dd61b940f441438bc21a2a09fc143027e00ba80fc0c9073e4d1264fc3a7239119569bf8b79015a327a050c0a10ca9405680a901f01ce03bc86c53858b22209c337934ca6ff02ac9c240c986a2032299ac1d306514c4e3e092ef8f5605b28c5c3cd23154ba665d828d1a31477e1e791dea5130bd430982f88337066c08851cf879a0caa865c083029d3e9623584b30d3a4dfa0f2c3cd03c93bfe15c8efe9be7167c29292e8909314bc1fc84e30a9e12023f3c201041201dc96947d3841a2322064c1ab01923e945f84555845e1f4c3f385550aa3212424340c983564bbc7d290cb0aa20e9c06487430e8a19642c88df31971432e7d28d169be70e5c055828d041a37cc7c9cf93045d3e962a883a7239d15462a881aa9ef3074c19545518aa24ebc5f84e1386760f6a2a8c1ab274a0e7c06492ef275e4e842a882b905ee0be40dc81151c2632ec9c483972625384e9d0839b25121edc3f28cb9015608341144551a5de4e949d793a1073e032499a820d03463e946cd83b71ef21cb42a685450aa2389c93487b110be0f1c14288331c361bbc7098f449ef302ac1cb8175219604540c187b10f6e202c3f282b11ef208a27d2c20d01560e5c97793a102ea1cac77487b10f6e1f9411481b91b320bdc1db8fa4a66b4bbc9d78cb8a62708349cf8182a52f014c9c651cf834629e61e393a2819303240d54a75a6ea004c9c640c98dd2032215ac7b50f5605aa064c1a301920ad40be839f078e1ccc94e80c3106629ec31786cb0d521bac2f9465f810e05aa15ac1a3078e3e14064d3af17e24ebc71181a3078e4e949d793b301560e5c106817525de4e841cf86d7058e1cac2c58ee90f621edc3da87e90fca215c117822914f229d47128e112626197c0dc83bf24aa202c70c82b105ea0324131929703a6473a064c5af018a0324063819d028e4c846cc8031056a4cd40df53b3a5de32e2464c3991cca232476153af855a4eba9d8c5b3284d4ebe0d183c725a14e960d183c7073e345c9d1c2ad07c936761db83bf1b3937ce1cb8e2d1be54e861468cb8a73f3e4c114508d8f7642329cec3c907c94e6e0559296a7330f247c2538b8c161aea9c4ccbb01562fca9c1c1750f714dfe25986a10be619ac3088496845b1edc3f2822ca6e31ec41df92771e814d962da9290a6bb18dc39048fd8b3e23f2408c81102e14d462c29350a6b716141c69351823a061a93cd2791e814d363988833018616d43179086a68b0f141f2533b869a4bae97583e4a66f16140b88811030940de81b83e4a657047492a531f878a0a741f25317803600b4092531397e20474708530d878e0f92387c5b125ae1d64354870ea5ff02b40c252f387361322978c39b25114bbe0d59051a0a24bae1e381a29ed7134437e86e51ed511be336846f0be54ba626688fca5c318dc392528b885a41aa895c2b9065141461a89050a11b233439e5051a0a206aa070c0e12229414694583a507c9407e80f908d01ea44aa80ad01f202a03ac82852d588324b2e2d584aca5931e843c4515783860e94024804722ad4ad609282f4a51f162c720811d251d4abe00a80e4a54f13542ba52978f1249c407d461b8b621c0430d92d6a51f460c92a42e585ca0e12946c8010f6149b615c926ca5170a9c0d5528780ea053a936c705065549862138642a42b0824100807726dd48061048201098f01dc26351fd80920bea8fcc3d70355384e2928e1283cb050c0f251f190021e9a8e9c7051065474628f8170a31f14bc0b8429f853e083c893c3d1224d0c66292928e84d309a41b1826304ca03143a68319033909a61898315025a1d340ce80c504d1462e38581470659461e0998316a2af4a541bc82f4a29f168498e50fd85723f04946873521f91f3e3e786e080fb16d41ea807ca2970aec17b51298fca1f0a893c6a72591445e33e8814a20f1ecc0c150fd85724a341e5873703d10d661ac83daa19702ac0ba90cb045206e417a82b11016384c3d88e2ca1971f9c93a8e2d1c2543263178714a18f1bbc34a8750a1871bac0e582faa17b19fc124442381861a6c2115087a522049a7bcc1b905ed1d763d984c880fb01f47bc875c834f28ac0d3504b8b62509a803c67b104d40061c684c89ff710642584ff389760fe42424fe78d4e1b0a7f1c5b30d4e038ca134fd988fe48c27aec6b51eb93f3e1b882f49f8b1cdc10983849f830e940e786eb05ed3d062d08f409f6f1c1444e4f8b839e1bac17d477f81fe1dfc3f348a59f1631e2070c0e111493ece15481c304013e96158880a9f430ef40ca4f0d8196) (q (ReplayFast.packedGroup 6 0x1a428cac34b1c79400e19c82dc9f6f14e49554f89a45a08125c5d2a30c9a2e2a7bcc7bf0f861dbc3f682b11ef2098a333c3a90ccd3cde19b8f369ed30ea41c24f2d86960caa771c33725053a1e0e3820097c70e4c5f193cc9ca3009c01080e49c4b0f54399817d253a389495c436386c60ac499a82629c8b0ce418b4e258ce24d326ccc3a1054e3662711c3b72005151608d839302ea367416d85450f1d38669568e809c233a041db82b30f7136761c9811b27923a026ccc3c911c9346e1c993cd255a4f5268bc2c1065534262ac937c89a7134c36a48d5877631e4379813911a9337e9678724999f1bb43904cbd804a005c05d4cb187422552654c33905b531e62ce939e843b08740d14c6b883211823aec28f0eb91a1e1d48686843b08740d54bf5836206cc1004bf18e161c92438c363056221c25f1c121278d2f661d082a711492e7e02380ba9717175c35b421d843a0a9c1e383a111c929ee33d87408d0312442a3c5910d010b3e1008547040d08760d5821d059e29e61d18955878a0a84472495187461d12340c681117f1b9c3a044a78b22209c3a2866f0d02129a452c3c3068e0f923e5c1e7065d0b3e16781a28cab164433d9046859f0b3c0d542cb818a26820f5c2d3059607ac114422d872208b2167c2cf0fb232e416787d9019235741a98d17043a0b3c5f8820d07220f1c1d183e5051205f4398929d270a19542da811b03061edc98d87e5045e19643a186e714f6186a167c21d07460f1c1678cb90f4b0ab447242cf86a608741d18a79059d1e3e3fd87a4859f2fc410e878f0f960b3c1a983a326191f2e6ce8cdf0776346a167d3c507c60b3a1bcc7b903050b3e055839701920b3c66f82b307460ce408d81830f6a1fec16e86d70e8a16441bc42cf85120b3c712478f843a0e8c1e3834707ca1e3c71283bf1a2d1e3e14480c91aba38941a38d17059f1cb4055839702ea032410687cb07461ec43db880b0fca31e411782290cb20b3c4138379817e003484d42df8782168415083c503c20d1c16f87c511ae0f941b4836b0656431c13f42df868e0a841e085a1191e064c062812d05a31f841bc8e3c84ef0f3c7db421d843a068a134d2ef0f69087610e81aa845709cc15740a184ee028210ec22b043908c63d887b510161fec8f1421d97e64e241188d9b0192357c1598353072605d465d8e23055a09a419c811b1a32060c86a8a2b0f621ed471387fb0e5a0eec16d821d101509a61db8cbb041a357c159839302ea0ce408d81830f62202c74388bf1dc508c65f9938923a6389c39683530192357c1c98175197608c468c92e9041a0efc71182ad023643540c1822d8f621edc40587e518f108ae13491d30f1e0e641a9872b078e0324118822d17162e7c5f88bf5051a083415683bf07ca0da4168822b05be0b5c0b082d311922f6445287eb0ede3e247968e450a8f012c91642df845603245cf82df0dba2f8a16fc3bf041a0a340648b9f07321cac4648bd9114a1fac3f187f911861dbc63582df0a8e089c39e422b841a0a340648b9f07320b2416688c917b222943f587e3279608aa452c3bf12a2255436286c31c621a54438c32b03a60992168c28d01922e7c168811f17c50b46006915e84630f1c452422d84d21e3c77487b70fca02ac1cc835301920b441568c6b199e046c116823106be0d748e88ee90f6e1f94055839927c60b549d14231855a0e640558ee90f6e1f94635811b0f6a1fec3d881750e5621c4118880b043a0b7c36e8d0884633ba43db87e501560e641b182c9279608c2438c11b1dd21ed43fd87b70fca02ac4389266845b02ac11690d498f30d8c164822898d70a3410693cb045d0b46134878f1dd21ed442b87b70fca02ac2c591d307320d4c9e28d17051a08341148e25077e465415882d1059e462c70c92551c211e3e1a9878e914b0a841f2836906d638f40cb87e08f1f03246358b790b160f1c65c82ad07ca0da49e8918b02361ed465888570f1e1b74654478fa4aa32a2134c353197a09a45bc8cb9019231ac63c82b307260ab49e8833902361ed43fd82dd05b61b5c0dc92150e4109a665e80c9073209a46678b9f051a08340558ee90f6e1f941178d5d0d7b196415686c484d332f41a982690732337c5d888a5051a083405587b70fca08bc1148d990cb206e415692010d7909a61cc8cbd06a61cac06482b327062e2c146820d06722fc41db83c7055a3da43d2876f0f1e20143f587e504d21f645fa4269876e16cc7288269037247529c1c2b3197a0d4c9c183391a2e499e15691d0a32b0e6439581750f723ba265ec35324ce31e40648c6b05662de41c982a127a20ce408d87b10f6a20043fd82dd05b61b5c0dc8cb9145632f4390820107761bbc8ca526786a6499c1e382a107ca0dac89393c4a4cf4b0c1a9926727ba2fc23fec7ad0ff9499e1a9926727ba0ce46cc53dd878e0a849ee83e4a7c702ac8468ee90f6a1fec1cc822d04460b7a116c0ab045a42349e5c6590d8908b616a822ca4cf0a841a983c707ca0dac8938ee924ea02ac0ba83990e56032408d90d51b32389415983bb279608741b2487190e20e64933908c90e30d8c1cc873b11410c5618a875103a61a5443851d19dd21ed43fd87ab0732046c9e582dd03721b5c1048727010e47429f0c20b224d4f7e36b8720a7bb0dac893514d8b3a1d42728cb79173e) (ReplayFast.packedGroup 6 0x4bd47ed8e9104824eaa3fac1d9060222d213fc3810e6a0ddc399825104fe0764317830129321c547da850d1faa208c9e78eef25c63f7a14bc1f103aa07ec323864511164adc996838106ee0a5c13f80750096024c31794991ea63d540358ead00021cdc39a873303624e2413e850d219a1c5473f8f5f005a183c76942979eaa01ac75687f5116507560f881fb03fa191c46d932d24fa075414b87cd1eaa01ac75647cda6d201c475d4297852e1f341288adb00e207641858fe095b70df41bb832b1eaa065c0a687f589de4cba3e6c37d06ee3db214bcf9900e23d3a13ecf5900e23f420eac37d06ee07c40fe832b03f60e043e6827d03e207ec0fe864711b6191444687f524fa075414b93691d9a0c2c75942979e9e3ab47ac80f106760a5a0eac1d5293509f61f8837d06ee07c40fe832b03f6191c46d927d0e6e0e0439a81b11efe09f456d949b26d209647648631293217cc75c860f25523b1423c8ebea9370fc439b873503623ab412d8f630c6252642f98f530c1e4aa47af84791eb12b6e0ec8ead1eb203c456d4f7f86fa0ddc0f881fd065607ec1c087cd8f9a22d27b6c32b1169236e93e837706fa3d2c7b686210a663c3c322888b256e526c1958f8f06164d7c8e580691eee3ac47bf84570a16236a7bfcf7f293a3dcc30a851ca93b000402590c5279e3b747c682f326f5526e322888b256e4cb439b85710706159c2af81b129363dfc88f8f7707e218d495194990c1e184c7b98f7b1f0617fc7c6549ba65a105488f8f76a9331cdc39a81b107de18542f945ff8bfe136423c83fca92f4f6c9d38ffea92b187c3108f549f9717ec2fc8fcaa9270d3c9a2549196a6198459a40a98bf602a2a47c6210c85189e16b8626a91b0ecc1c482b307b6097440c548b823a09a49a851c9874e163c8e4542587921d629abc37b06ea0ca20a9c19702a51bd601986f4852718b49ab403f88fe00fc1499424a9131d846f654878ec2358a437c13910dd52161b383690c5202141945483995619846fa54818ac6170a6eacdd5165212e459a4dd5897e12f46ea547f8ebe385aa3ec39f287a0f9281bc3a1206d51ee0c2947990ca16f27a2c4cd0b7a21dc42f8f44a8ef0e8c3a15475a5e2500c0c954739d02500c43f54718746401aa37c57f0af22a82a1ac1e11e591d5e1e98756a24319bc89053858a6e068a757ceaf096149b61a2926ca5ff162497f4fb386a23eca93dc38d2869134e1d493848277010409d40dd872649ea051c0dd01450b0e16184d2a5f701c497d4e47872e391a8f3c08323cd51b6298852d1b49335e1dd8cd6a8d7142ca2653fb8b564feaa34c3b507620ebc672541787e206cca0b5467887e4182a32c2f7230a0bd2a30c397031150d61cb9434a8bf18d438a545da88250daa2bc611081d51561d9887ea8a702142584fa181963e82a28d01501da03a407890168967159c2b884b2a89f16ac28b500f81f203dc80751a38ac6468aa26c0830849512e00e80130171512631c85f2a88f14c464c4f3580a6102a757ceaf084922b624a8f348c2f22b431f446f8dd611ba126c24d081111be0e78616842717cc109846ea88b508ca14d42920c151062eb8424a87b0dc41b382f6a873043409254358736322aa17c08b02dd50b622392489dff05f477f542b8afe2312a14c42d20d9508e21d8447248150863078690a83f2ce425c8b2ca83b50745b7828f16d15076148828d1709505e31c866aa82b088c11090f2a8270bc420388170c220beaa08c57f0af615e45ea424d80b209329f1c55927c54a9e2c88496857b0aec15e42ed8bb60bb215ec37d057a4a9aa07d36d0a2950260d881b30409501e0568b58a80b177c2f6869080b7175c02d4015802a004c0724f3d874a3cf2a00c57d0afe15e45f34fd99fb248e29ffc7a11c954ff692b843b20e94feea1684aca7f318342034f358c1a3cd29fbc2bb05f92d7e05780ab16bd09361d2805300ae09329fac4250bc613529f8c0ad16dd4fb61468ceca7d712fc6eb53e38aba12b29eec42509594f562be857b0af237da90cc8170c2d468e2b584b6a0a7413c829816122cd457e8d1905302aa459a827d219209e058c8af44f78b2e13da797c01d1e5d4f269e693c7a8063bea12ec3bd02ee0972340c7010b621a04337812a8d03129c34083670eb108c60ba812104624f32191c17d064606729e2c12127924f32189d2772639097693b88011016063c12e8312a47b08745a646898c1648f4344522d877248b244ec3c9113939461a3834d0589221e72888870be54ed62f9801b03a14abe03992af01254e8e30986ec89e3183c0e8432386460e120a9d39f02a5009601282bf09e1430e1a890c28da70f548e98285029d0c8e19186d29dc70ebc771539f804a007c0724887910e00a407253898956116a9c2c68327071b9c3a146d3821e1b4c162519385660ee48c9422d8c161bb20f5c175045a07ac0c5537d8d2a31e61dd8c789e830efc7a04be385621b5c5f1534d8e16052a99cc3a311494cd61598be285bb0e2416e530d857e4652977c1471bcd49e693c83daa19f433c8f152cf8dfa4b3a268c6fd09a21452974d3b528614b3e383866aa55b094c18952a38c6a4ce2941c4bb0201499e08f925490e31d443778870a45b1f044029186a40308341c8876ea30f0acc19c9186a3c70e5439e51d58bae183c3f351d1a47a)))) (q (q (ReplayFast.packedGroup 6 0x93c2fc81671fed093e21d948f1122059c9d692fb049e01ec76042398002081c32494990e6217dc2fc8ea11ffe08e424a805a8c93076c019806104ea107c21d8f39291d15b630a87350e621bb4179853382ce058477c42758066018421d80650c2a076c39a873104ea14cc7b2850f8dda0bcc2874533a93218643c3450f82c23b6213ac061006652640ed80d504ea18bc38b94990c32143c21d853302c23c0a287c43b2932186430a80590212103c2878fe91fd622f42fc8ebf00f64bea287c43b1e1222249d39009131a3a6c75084951ffd09d601980610876526430c81db04ea143c80685339e724e9a287c6150e6a1cc420bc6ed05e609fe0b08f0484eb10ec3cb4061806600040ed8e4300e209d40308ea9084e1c5c4688e7280c352640008e6f0bf23aa403884270a1e397473980610c5e39aa13ac001106a398a019c001006609fc72c4033a9320004103873104ea09fc7aa8fdb00c608ec02d84951fa23a4422680f50066463213fc61507de1cdc2b883830ace157c0d892a3082e1c9213ac1db04fe09d420bc4531d5109d6a4c85670c2a06c41f7855f0e6e15c41c192a30bee186420b8275083f059c7ad441782ce3fe213fc5f703b6526430c8f5504ea3f8413f888b112e105c0b38fd4882f52643178fdd0c921c5c7ef873b0cc611cc45d427fa93218642b64275a77650320edc0d500020ddc1be81b11c9a3d3c031827f1f2a09d47cc8417065652643188fa70c32018c0ed8645089a3e6a13ac0011c9a3d3c031843b04e909fe7a7827f1f3217ec0008e4d085e18b403193d684ff3d3c0d880d50002393403184171f5e18ac1be837706560fc4223827f0c623e9c9a5806303b7222493e81db01a2094420f427f8c56000472680390e6e1cd40d885f30c1e3e8c13f888b256e43347cd441787e21cdc2b887350706159c2af87330c52144c31a92a3020b109c38a85f521810356000873506ee1ccc1be832901aa39347a78f130c4204147d784170a663e549a586471f3218d40ae87150a123e7a323c62100c6222493e932d2662472a299c0011c9a105c03187370ae20e0c2b3855f03620fbc30a92a31f3209e40008e4d082e191c2998faa8c8f18849d3453382ba1c5c7cf4417888e10ec7ca8f990c6a5262082c00101aa39347a78f13277a49f44448105082e109c2238ea91f29105e7428fab0bd20554772427f8bf6111c3214105820a03547a78f13277a49f44448621047615b47d140d581aa09fc3ca806311a2113414bc15b1e3909fe0008e431c764ef493e888900da188400088d10c7e109c2fd829681ab0df41bb832900021cd439980d504fe390c71d8e730c4214cc31a927d29321c544448e530a124c8c731427f8f2a105c31a827e882f018c1f887370e6a1ccc0d894990be617d430984170f9a1c5428486468f9b446479446478c42018c88c86431e2e3c9c78f888b256e181220bc7350e66113c2238fcd1f7a09f6284871481ab0df41bb8329000209f4a4c80d5082e10ec2238fb4882f00043238e5881ab035420b87cd1c86394c18492728f9b056c20bc7350e663ca478c8f17292a1c54277841727a602a213ec00104fa390c3cac15b1e1509f6000827d0c5e39cc13fc15b1e5109f600080d504fe0c2471d8f19087609e413e4647884e00042ffc42d052f3aa4729427f84fe0a5a2b6c5f70c7d0a5e0008f1902b6396213fc619260a49f4444800104fa19140ad84331cb909f671d8f2508764c1a0eac7611b01041610380018002109c0828ea903aa10cc21f8fb483ab3f442168fb8820b01e4000842722350006323932d24fa07f40fd81f106ee0df446d864511164adc000832903aa18849b4827d04fe01b43ca91511d663e9c7cf810509563e6213fc7350ace1ccc2b68f131d463c7c13f8f29052e3c6428b80710e2a45443178f24852f1cdc2b883830ace157c0d883f10c6a4a8ca4c860f0c263c5c7918f270bfe3c7213fcf1f06164ea414b427da6d2188413e8f131d4609fc794830b23960a5e0ec8f1904b212ac792427f882a447c78c427d8c421e549de8faf082a447c7cc41d583e20004323932d1e160754a4a8f5500de4d620eac00103e23c2c0fe8f4f0096075403c829683ab057c7ad400183e2191444592b700021864310827d292900060f881fb03fa191c46d927d0e6a1ccc00081d526d2076c9828251060209fc3e687f58c6a144c38a47cda65a49f48a893050602076c12893690ae21cd42b3855f0e6615b43e687150c5e22d476347cd89de105c45a8eba84ff0c040fe827f083f22d4759427f8c8e49f49af88b51d99075600081f10c8e4cb40ea93591ea907560f881fd0c8a222c95b804b06ee0df40ea832b04fa09fc76c841f1ea61154994441f80ea43147ad829788ae024a13fc0750302107c049427d83e20fc402587370e6a06c4a4c85f31ea6184c0e58f6500864dec76c41d587e21cdc2b883830ace157c0d88635082a4a8ca4c8f5b0c1e184c7a98f591ebe17fc7b2400183e207ec0fe864711b6191444592b724fa1cdc2b887350706159c2af8733036200040ea827d07e218d420a85132546526438a8613060209fc7ad8f53279e3d9213fd36903b209444598ec11d724f3c765427d83aa00040f881fb03fa191c46d864511164adc93e829700e21f3413f87f504b23f7431794991f6a1e1413e8473219a) (ReplayFast.packedGroup 6 0x183c30981c70396399c73786451116225c95b88a71cba125c23c83fd00da407c331406d86de0ddc39885cf00da1b7c472833d1b6d01b636e865d18c901961c0837726e60a0a031c0630002093c30f80651ca617ec9ec81b10e6a1cdc03680010066093c03180651ca601bc71d85fb013203442f9802d05ce01ac73f8e3281a3078c0f386331cd647940a98e32813313bc3cc40978a1a00d2037c06300de0b9a036c001049e019472980630c3e175c3078613039a072c737949711164adc0218e37013201bc9bd8e3a80cb00cc20887370ae21cd42b383ef0c2a4d4c25640638002093c21385fe806b1cd43998637064e1c52019c0010066018c72180351ea6111c0368f55012e222c95b8064812f17ec9c9406580c6000472180351ea6111c019806d1eaa0c6c7ad871d00ca3d92036c44700da3d6c38e8f650e363d9c742888b256e0192036c3f1088e1cdc2b883830ace157c0d8806d1ece4a8c3098f6500761812036c4470bf600e439a87310c3a045c862888b1db24adc17493cf27463d92032c0431db20ba400640358002018c721803303f23d2c01a8f551eb2159c1f781b10c2a157c39b857107064a8c7b3844d01f201947ad871d08a63d941788e8508e6422c446406580b205740b1806d1e1500d602c800100c6390c01981f91e961044032803508c23d6407c8592806b3d6438e8f650bf210ec032949900b23a6474780f91ec62224448862f265a4eb47b38873011a3c2c01a806da1fe3b62031c00100c601b404b93431cb9025e0318001012e22240368f091cb1026600094991d16394a036c063000200cc0fc8e49012e222493e93691c6612ac000862100c600cc0fc8e49012e222493e93691c66026418087350e6639ac8a8806d1c7603443fa8e7281a300cc08186ef01a21c7a081c063000200cc0fc8e49012e222493e93691c66188404c83010e3639cc9de8e3b0a16506a04cc1d92396096413a8e58812f191403180010066188431f85f91cde1c7472e84491cc5018e031927d111218840198099020a18fc04b844d0c8902660688fcb0131031e2fd844728150266a47844d088e3ee2033c2410d21018e031803303f2019c226843b1ef64da48a88fe91fa212ac75f40978bf23faa033c03301a2018c01981f900ce031c8a893690c424c14180826f04a2040c04c809720123b2c2558fdf116a191c793409980c600cc0fc8067018e22248a893691f8e3ae42558f091f69025e031803303f2019c063810311224eb437a888b256e225c4478fcb04de094c9b48621260a0edc0d783350e520f9c01c87852816010c26f84d7279e07cc0bc80f9051e0a3404c8885056e1b2436c86db0cca025c23487730262041c2504097812e121c1b2884b073a1eec0c24099806607e403380c7020622449d6803903e603e444592b700c63f2ca0584df0f0a1bd4453826f04a645442e781db0cb61b7c0dc826f006607e403380c704a60cd43108063260a0edc44893ad007207cc1598545051e1cc41a98bc2812f1eb404c809702d9076e23385510c95040e7e5948e818f1884031826f035e3dcc2fd80d11f1a190c01c83e71116224495b93ad0f0a010c04684731dba0154174812902061dcc06380a71d624efc74140d18e6a1cc417593a280cf00cc0fc949900ce03440ed8631260e3e1a0edc0d11eee0f7c7c681058c2a1cd439882eb0dd90346a4c806311124cb40688f870c620b9c7bb40d181a23ac4444932d0c2a0fbc3108063260a0c0413782510e6e15c41c185670abe06c445a8f0f277a04e47c7829925463dda033c0630c4200cc8a880671fd203e408282eb05d2402478085f9006a05ee320946303e50416031915126d23b2430a83ef0c424c1439b85710706159c2af81b102f6402c9518fdd04f61bd474f833f1ffa3a6c444932d052604e4792807b020905ee031915126d23b24a4c86ef277a18ec792807f020a3a7c13d86f4820b018c19f809b1ffa4bdc74d810911223c049d680350119019e322806304f25264317863126d23aec7f08fd1277a03e478c827b00f6018c37a808d1d2200d404d80671ddd03561f2889a8067076c06a800106ee0df401981051c86394c31085fb164a39640bd80691c6609fc1958e73061608d431f4275895639aa11ac0011ce6188439a8731111249f411a81d904a2054c277850b0df2398c36490c51cde38dc309827484ff0fc400087370ae20e0c2b3855f036218a495184270c1e4aa472e84791ccd05ee0008b251cb2188439a873302f6222493e935f260a39cc18087f482f717ec310863e820b093c082417982f205ec71581af0ee9093e21d86450876019413c41058066076c06a81b1049e3d4c031810511a208e62268fb8820b3ed439a87331f9a08e42898635020a18a2127c447007603540ed824f082e111c20f827f081a3d940218ed8881b111c2fd87350e66018c206830102c214cc777850d28bd107e06a80552641105e22385fb06ee0df4377861d0656190c4458889256e49f4a068f551eca020c30280431eb63b6428592f8849f111c2fd87350e62184c127861d0c86222493e940d0a1d093e30987370ae21cd41c185670abe1cc40d8824f07e24a8c20b427585e61bb2127cfe102ce1c5c7ea42398e6e15c41c185670abe3f347da806187e24a8a019c1db0066018413a856d01aa14cc084841f0472)) (q (ReplayFast.packedGroup 6 0x5e439885eb0bba00b42f783c5074647a4346820f053a0e1472883e484e717942f586b707e60fc4257873104e62494948858f0896068a24cca531482256c2348912892b0f149584469823a4bfa225c3f107e616cc07184ae82a7076c08284311516076c082874b0ec6054c50544458bd617741f983ef2766126424d85910d1510f61f983ef022e16443438439a7661262218c0e5005a008c79d83d50526474c14286d30862164400d802d024a256c4f38a671226294c5208139023a12f48a044319e760f542da8511284a1bbc14291d301ca256c4f38a67150a04e45298837274a3902215c1612285107e2bf82ea882f0d2c8fd440d873e263a1feca41097a244a1fac57f0af2252a11ac5b107e2008c1f9802904690e761f7839d085a0f7e21d905e873b0fc41f780d1247d0e0e9a8811d10210cfe9ff8878852705f4149431f8a5a16f4432935086370f5414240e587e2008c1f980290b621a8c25b87d92586039217cc57d0af6291a175c5bd10ca0372174c7bd0b790b9e1de947285b704e4a4542b7823605b214cc57f0af6251214bcfcf07c90a060fb828085271ccc9b2427f875219f43a141ef8b2207ba13ed3cd2306139a13dd455026a4c4a13cc78f05b509d6016801b024509be1e4828484bf0d0418f4253873e094a12cc591193d094e15c834105f1094615c8341049f0f0c1944239823a28fa11ad2c3267d08961e7926c83f30474a3d41f392c244d449441ef87e60fbc901417b8b1e1cc41f983f502f507b62c793e483c70a7494d41db87e20fbc22d85a50b86018c4a0801b0046024c47d83f107de00a42c68a23262e287405d811d015a427c851909d063640420bdc17d02f507663768726839b0e7c37641c58b46145a0d7c75f142105ee2d4857480c7006c21380230126018a0bcca0b0ec62a2a0a9c5eb0bca045c53c86b68263113ca1141178bd617942ee85ef14ee041e545875f1509041610e890c80c7018c1f883ef28520fc41f78105086a1104920410587e20fbc924842f24ad040e530875f23a629ca076c11d07e60fbc9a88185072e029495f89a481ab163493540998b4a20ba031c06307e20fbc04c40d1888e4a2a04cc099018f4174218905e813310f4215906a80c71114031409785720e948e3408d80ce4bca037c0230036024a036c39f2925019e056884c80cb1ed442b84e480c70fc41f7844b087248fa02fc0471e9101762eb85e10d19016602f80ef089a0232028c58f12a1010e70a87611b7d00fe38385148077188407c817a806b4f3c952932280674acc2de400386521cd4399863504f900060008033000600d431c94990076111c21f8e5c807708e472940358006018c0008e59089a3f42001c063006607bc036806700063e6401a8613039a072c7ef80990c8a222c95b804326f63bba01ac03500ce00cc03180030bf607b47bb81ef1f3201b401c8059007601bc02881c9007e025c7ee88af1116224495b93ad0f0a02340ad847300ba017c78c80651d76065c9ba40978e6e1cd49a98f771f320dbc1bb83e507b223da01fcfdb0e6e15c439a855f1d22127c01f822508fe3f744cc935280a300ec037800300c63f6c03380330bf607b47bb87370e6a06c40e893b500a218cc748803f1fb901be01981ed00c6000c0f78f9900da0e041b7824b02b6058478c93ef1ddd00ee0198063000607bc7cc806d00ce00e40f680010e6e1cc4322888b256e1e140ad847302c23c643488eef1d6e07149bd40358006018c01981ed1eee01b40798e9103de3e6403380010e6a1cc401a803b1d6e191444592b7018e056c78c86ed27de3f7c2708eee8077000c031806d006607b47bb80f31d220144076938d1d7500d6001806300da00cc0f68f7701e63a4402880ed1d76019c2fd8039038e4dcc239803a800706c40198035039607343098067000601b40f7806f012d0266322888b256e010c0ad800d1da1025e14b8f9a80df3fac9bd8ef30c8a4a94021406780b2000c7dc40598006018c01981b10c2a00d47e8400380da00cc03181b10006184c01a81ef1f32056c78c816125c63bba001c06d006607bc0f681b1000601640338639006a52642fa81cd0396025c320888b256e01bc7ca815b1e2d025e9bd8099012e03447ca8fab1efa3b92068c0d101f20354428889127b503467b98f8f1f1a034476e40d5898611e40b08eea81a31b243134099a6f614cc7ca8fab04be3e7a033c0590cb2000c0368063006607bc7cc949711164adc0ad8f1902c23bbc0338fb500df00e486640678ae2157c45d93ef093901660368063006607bc0d8806700b2185401a8f9902b63c640b093211ddd019e001806d006607bc033860f039a072c7d18fc31ffe525c44592b70086056c77e937b1e45019e001806d00c600cc39b8731036200d47ef8fb5274e00e40eb888b1d224adc993847300ce3f6a01ac7370e6a0fc4a244003806607b40f7806300da1864a4c8001036201bc01a87370e6a0dbc1bb861d0132000c30785f307e23e6422e80d480073e8c0018fff0c8a222c95b860502b63fd404b8f228133018c01981ed0e6e15c41c185670abe06c47bb8f8f1f060fc430792a280df01bc01acf951f6a18747e6815b1e2e144c01a406f8b8a00e423c803b80764cca036c063006607bc0f680010e6e15c439a855f0362393472c83f10c7252642f98e530bea) (q (ReplayFast.packedGroup 6 0x1d6494e83f489af0ea433384d3257219c414e41278c5e4ae4326812689271c1424944c38c9a18c414e44b781f649c40c444ad8a761c7a253c4cd0b2e13e224fc37d0e620dbc00082f50dd9006e00d8f3c8427006c109449d80361a0209fc01b027d126600d92ce8923006c253447f80364dfa225c01b0d55111600d8fa4887b006c75e44398036186a070c01b01c110c600d870e8847006c7a844178036108a1fec01b21f90fd600d849087e7006c71841c1803607021f8c01b0cd907a600d81e887df006c769439d80361e320a2c01b02890e0600d888285f3006c33542d780364d4a16ac01b0e8d049e00d8126853b006c2f9402f803600ba14bc39f052d0a662d6877085270d1498042758c3a1e2a038c62d00e23aac752404f809e4e32139c04d0811097e6b08c6d0cc23522123c001048e3ccc7a382d71da9091e9a082d505b23b92016c00107020dbc12293b9005908e6023945a846b04740c24107802e4e5a011c023020e43c423c90ea820f11f423f92488047498c87d847b24a1006e011801b03550416385841680df169c3aa401b8046006c0d140638b6a4c6200dc23500c601bc011810500360fc41f981070d0e0a6424c8a530f4214b443c85bd0b2a12b211ac0630046041400d83f108020ff20a9c3c302a508ce1a0930083e70f1414e929e83b70ab445241af846616f20bdc39726a1054e1a0911c820f10c40834137878221fa08bc2ad06a6082206ac08b020102f61d188e480df01bc00d83f107de4ecc34c4099844e0884913406f8bd61774031868d0046006c1f8806f020a10c408b406fa7c647a2031c2ad00361b0a016c381048d00a6219844d20b9008e04c801b805a041400d858d02a6035433f83ef07e610e200dc15300460ab4037802302a600b408281db0bd6177400d8029017617042df80630d221b12031c2ab0179008e0118063128a162c0378a4680c7008c2c3858900de2582011c02d020a076c00d8029004627e449d80bb11ee02b403184bb0a7627ca05ec92525220dbc1c08001048901be016810503b616fc2e081530e624a441b689250d724ae2011c02d020a054c00d80290176008c03780630d4629344b380ad123d01be011806f02a602f452680e58fb2068205ec02d020a076c29d815309761a8c51c406f82a61a8c48f4023805a04140ed83b5017a008c46f8761123205ec29b91c911c6241ca3988ee804700b407281370052006c05d802d020a076c011853b0126287498b823901161d840379010826f0e340ba872d020a076c28f84bb09921ec43da8857035e14dc5148137144503b6266811d01d906be082853b03b504de08e859d099a03b62a1880e81cb00b408281db128a12ec29d8940817b00a400d80bb005a04140a9876100c601bc47f88df123202c489a88e880df00b4082815300de251452380ab226a2662037c02d020a054c05680af03e5018e0ed8e931d2a17042df9290805b14442db81a3017a1d7c09b859900de054c03186a7078e05f40164063853203942db896100c60bac07689cf05560e8499d402d8b6e054c2f5802d0bde00a439883a3046a1ae433e92eb043239441c240638a3e018c7a1852d144504de05e806f02a603942db87630ebe04dc0d781ef8746040e1568102835f246425e8a46826f04dc25e89f8817b054c072806f149a006c014891f035e02b405d80bc835f03944b340bd82a601bc12f86b9017a0394526891f097a17ac2ee83f1005a008c1f790ed21d243642168a3908b606bc34883a1114a14e44f7814f14e604e485a41af82a6097c072891f0cfa26ac14681ee817b0394526891f097a006c01481af142e19f44d580bd052202bc86c425f82a603940378a4d123e12f400d8029046a06bc40a89670176275413a8a5f015a0484850423582a61b14156815283f30e7c12f41ef8d4e26f20bcc52d03f104de47b8763123d040e1a992ea81db0be45238a9112c226942cc94791c9501be0a980e503de03b4081813700de0e7209bca350ebe28e2081c0e5035e0ab41a986c50cb216dc2f285dd07e217bc1f7845b0a72147c97581a307ea0e7c37687210e2a040c5488961139e166417541038b6e1d7c0818a5f104a2752076c3ef01da126c0a981ef003600a405c8235026e05e211ac3ef003600a424d80b903de03945488765142e04de15586c481db03b40a981ef026d06be0bc8a910eca285a0bcc763035d04de0a980e512ce1d7c4b040ed82a61ae433f8659046a07bc2dd827301da05e451a40ed83de26942bf83f100360fbc0148f430a7211745368a59262e021c26680ed023a1ed43d58857123202e40b584e5015604dc745909e84e716ec07283f107de1d7c3b2839b142e0f1c1498a391e8614e422e8a7314be021c412838313aa0cd4968423582a603942dd82350ebe262c1398a39052712fc48f427387e20fbc7a1853908ba29cc52f8087026a390408e82b4846b03940f7857f1522261c1e08179146a3d0c29c8a6d14b221fca0180ec82f312fc48c415382a60414218817882a705e40a982350b820a4a0bcc273088a05e2139c5e50bd61adc2258981151605e41f7895b04e60314647843d0f7e1a1c96e87a11eea2a12139c3f107e612bc2d2843c82f3054c0bc8023003614ec0498913145e0e7425d8a40848f00041234179822e17ac2f282730b4a04142b485590d6e) (ReplayFast.packedGroup 6 0xd44038466d87660ed41d78983151a1c3c4f4402b87ae00ac0d0426185fa1c7417a422b8e361c5c17d402b84c21f6413083d50be20f5c03887330bbe179c0db817d0036030c010802b0da6100c115864a861f133409042618bbe06cc00c8021005606dc013807104c20cd43248367074a0c3c534833b13d20ca40a585a9281202e4049853b125a170c521940526d629542928022861f1d840388261066a19241d283670e5206cc010802b036e2a344d3833b13d60ca40a585a9061319b400c802128122fd415189bb1236024c7ce853b0cc224b4524426180e21ca41c685e70366008401585f1036e0c243778715068a19241b383a50652052c2d48261151a269c18787890f6e1e8448d87e510360a4471781970cda0d7c1d88ec313764e84524430f8156246a130c02b0042052c0388649074a1d84534859d13461ca40388761076a19241d28367036600640da80270d0202e448a90d31c5e065c40c908f119e1d4434a8261050e26da184c07106a200ac01080710612053c3948649074a0c3c534876114dd0c3e1c681b303621d1c54689eb134e1cac2c583af027246b48c49199061e087c1ed82890c95087e0ba88191036202c3d0821f28c11d1e3b089e90de604e48d6430983660d14184832e8e53255c4ae83d703421d843ec89628e270a2c1ed46af82fa1aba387c3cd036606dc0a387128df3164453d464b97ea192c1a8807103551bd638d88328db71d7c50646d98eca1d8c54646b78156060a357c73307aa4a72340c0ab1229199e1e383a32539199629d87268c8b0d4c39343098366008401581b70296473c0a7424f8cda2a02123d15b22ba13648ac4149921e032c4da4123831a0682038c0710bbe00640da802b0be206dc184819f02461bb433283e307c20f740a483850e66091c4e889c5139a24bc4b483c10b421914a3a812d0266093c4df46658612192e1a98bf48c87162ca39424f836606dc12743098c860c24038866503420c6c3258a548ccb0c244fe46578de61902325c76114b5190e184807114aa190c49b81a10c961d844b1464b8fb2255a321c64303420c244fe876114b6474c41987d914c61bbc2c58e810f62200443789e28c872714184c0710bbe006401585f10dda04a432281a10c960c241e691d30d02190c333833d0dba195a321c1b3036e2734321895d14d20e4c292948b025a0d2c194430980e219140d0864b0bbe17c4376866506122734321895d13d229a41c986ab8a4a0b6a184c02b0042053c00c81290b060c2436e91450d5624cc09c894c8d574d6c31c87b513be215c92a4309925e26fc4e483090a4a04e42fb466580e219140d0864b0cca1aac1c786dd11d624bc4df935b06120ebc3d0881b07b61d8414789d1139628ac4d646ab80e219140d0864b139a190c4ae891513d20e4c9ad83af0f6a1e843d5881b0cd60f6c518828f1502077c4db46658cca27344ae863913d11996332876106362742332c6650ec20c6c4f546658c721d84332464b938224dc506864b0b0a1b743da885724aa280434089d706121a661598d1a8d0306cc0db83cd028e1c2c199466d8ec22a1a333c76113a1195e1a591708c8b047408f892e80e3151429d80190042024c33385e70a6e10942ef9437005604a403889c30c8a19b2038c53b0032008404985e70a6e10942ef9437036606c408f866d0cae40bc8169025204e01c481846578a7614dc2ef8019286e00842f384250126047c3368a25099a23e428f8681127a195c09086d7233a265434c80ab21411a660d981b101ea427484a8071212d1a068bd80f50cae427a336c66d0d0245ec22091728d0310bc21a91748cdb40bc81684292061199e2a2802b003204a429d8021138a287c04989010116251c32b811b0cce4042335c08b231d199e05580ad13361a1c51d46658636258a32ec4cb09c9196e29783828caf006401380b90d0e3c6a325c937279a27f2322c11d125d0dfe2c790ba86eb1dbc4d8430986720cec4e0414980320084015817d0c92048c1ba81490c8a0c244b4892f02663b3c08e89c4861300ac010817d06ea05240d981b106123d347988f111dc20c4416c8fad1f521c5c1bf4309836606c432582d31e0e0c24795464b9dae0c247674645805600840be837502920064324812312da24cc4df811b1dc23b3c0af81351dee4e144ef437586ea05f40d98021005606dc3224649803200ac0db81b12569191e2d391f48c8b0ca49a6832a8c87273419e8a0c8c830acc722463b866e464a2b2c6690c764b5c2ac856525720dac32b463b86ce0dcc95c855d0cad18e619b93348c5b4054a28900f204203cc8484627815e02b45bf461ba9222b4a309c613208246a40b091408c27184c818815b22d9184e0ab815520b118164368806803b007400980ba8bff16ac20c868e8bef09a497845f58afe14c417545f38e56160c40645ef8b12047411a83f90f6e1ed442388570906153c27244f3a2ce44ec2799162842f085c89045eb8b0221222f2c08b02e1177609387588b8b1a5424545ada50e005c99445958b4a14642c9c55b0b8515c62cd8fa08adb02ac7c987a28a674954299887e8acf14e42b0c419289d15462d394248a8b163ca1f427d8b4e163c3ac812725ad04862c2812104f9150e09a8df28a67215c3e0450f8d5e1aa414e450d843a242217fc2ff226d137e3a285590ac2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e16324877f833e248a033c3e707d640042c480668c9319243b8c58f0d151c0e2d083c110fe14943c246498ee21c0c32485f314e2293c4a78e410f6249dc96189b309260ef44f08133031e032c48245f38e5605dc1f683eb0b3e04d42f98a5d1292162c40787bd0f620ee424987ce8be7167c0bb83ed07d614942f9877e8e071dc4324872b02ee0fb41f585a10e0604d45278583101e1ec4720894e8e0716841e0853b0c921cac38187bc8ee314ec324872b0b46170c2ad85770832513c0968771078216843de47718a761dc42d185c3083247bc062855b289e04b49ca864914ba2594720870b0f6227b493b83b9031d1dc62d187708f9f24d472089dc8f7b05dc1f683eb0aae1f1c0c946498a76192453585a30b861e662ae855b1506106496a93950d4e513c8f7870b1169192629d943f0b3e15dc52b85250be2192443047858f821df42f8477f90c217c235ac8dd1f4224ac35a91f68ee31064a1f92c3096a156c3de47038aee50fa0c4c17707da0fac2ab87c70f76065407581888db3162c2c389428d5f4bcc4fb468b8a7650fa340c76112c9199e08e84e48c97167c2f888670f8e04da324c59f0be2219c3e381770a660d8443f45f187da0fa409a84f88bdb1b5c02844e989d2150427645e781922d3a1bac3b50e5a08341c583748bbf4fac70145dd87421e922b4ce81251a1902299c3eb07da2032287c58f0e3a1c6c3a2836710111436a1e912a8133505404c44d785361f820f1c67f03c5130e057820d051a1dfc3c5443d87920e8c2c8843c84db1694136449d893a046c08f8bc8893b2e5c08e8d3a893319349e1449185b21f3c0df444b8c16193c0a444458bf21b8200cc0191045036600c80d8887b00642ee443980321e1220bc01909850ff600c850e824f006409343f58032135a13ec01904f9084e00c821287e7006424e40618032018209fc019027d0fc600c849887df0064248437b80320dea1f0c01908950f7600c8444879f006421e439d803210e2070c01901c10e0600c83ce86bb006420b432b80320ff217cc01906b90b5600c83f4853b00641f9424f80320fc20f4c01903d1089e00c83ee836f00641ce4145803205120dac019070106ce00c82f88363006416a414980320a72017c019005d03060ac81632071006600c864a80e30e243b8402b871a1ecc9ad402781623e5c72540218b4614dc496401980320a8c0108667004e00aa010c021004f4b0c00c40218a1a199c013824e80330f7400c81b50655006611381b507ba278c1f08227036a006433385ed0bce177c01085f1036e06c43408071074a0bdc06086af0dae04549668887136a0edc0a488f3141a25bc4fe80cb0b0606cc09985332212442c500830b0e06444a0a4c5f10bbe17b42f3888712fa052443243e187ba06d4333850d15021d9450343dd854e0062113c019054e089c0d5432b8cce093a113c1b50cce124c038824f073e0d3c32441b585520062015c22715010066333802b150200ac00c83dd036a0874113c75f150d00ae156802a836b00ac013c3e307c2192200cc02b07c206d42b4931900321a8c4da401980560f840da8569263217c42ef85ed0bce1abc4438019004e02e41ee8667044e0ab44cf42278bda177c0d8832b1242032c7538e75044e1a8c3458008865702ac73a80cb0d4625f2015c667055e1e64506832b00563c52195ca0d0db20caa3ccc3dd0cce0a2442686d9140a21440d98019004206c40388351040a00ac4c8820d126e024c774853b0f6e1e643f2878b13e921464d78761137521361578667109a21b403883510d462142436c86d0eca1f644b7486d8fb225ea426c18d1099219619d81332215214603885a70bda177c0d886bb25ae1d54348943d0e2e24b21eec667122a0f744798765005624221eec667122a0f8c1ee83e110a2246c0da856925ae1a8c48748518ebe2424324c64900e121362f885df0bda179c44388490d221a8c35d48498d46412a41ac5050ae91b6e1e887728db31b6436d8a12905f1d8c5ab48238746124206fc6c30c9a1b1206cc0df01b200bc09f930c90230a8c3fac207009608023e6c6ff05820cb23ded1ef116a145a3ccc92d0f2f16a40d04795802e004c0a7478fa2de055482d4099813243621bdc34506f5127e39a849e894f148425342358b0a08d2068c43f01a111fe1d0931e84670f0c1194363800238fa118c397046107ae1cb81ea86bb1cc4843435786ba0d8a181c357060507a61e581e8804b05fc012437b879611fa126d3f90499084e21e8212857b0dec15e478d87123b8a3c5c3991d850ff61a283fc8f0f0ee48c34431875238921e7c3cf08611e161d183c90bbb177498c47758b564e820dac1b5036e1ccc1e483848ee71cc47b4424f849e281a340c5ed0bce177c2f88a81140e1d943408a768ee30ecc79b8efa8e8f1b5c31c466d866e0acc16e46678cda06ac3368667034505260a4897c8e530ab40d5470f8236426a336d1c900e1199e0be87310ccd17de1c68589030d0cae0158a7c8613046c2fb40c1836e06c41d282f4805700ac29b86810056168c39480190362009c038864906ce0e94184866d134624b452180c1280a02c419589e9067643947238223217d0cae0d981b70e160caa184c0710d0219241d2836700560a141848761134d0c2603886810c920d9c01585a30e521d8414283088d03) (ReplayFast.packedGroup 6 0x16742de857907ce0fb41f4887710f2217c17184f709ca138c3798115023e1b5c49a82531261033e4b280cf12461f644ac418988a614f2067c06707da0fac0bb859f026a17c4433877d0f8e064c1b088130af2254a046c21d1215019e04680cf00ce062424484f90efe253c38189648913033c0468489107e219227cc18900ce067c29184f91311148e067858502ea148c1f383ed07d61cb440788530ccd13e62918189011a29c409a84f88a47062404685230b42167c53845238312019c0cf808d12f216744c4418980ce067c0678489036206243bf88db1046261227cc0cf0b0a05d403383e707da0fa427c878d10c21cac1718a8f0bda138a033c0cf011a019c501848913e2148c1f383ed127205d42c2811d09ca214c42e92770f7614cc50a8e4102f6061c507899306aa163c218887f12e114ce1f683eb0e5a167440740cf80ce033c4ff445187da0fa429941898aa21bbc0d8808d09120fb40c48a6b0caa04d447e83bd258626e20c4c08d03124e6453241898aa21bbc2cf872b02ee0fb41f483eb026a14044308867101a1f1c2c586b4819f033c0468a4f14ba06c452b819f0be625da067c0cf011a12245278a21107e192c0cf8976819f019c4ff408d8a6e019c244808d13e239ec4fb80cf097623d2067c08d00ce23d404680671cf627dc033848913e2033c29789fe819f019c24489f107ce0fac49c8589015a22bc4228482811b164c2d1848907da0fac137808d0b8615dc2c7819f08a205d40c488e1123a240c48b85a10e5a033c7204189897625cc5198a3723ba16841e0839b0311114645a893e811b09bc2c983ed07d602340cf88dd11c224740ba85890b420f04396880f0f7a1ec40998e4b1d0223c447388ed03f20aac488408d84de164c2d1819f08e621bc36c845112ca0234547445188e61b641f383ed07d61cb42288175015a120c420884b101e1eec2d0878913091146396848907ce0fb41f483eb0efe24fc0bb85a10116203c41d84510a5e2522046c3e707d602322c9c5a30b2639ec0cf8975110a04cc4ed812d0b464712442ce7b033e25d42d1888504de292a442c72d0b420f043de85770b85213610283e304051e76978858b019d1b6636c895f0b1229123c6c3ed07d22132340c885149e21b445e465594d614a4519406780ce238c28f88df11c6147c3ce94590caa1e343ec86810ec22972340c86d0d011956244846b0b1a19ec32a92a70e82014c9e048e3a8b216a40338489125a286c471852f1479238e03388df947a21b44a148b38b4a379c0718e7d0d1e1acca358e7a914739f4443d3490d1d1e76244879d1459019e03388b28f3b2944297888680cf019c90480670f3a122441e48658a4a289a41fc52f0a52293a41ec5a70d46454c45185c327c618d4903406791c612241f383ed07d6237c44388650b0220fc03384bb115e20f442182e30902120c27184e50cb202bc36b8115023e249c776893091c71e741eb848911be14bc51b87970b1e1d8451948df9206122451080671291236e297897291a31a9c74e48b5897623723cec8b50f3a25943ce88b5091228dc033891c917b22144a748b58a6e147c45a8a4f10da253a45ac8b30a3e2214324c7d90c9114ce29991488c93192449148b3891228b44ac891100cf12ec03348af87ce0fa40458450910f221c4ac489b8812101c0099440912b2254272479d8f3a147c432c86511b9221e4368a508f3b1d8428f888700ce1e743c68959226a249a443c4890976288441fc86d127d1e7605782910912019c49f808b07ce0fa40808451107e1e72422c83f108922162cf85f1262a51523d9c18d28b11e661c6833d0f663a023c6c95f10da295a324c86d12ed145e09c878c8913122429d85170a8a257a28bc53b0912192428b85451309145e2d4853b10de16a428b853b0912170c52b87990a4a29aa441c1ff08c521be2c785c28a2f14ec24485168f2f1e5c2e145178a2e21b43248a5706fe25da436c3e707da2082432c3e707da240c410c585023a01949ad47cf90421e0427ed1cd07b5122629d85170ec213f43e7886d0b16145c32483e707d621bc432897512fe02b480087b7108e1a8c24488738cb21aea432c3d5063621cc4328f8514a121ce7c28a6490df162c28b83e707da0fac52e8a4b015a40043db87b5023a211c42b84eb0e761222436c6490b1a4f9485d898890a30ae48c544fd8f9e13f4428896489fb145c1c7864907ce0fb41f483eb0b4e124c2e185770b1a250c4a48923126a0c6c41983af129e1bbc292833b027213f4430886710860b8c41087af09c60f6c0b7873b01e61222432c525104521463b085168f9f145c3e7876112391f3e46e864911c20f5428b89030b160f9c1f6811d26b61ed442b84e50a4a0a1448245178f9e067c28b484d8a66218427c45178a2e192447047cf91ea145e32485170f9e25c41ea89390a7607b450789ff104614941428a029047162c1f383ed023a019472047cf891619240cf86a312fd1e168c193508ee31e8497945178c921dc428b8785033e26123c2c785033e19244bb86490b160f9c1f68e41023a1ed442b84eb09ca1b5c36e851f12d60d3c3934517942a1dc428b8a0e8d5f14ec73d45178a2e280c2ce89ff1272160c32489710b521cac1f683eb02ea203c3d8853b125a1aba28bc64912e214d420c85a90b86156c8f781970a2d)) (q (ReplayFast.packedGroup 6 0x13de3ec828289a32a8c0d3828309a22bd427b8ae10c8e2d1a27bc4b1162e069c1418493160e0cdc1c683af05160f6c40d87a1279a2cea268caa3096206842588b170506069c2d3819315c20a2c5a38493160e0ebc1ea80c31ec21a7c19d8e47166206cc36244b1968e4e64141cb4b05062d240d384b1226a2d1a258cb4b159e12c458b8aa309ee2b841418b49034e472457a8b47076a2b3c39684d105120f642808b07056608c459d4501a39207841a58201059e2044434867503a113de55182831692069c58b91c915ea0ed414584d18f32161459d44b196962d1c1418b491676069c8e48af515464f343db87e5072201443718e570c1619641d19471166202c4258895515c112c6106822f0512109e1e786c28507069c3b08b17168e0a0c56783a1055622945838aa3084e4bc43d89277229e067c55d4427823a2cea141cb470ec22c5c551858b09622aec1e085a1084e2b84152806d078a2bd408d8e8128ea1ec4096813324ee233c5838c8f06922294062836906d60cb486382828963067c0d34427841a0efc551817507321d8458b872d034e168459d8e41023a1ec4a3a9277119e202c0968133191e0ac458380c506920f0c194832d0dde1d4434a8e9d096214ec0424299a7be1cf20d3c299169213445a58aa3034e13dc58b8b47084e054413f8b3b15ea1d1c58344f989a60fb62d883ec834f2a8c2688b4b05322d24567839709ee2c5c5a3842702a22cec57a8b07279a0ebc19b87a110360f6c14581a715c113de5a3829916920e8c2688b4b07921e92268c29916922d143b18b1703de2d1a240c2ad26710a665a2875f0eca2d2c14c8b1688a348b498e43ff802e13521f6c7590df60e721f5c3d125890c861438321021e02040a743e98e020fd21b0d1530d461bec380824f0d750d6e39286c525da1b0c317824e85830aac4524299a7322d1a0c9d1f5168d035e2558402819f0ea4343840727f218443a140678c22101a003c2c101ae019c067800700ce15fc0ba83ed07d60a643968599101e214c29681928533035c1608007151e0a6442e87bb1c810a6616080d7151e1cac0038299023a120214cc067000e16e40c940d785320b0406b87b50f76215c1f48a5d00ce0d841ad43e9800e019c2bf817507da0fac39685990aad035e14c800700ce15fc06b8a5128e228f4725899d222e3a044e340d78582001c9e680d713a6205464f85911496392c4d4867d15110d6e0038067032704740c940d780ce14b400380670b3205d439680d685330b0414c8067142a1cb42cc800700ce05d44ff835b01af047406b435b87fe019a160c35b05820a643ec92092732454c50189710dde11421adc2c10532001c033857f02ea0fb41f483eb141209bc532859709a21bbc09c850110c21e844068a5106b64d42228c0670b2e0fb41f4845089a30a6444e8a08858309dc14c89d9273227920a8c70523be158c16081510d261a7c34d81b5117e0522160c2c10ef10a6603387630531109e3988c9f102a0e9c374855b0ab219d433484df05aa0dc436a87550d3e06d214cc4d1053213440338a5d14a2109c34086488533297414c86a314a1138e38386fd0291134603380070a5a21b210ac215027d122638581528903001c0ba83ed07d61e72046c64f2571019e033808c88af106423592ca800f019c0038952828b16bc0a2819c88a304f477d93150a010fc639283f10d89001e003852d1291109e2968527149d0ffe29689fe87cf0f5407043618a5a149c52e826f149d0c5e46384ea8607106c0d9425389a2116c20283ce83270f9c1f6857909c906260f38148800f001c4a781931272062446e419380ce254c3b18965241225620c4c06712a6001c4a7819312be06244a184bd0af60f9c1f683a304de25942cc89490606138c36b874504a61d0a181c06707fe254a129c19312be019c4a98007129e09bc4b289590b321cb40c48943097a15ec1f383ed07d6196433e8481124e02fc42080af101e3a2474b85390fbd064e03389530eca1d7c49c8965273225620c4c189127251c44ac418980ce254c3b183f312c9035e1f383ed07d615e444a4007800e2522067ca570ebe2972059c303062d01662da843c801f16c421c400780ce001c4a9400b8e3a1d12003c0cf09de019c2e983e70016001c2e685cb0ba20fa4129819306c202cc7dd8fb10a7a115c2138e4f0c7a1d7c4458891112e1e4445393ad0cc6003c7df818901ae016407c8eb51ede08fc0278ee7023e058436f8f910e3a3f22059c0cf04a60d84277806707d202cc29e8fd30912397c3b1875f08a2022c46e445193e228b450d9471146502ce067825306c2064c27785cd0b9617441f4842708a202cc229875f0c7a222c44b87910cc6003c7f888ad031102ce1f48451084e17342e585d10c7a222c44b8791001e06244568fd70ebe198a007c00f000e03d4059445188a23f4c22c8e5488a3114c22a8e5e86c315e42ce872d09de174c1f383ed0b9a172c2e8853308a21e3442984e509c6047c0aa875f0e9a1b7c45488a71132222c331836124c2019c1f4853d09ee497c836804d238113de244908120fe4d2400991c0891301e4a20851c86c3019c1f383e906c214f4929924120c201e49a443618b9a172c93041938326033a129c253019d062603383e707d23a3474b81891d11094e0c984bd11b9064e3b189390af2) (q (ReplayFast.packedGroup 6 0x5f42c687330aea39ec4198cb317d61bec38b8f9d1c16135439d811d021a45a205bc011005a06041b083d703421f6433c87d90cfe163482380b7215a064c1d8828f0ec239ec28e853b0b161e649e087d71ab50ffe1ff943686c300b41eb81a1005a00440c087611c3e05f423585a50b1a1ccc2e693e507aa124c2ba88330e360fb437d868518ae135485681131d524f9c90a4011805a064c0c084b106c2177420287b70fca00441adc3d701c900461ad86790caa1d8465b4007800e00422eac0070ba9177601684b107ae17740d0436187ae06841b081930fb2192a340c211027d192e1ad864b0cf31d8468a464ba0021e8440d87b70f3e02b42c5838f07620a3c3cc85f107b61d846ad8de5066a0cec29d86650e4a4bb46cb86eb0e12084a1b0c76106c22fba2eec7610a3b1f645f744b1805a064c0c084b117d513063b08e1e89630e3c6fd8d1120020ec414787a10ec2206c70f83db09260cec6c9435b8ec237fa07dc0a51ced00b601680fb0c6e0d6a14cc6c50cb20a7414c435b86b60604357818106b603ec0cf85a508d6197432586670a3a130207dc18101f617742584663868e22941b48e3c8bbb067c9618c4d1c3e382c1e085a1023a51d409986628963060407d835b033e17740c985a508d639ec29d864b0cce029426087890f6249dc62684b10692147425883c307420a9c1f246679cee470496e464b8b4a004c00a88a28bbb173424585a70792067c2c683ed18ae366428eca752896221a1adc51d030203ec31b835a89ef0f142ee435b83260d6c67f819f1876032c9cc8dff191e1efc3d08e411be10d6e0c992f30f621edc3dd92770fca23340cf939906b612c41a482c10cce399436b86550cca33dc2f78d0685830e8416044b189ee365c68a83b90eed0d6e97987bb119a1edc3f2839b0b16303462185ef186214ec1ad8c030962192a1adc2ab0d8a0d6c32c834f0e7a1b74609466798b23d0465b451d8a3a03ec1828dfb03264bcc3d892772586313470f914f0cc70b7c6c9451d832603ec0c083050cc6313470f851d1a21198e0c9858b0792169c2a891df0dde198c67f8c3b1b0a0ef40658133031e15a43df8d470f42103415384048cc7169c98d848b07fa064c97987b11002154437785a723be36642ec86670cc63132333c34f0dd61c9c86181cb0a764862331cd570f0e364a28ecf410f7e1dc46fd450d823604746a740fb83022fac07d850c84cf160c36e91e281f7064c0cf93991cf62fbc29d8bcb011619745bb863716c60f040c98b8901963d043e1879f0fda0834146826701f61a540528e7d1cee147496e465d85561402286cbd7033e143431bc2a51fcd14360c98b6327322fbc5c48f410f7e1f8c286865516ed17ce106828d045d14365c4939917de064c5b18f410f8a235c3df88c3077e16842c383a10556229436186950ea21bbc28684ad0d8a1b5c31e865923c62e72286cb63175e04cc0a68b890326032c5e5808b09764104957910e860b067c0c0402d8302064c5df839b1b8a18dc6d9858d0f2e147c0728dc90a7636ec6d38e41023a022c3d887b70f6a0e0c3f287ab10ae05ac0d0858d0f2e14ec5df8193005a321c05585a9025a0cd41cd858b02ea1cac7f18ced0a660efc106939b0452202c0f580c503720c146988e7d0d1e35b431e80850a1900b62c687970a7636ec28f8bbf0b1619fc2d4817d0b1a42b42f982a9005903f693880fc8c6f064c5df81a10c6e33b435380e31d3a36ec29d85ef1b4d18de97987b70fca18dc6438655851a192e106878a8c6f18dc324c2a90d8918f637286eb079d18de6dd85ef1b4e14ec0568659211a1b5c36e872706a234c22f7c0ad097614bc2f745f388d642b42ba83f70cb917c604592828bdb0ee409985d3823a51d22e6c58d0a764f922e5c3f709d1147600a91c0873b14ec6d3418183021472175c3b11a2906061ce818105d6068a291c3b70c810bae29187d905d50e760d181811c3a371c3b187d91c410d661ac826685d71d946e241818a3a060496182eb0b9606041ce81a2880b3ba49798c9c873b0a94893836b12a9060617581a30b9a4e642da931b23a61cac1e381931a22364c5f5839b0ba610340c084bd097e37ec6f0839d080a1bac2f6868508dd17b61448d11032632cc10681cb0ada196476d45d397d605d41db85d31aae1ec4159880b041a366465941818b6a4c6c1e3839d1b320f1c206828923a601f40c98cb32856430c0e5884d018a060420145cd85d6068c2e685ca8ba7355c06e8bea8b9b17342e8c3c70bb917362e581930ebe34545f78cb7051a0e6c10686bd0ad9172e3af8e1e85d7164c17545b9854e40da2c9d3991c390bae70e81930346164c5f685b9053e0baa2dcc4bd1fc637f2175ce2100da35642bf82a50b320bac28f83530c8a4aac97682cf0c6e078438a45939c42164c0d1425b8202096c07e45b1855610322c9cd13077e1cb41e385dd17da15fc0ba8d13032632d4106828d0f460e5c05587b11016158c6ac811b03d60acc6ca8349055a43522b1c3c70aaf0e7c3d2453385224fb2291c75f0eca372228ec21d0325140633f86c489ef3d048a78cdc89a31d7c70e44b198060a3460642838f7e1f043b788052559064e0c9828305522d1a141c19305062d1c0d3835d0a01069e33c86c483272b3c26884b1034e0a0c2d38193055e13dc280c4b10341) (ReplayFast.packedGroup 6 0x33023bcc33b29151a4e349941e8c03180444342ef87261de2172c2ef05c900b639c802c8caf0eec32b48bd8eaa372a22ac4552831135e10784d6843f0e5c10f48b5866e523232bc1390cad15b61cb856c915f15fc2de403b889a00ea34bc6230d2d00d62218034915b522c6fa48ab897a2d52383c6a10e0e10849fd48a987620ed468248a38a721064230882308b607fc43288998c1a1b12366c11b28e9197e3d5865e849b1b346e142139ed6093410941798af605e244bc0b1158d22561cb831e82f302c40bc4891823a34ba42dc72b0dba0ce4159811f10b51e6e29885f10af61e6c3cf884310fa121c2a585bc910f33bc1468c888c0318041488c5a910b013410148738402446c103486d8b5621162098845289d1a7e2db90508d0b1a143af869e90cb013420748518a22212e2db883a908b104ca0748418afe05e21acc35927e520fe20c91ee90770e841a982a725d520be2968be490472034393481f9bd61d7c6f646fd8dfa48a201fc55b0ab200fa406c45b0fba1182402c75f1c091f7602694568fb751fc70a47d7872a2e823e3d053209e059c0b290288f7b175c891479d8a5a376a0bfc17f25c9166e00e94308ae314b42988ddf0ebe3772174c59b05d215c20ecd2ed03b11e46686875f1a1d1e3667e875f19f51dfe8be907502aa46e2271c4e30e491dee25e8d008ef30acc08d90028eef34dc3af8d348ee336dc3af8db88edf113c221905e863f15fc18f4757a0021e8440d8e128eab1d543b187651c511d566e7875f1b991d1e22d804d08c11c163758726849b101c308824c8e070a3c5c642f9897a2f6a046c08d05f11bf68b384e1243d1b86697811d17291b6e10786da84a714e412946d9871e0e345fd42538b56106412984568d9b1d7c6e044a38946027235fca9d16464f345774185830a2f3a34cc3370d311af63ee8aa102362bca35ac88f04e91abe3b28e048d4b0d14428469f8a5a2d0a342c52d168119ce2ad877a85371a143398148848b083c14d824485cb000417243df81a20f7c91f469b876a0efc66b4693897e12f46ec451b87ea1084383851a8d07178c2eb86ec8cf30afc194446fa346513a109c24f08de084a2eec6a50fb5172e62a875f18a5164e5aa875f16a50f761ee8765105d0f7658f875f16390e7625586be86f70f1c0664359803e004c09442eb8a5a382a143d0f1244a03a489940cd854e02f2059c0110356163c1ac9135016619ec3a080cd0b4a411c1ee80e5a52e42b2059c1a1035600441ac9135032602cc1448fe706f502ce0d58359002203940c9839d002216942c785c3226a472429d80b310d21b9c37183cf0d7502ce0c982eb016602fc00886590cea4fe414342eb9a8e37c46ff8dd3076a164a143c1930bba003400882870e2e1b8c1e786c305460bac2e586830c9743d43a690f8850f1d141b3836b0c96038c3539453050d192e32586790d0712ec5e5802719ed19e687b90e909c24282325cbe1004e341a2eeccb7076a17721cec5a50b1e170c89a80b31b66321c5df8e4b0f6e1e7c2f8839c81cb03941ac45dd994e31a42c98c928bab19bc11343f3867a046c8834359835637142ea801103260fcc70f83b50d0e0d642c791c90d16355c6f085931c1517560d58011032637ec2c7868b1bc22fac2f78e0a8b97356c7078de50b270e2419e811f07b6207c3354565803e10921eec46b0d9a0f72299c1b5117d0b563518f8522a61c042b283670df60b540da93828a3b134c16a450185aa1d5a260c6fb07c112de08f816c89631a0c3388148880b0f2c8ec435986b232ca1bdc53318b20a3c643435985223712182c05f26cd0bae1da82ea85bf0aa474341e5a6e24bca059c0b3015e02b45bb40b3993a02ac5eb40118326004405981e51c3a0b7c68982891fcd0b7e70e8289051a140465a41e5802207941ad8e1c83cb0b7c1eb81a10022344c16f83b1016606040c98e1d17da0e342d4892d0b1a11ac1bd853b1c1a378c2c2808b0f32196c25b8d59066a0cec06282bd1b2a39f434781e526910b7e0088d13016606040c98dc7060a313c16f8e211e821efc3d083590b1a2fb4202837b814a02ac823867f19690d660088e1c85bf00442c98dc6816700440c982df1b8e02cc144828f1c3a3f9c68940b386f60b7c0d0406f8166063c37787c324ee01bc3f688190d2a0d62059c3b3067604cc0c787c30f8249dc3f68805103202ca1bdc01103260b7c6e38dfd030212c45f6838d200202b42c487b70f421e7c40d85f11bc64b0c71083b50f320f6c70e8d59066a0cec3328d9506f60a8c06f44b1830216a40be801103260b7c6e38dfd1a260ec45f6838d200202b42c487b70f421e643cf881b1ab217c41ed8de3066a0cec6ca853b079a0ae42e187270e4a4bb42af86eb0e12006c0a48e1d196a1a74439802686c3070c14b42df802237f40c98305189e12c468983c506c238845f68589196232d493487b124ee453c16f8d948963164c7108f410f7e1e845f680ad080b08d470643619f0a3872008c02d00224b0c260835b85463f9a05bc6e111561752008c02d0326060400880b706c20d6c1c787611a2a2e242e6849319ee3374683808b0676196a1adc35b28b216340c987611cf632dc28e851f1dd23e743da86590e76383c42b90ad023a172a1b0c02d28b2344405b802d07ae0abc008819303021304235828f0b52)))) (q (q (ReplayFast.packedGroup 6 0x21e42de84bd0d864df4586426b84d619461cf81da84d71d7c05f826b05d22df425e80af055a03645c7828d21b109ae1a4875f078e15ec0ba879d0f621ed43d087ab10f216f425e8ad515f60e5c08d826b025a05ac0438117055a1b1406f942084d71fa439691151bce031457383bf041a202c158835706520a240e986c30d2a09aa312c6e9102a0d1433a86690c03089c39044b7a3e212da2eec36b07c90b9636e9266811f0e940be83cd068a0ae48e193b705ee3f147e082e5044e023a184c139061116be3e288d718f10c2619c83088a470a3c5a945158c02189210cc3f70045028605082191e5e100a289c1390a4514365508e4b1599137ea418e14878b14345ce811f17c108461d287330dd22054269867109bd028e15c83cd02fa1dcc10883a51f8a028a168ccd501ba2e42122c1c30489023e340808e842b3bfc1a2865125b23dc206cc34b0546078440880d90fc2085416841858dae499a0a2c3a30f49028e1a286e91f824edc113813f2239023628888f3011a061479d826f1c0e21441e28599194237d405f8bdb112a375407180a3083214e43a3814489732cd49348ca0895f3a040bd8d4483bf23945b9408d830a144c25e808d03be1f544638b1a83bf023428984bd09723cec0c285dd11de1d8c0ef408d8a2612f479d85af02fa06144798dd501c64b0c20c883f1ff6164c96084af0d6614e41d1808d0a29144e2db85130355198618d88bc8a27144c79d818514f219820bcc599167e05e4553466184de164c42888dd015e17641e880bf21e6198415092ef06a610346cf90e306723582289c5b711e606aa285c5130a161c7a479cf3b030a16dc152912706d6040a349c693191a1d9466146938ec61d7c64544b7867212da0efc1df0d2523c65bd92df108232aa477c8a3162123ae1b4918a91cf0d3424a48dda58e3302463c76316a922be57e875f15f522ae587875f16192286602866118a51fb654980b115591f0e54c80af16d91ee65e1875f17891e767408e4b18dd1e6e7408e4b18e115c609983b90d990ba6555875f15510616288826f030a14442db82e91a0a1d7c68181ef1a010ba60c2851105d215c42bd8d0b0a5a2b941318b8c8ae30ba446e85108987347c3af8d1c85d306141748d21172206144288c5f0cc22ba405787b90af6144497987b70f42211c43c88ef090e33f42a5857085d306143af8ae7097a214462e8599171e05e43c84185a8221444137818484c712f4056811d108208d42a585490f6e1ed44238857090e0ba42734185830a098c2618e0684c714440c28263098622ac3cd8851110e1e745fc820d1c960e5c2b688c71c2e1ed418f8659023a215c2a4920b28ed1e764288cc08f3706145aa84c38a222374131c18504c62f7c0c282630f722ce44288ca5051a144493480ab0f6e1e7c477810101163762131c851030a098c2c9888719822fe4106856d0597198471442638a2206143dc826305962aac057828d17f619843cd88ef17a50b2e4288b7e84c714440c285df0f720b2c42886270f3a1edc3cf87e50986098c14686550be223bc6f74263872e08340ba8b5715822c3c33083c7076e098c0d78289081a2bf2261c5110bbe21440c28c07078e1ee41658c7f1986189c3ce87a110f21ed43fd87b7108e130c3e188ae8987152c243873b0aae0bbc63842cb90a21fb45fd8b7f15562d9c16584c28fdb1c2c42886270f3a1edc3cf87e50fda228414686550be23edc6f748a1869216dc560918b06d2040a3f6c34915ae301c4d0918b018a0da407f828911491f0e47794468f73144447786928f3b1e247258cc285d3196447342639c9602c47c941af873219843958e4b01621ec43db908d10161f9445041858a221cb43af8599077e061442882631c0a2cd4650873107460a341068df5035e30f40be83c70b5e2f6c1cb856d0e1e0c7c32c82b11baa47a41c2841911d620fa0d7cdf50a5a21446508b35035e0ba46c38dd50e163eda131c51111ba098a2efc18d1e75098e4288185077e1d7c3968511166e328c10682631b12177c61f83c70f3a155c6a5479d90a2328c59b839105662f74387c1750f7249a22efc75f030a2cdc2cc85110b6e3d0493b887711de375c2ef85718a6216f2131c20d077e1cb4385834904c630fc8c58bdd056205d493483970f71098e1e1820d051a0efc39681771e82032c3e18f790fda0e441318d4b03a608ca0d7cdf5229e1efc3d0817b17b506162b888f11e7614441e380bd05120d4c4798851017e166447a81850a721c9c374800d035e2f945d08bb316f62a9c19c811f015e426a0d7c1af25be21046c68d5106721c3a0d7cad302f22cfa0c2c0bf0f3a16f443c887d0f421e7c45f88df020206bc8718161030923d61a986a5028e0034a1d81f50c2523ce6ea84190a72208a478c8510b321d7c3a58593197e12f45fb81790fb506be29881af0be115c6288857111bb0e8c2db81028ae32144451875f11e216643a585710b7a21e443e87a10f3e23cc5be8aa911ba2f42479ce4b15aa325c2f78cac91e312e425e8b2a91df106429c88ed86a6208a475c0a124de3c82474c18d0345239e36b947691cb3a0463248e3815e501a3ebc39b0fad238637181488f3b14c43ce48dfa5be22fa46ec08b015e0a3408048db9766392c63d48c78a5a385a45fcaa71c962b4a313c627155602c456b4887851a) (ReplayFast.packedGroup 6 0x13ec28845018ac61a4a27fc57f0eaa0d3c1e3839f07ca0a2427f88dd041a1e8c2b687b510ae38a439d932b1c2d13fe34f875489f70f1c2d844f9993e1d52122c5ff048a115a269c20d0ad9133e3b187651ac9095e0bb81330506063c12b825523b5128615983b72402128213cc2b3076e09e2262c7a127a112f682c843f20a912be25b84ae89730da426244b788921dba258d3fd086e41aa257d46720e9129e041814a892305548bf44838c16474221cc10926a90fa61ba883118f103068af80c12276057481443cb8c5e05221cec79526f50dee1ce845c86eb167434043138cae04e429284b685f31ff40b642db823605b416d8268819b14bc06642db86f61e9a122c69504890b5e3f79390842f0f4c2a382d707de0da416d83e1042e052216dc6e3261d0b5e2f086b10a0109f6292948a84f720642a683128257134c1d4870109f20fa41b8827b025623843a1427b8ab619c4258873f0a3a1b52122c0c5272108461d3827c83df395c02886e30cd219d48e48353055a0b3c16b86c2835f08340d741df879607841a582271a2d06de2d78efa82f314dc2ca41318a761e5a092d3f90d8903fe7a091290ca9031e145833705660dd2054d4450262031a046c1f725c1018e1d282448067028c054808d006604946fd852717b609dc0bc806307aa20cc37780ff071a361c09c833b115903fe2bf85271ad204e407f8d2d042236c46418837274a05ea0bcc6af1b69049603187d9014503fe74087b50f5611140d48d6880c70694019c0a30152023407f81ef1e7616d441984390dde15dc0318bd7153e165c29391d305f200cc16d406381fe028c79d85b5087215dc41986ef00c607bc1d183c90e6602a404685b723a6120c0bc931b03be1ba440a834f036e18343078f710e4e0bec29e817f024a1e54024882d0805077e293859703be1ec43d0885f10f216f4961827b1b0e04e41db8569106e3512241c08d015207bc6fd40ff814602a407f80a3258616dc04681810152028c79d91d303de361c09c84830792149c9ea807d07da20ec25c90c303961ed408a865f1099120e79d85b7011a060429393d5014602a48e981ef1a92361c19c813904d22f6a222c33904d309a4740437b8a821e0a16dcbab05b62f52175c607092109fe09c8135183d09ee3bd8ade84d708545cc811f17a9085608d811d1a8907be9cc80a281ff4e645ed40a3815203fc0518e06819b0e4c19c948a814703fc05480a30ec636d2051c08d015203fc0518dfb2822149c2cc8d8717b637d409c86f3023a0c6443088670efa1e843d7887b046a05ac2de80f51669028e13585271e760f1c0f783a30e6203fc05488a5051237d45ed8b35099a03340518d48819b37d41d1839301ba04843db86d70fca51dc32c8955019a3404650820d015608ba051c0a30dd2085440a426b811a03fc0548dfa83df02a440280ff815207bc07f857f0ec62f7a07fc1ef015202343b187651bfe2f7c7048527071a09ac6a686251bf203fc6c5426b8a4e0cf406e811b0f6a1e8413d87ab10ae206c62081a90272362c1358ca504c60364682426b84fe1b5c9338df883df50440f785971e7602a417585630ee236e45dd91170c4a320c6d88d6902f604e4379826b0f610bae0f78f3b0b6e06ac05483c7028a0bac1bd8e091a9a03743da885705ca37e21bdc75f1a960e4c06e87b10f6e20043f286571b120b0459b8ca301560ab406c86c51a0619642f9433f960602ac63a41ef815202342db8dff1b661d7c0f78dfc83bf12bc0ef42eb97be1d7c5ee42db82720c62168c33d07120f6a15bc3d70a21098e1c583b10e2506a619e82b681ff0cec16d40a98a2202340d48f3b015203fc0bc88330dde15ec8e9826317d62f944178aa71766165c25e8f4484c715ec13185970a4e0cfc59f88bf16161ec409c826b90be0c62131c2eb0af6064c1318e0a82f30f1c27c40ff811a06a40548f3b04d61e6c1e3857b05a2165c0bc8bf9154e2f945bd84bd25be16f443b887d0fd2217c3cf80bd05420a245c680ff0be208341df80c5222a04b418c84a70e9a1bcc97e826482f3165c2bd8179067f12f42de833f11e105e62cb857b15a62d5459f88bf02f21cb407642d18f3615ec3ce426b81520dec79d40ed8f620b443da40a984d63cec0d4857b011a1dcc00885970a4e02a425e88bf154e2d4c3d887b50e56215c0768b3e8153474c293859710661bbc2bd85bd10ee21e442f87a11086236c09c84ff09f620dc2a784cf017e237c241835321e2438c38b833921ee02a49b184448ee73664135c1a90ee6023413585270b2e1344425857b0b7a21e43d08e4b11b91f8e08f8bac8f8b0b8c933479d9c162fac131819284d3046c134479b8a4e0baa3b9c4bd0b2513465fc875f17ed09ae2688e1e835309ac3ec85b703524e64135455390c6154c27d4747827204d460d468182721bcc18c4605823e363a168c85701d909ae4288f3b04d61442076c17501d909ae13583c7028909ae1e3808d0022165c293826b05a2155c31380bf0c0a0ba45db8ba5097a0ce41a990e28c0b149c2cb860485a319442bd860517f60ba45bf84bd0b7a21e43d087e301b2195416846058af61e6c3d088790b7a12f45ab8ad715fa22045a1426b8a4e165c1e3826b0aae1d7c29385970af60ab4340879d17460ba45da84bd0b7a181432b46818b2e15ec3d887a1119e)) (q (ReplayFast.packedGroup 6 0x511c64c83390bc90616a388033030a06042db883b28e2061402c82c705d21d7c1df8b7d051a083415683530d86037c36286950d4219dc1f381d128022f9c11381d30e42099436b87c50fd50ba6019947117f60ab43628659104a2fa20c2c2e90afe51c401980dd0f6a1eec42b88cd09421d7c2bd8ce306920ab4362829d0f22061439044a1872615fca3880331a4215ec156835305323392174c0590cba51c401982e90ebe0ab41a983dd0af61b142ea829d0e421b5c2908cac87bb0ab4184437ba89650c2174d47100660ab41748309a796040a0c0c181171d0ba665785af1985016601980a300b206962db94710355016601983dd00b23cec34282e928de037408d87b50f56069400882cd11560acc19c8d9d02e206e40438116859b0d248c5836903b5069601983dd01460ba406e87b510ae1eac3d8811b072605d4a3786850b660f1c16385b709de15ec45583490582069400685af061e13345ab8ad50dae139439683bf041a0fdc40582b1059a09a42708171025a14f4043819d0f9a0ca422e82ad282e0dea0d2cb410ebe2d0a02ccae90ebe2b9a019c5111b324b0c79d80331e7620cc37791d304de0694008859700b21cac293859506120edc2bd8139067219045bd84a10aa6201a2cacbb30b5e165202ccbf70af6367a019c0590065107e2938597083d13e651591d306ba0ab41a991d50d8906969cc81a4867f0cfc27c41a58fb206922ffc38914fd175663e875f18fd16d61f08892848b0914051457b8afe15ea184cd1d171a149c18445af8dba14822cac57f1b1a15ee293852a8a431484187432d865a0cbc1b481e707dd15b65db875f1769133e60c875f182d07463f383e723aa074400992d2850704f44484177899e1dda09ec11b023e2ef2038cefb027a05dc1c48071066e0acc141454f90ae0b92295c139088909161228d328a3b1a6c67983b71ae508a62bc82288a1b0e4c9e2425384a6228a280c5852655077e2ed81de83df44d40f742e58b060b9227fc3a3268913ee0be86da85070edc14142eb872a216a020c04105d5026604c8094849b0e8c2a388270cde093227cc7c317551386919923b09c245ba276c291154d138e0588ac489a7164438b85470baa1d02239d0a105b243da22bc0d92839013e7f1804e887b189c59c427187620ed45c8422584e20892215c8e316be2ffa1c2c6e5070910062868b2e867f02b419f43e19e7616dc0d583e1058e0a8408943e1858e044c1e8840d0a2102a6a22844301510e1637583e1018507260e491fc833705f40cd4381873e239a17bc5db0bae1c52162cd9f0ebe368215bc42b208509661e4840c846f0a349c840a1873e0282114c52b05ed06063af8b908227013c79d40a1869a0ab49ce404f809e02840898cd08143044c02780a10146096426140a18a22366405041138fb2013c089856319aa028ca38875f19a5044e02782b7198e33cc05182590ebe33c206ac0ad01563192027c04f02263664288404f8226013c06a87d915f1035602782b702260f5414285b50e9616dc01982370802144421e8181174231b42bf852708e6083426980ab072e1e8c3db87b50f3e1f9442b80d5045214746a842378fb2044e02783810a22138c1d180a3003216444138731078e05f42d9846b0aea02f42f183c702fa0d4c22b8237032e0e1408982c509aa1c2c3e54457a22a115c282872489c70e0402783f19ac61d7c6b040d587e2035222bc5b3284e18bc8f9832288030a3463643f1897e2be21c0c5110ba214441c083a7a8e2028a1c0c04f0a220ab43628659115e0e04106828d0ada0e9a1f3c2010fea13c21d3cba50ebe2e8a1c0cc6f0ebe31c2126c53909c5072e29c83f082ff4a241c0404f8a2205fc6cc804e82ff013c28880a1873e16d41ea873304de477c03e80c307da1aa405090c3039621340bf928700920f9a122c7550b2213e2027c04f048a028c12c83c7049a10341568bf8849b0e7c1e3875f0f4a2fda122c0a3048a0e9c2c8900709f1091615b87b9009f0adc0518259009d040e14684d2809f040c3af804f163a158c2c9404f820609143af83bf0e5a15fc200821b072e08343d180ab051a134c38787b10f6e1e8432c82b110be1f9443c82290372013c2cc857f0b6e09340c082531b5a51b417bc4bf0b7909362cc85270b7a370425f83751b5a35c412683450d763b6c39086ff079d013e1cf834f05ee0bd431e824d230a4ec4027849a88031404181c67f0c910936372863d08020c0c35d4245877e16dc3aa834f078e0e7c1f28289049a21440c088dd0f4613b43d884bf0fd2091440f424d8eaa0e7c1e3834f07ca0a243af83bf0e5a15fc1268397041a1e8c055870f0f6e1ed415887e510ae08a40dc82f705ea1b5c08a92551c2909363aa85b720a22372081c2590b6e093458f81030b2509362db824d10a2060422b84fb0f4602ac14687b70f3e094c27f8daf0a83022c25f810089ff16dc08144fb8b6e040c3494457910e237410687a30ada1ed442b84ed0b76115a276c7a30f6e1e7c055857f118a0404062808b0bfe207a22bc57f097e38a470b881f0e7604742ff84570a7213b41fb9388849b11cc2bf85b70b2e149c27f84fb0a020e5c10687a301560a342b687b70f6a1e843f2885710f208a42de84bf0a3a0934081c39f0205147608e84cd24aa139439d8e690ed221ac41544fb89fe) (q (ReplayFast.packedGroup 6 0x1d2477842f586fa000417a454786720acc36e90ce89870acc08d8ca8842f1d3431182170dee173c2e486170d2d085e31188b1109e227c44786970b8e18fa0f4c4c30afa30542c881df8986160c6b0858f15f22e840ef8d491aa217bc3458d3e83bf130c5d08af90b0635842c7868718da02ac2ca8d571aa24d6c3db87b50fca215c28086d70e8219649028cd103be085c6b141df89862e846a8935b0f6e1f942c18d610d0e31b457c80ab0b1e16546ab87b510ae140436b87410cb24814668866f0e8a0da43d0881b0f62217c2a383b506ea38bc694833503be07a22cac57d182a130c2c18d610b52164e29b886e8b0715f460a84c31aa2160c6b1819f0ec234ca2c1c57d182a474c69485831aae04e4292857d182a130c0cf8d3317421f5c3bc4591833e34ca2c1c57d182a130c0cf8d330636521a2bfc59f026a174a2bec12315f22e8426182811ac606c42458d610d2a162c9618cd1046e15f4636423781960ef49348f81046d15f61408d991ac5006600c923c8af7006495d457980322c222b6c01915c5154e00c8d188a9300645a645418032380a29ec01917e514e600c8b188a630064599452d80321d9a293c0190ed9148e00c876a8a4300646bd45118032366a27fc019167913ae00c8c4489cf00646de44e18032386a268c0191b51133e00c8af6898700646ae44c18032357a25fc01915a112de00c8cba895f006465c44a180322de223bc019179911d600c8aa4884300645a7441f803238021fac01918a10fc600c8e2687c300645a843dd803237a216ac019164d0a062d08ba11aa2047414087b124ee04dc9d7914f1f42355c0968d29020a3342140d2f125fe35846a4868718da06561cb86b680df0cec09983b3051e032c037400f80322ec40078ba7033e2ecc5ad800f174e1f049cc8bb715323d041ad8b82801f003c5da87c10ec22ecc5db92090fb22ebca2a8b5a801f2ecc00782d5176d003e00c87c1001e2ec489a8b6d103a2e9c1ee8a98801f00645d891350b1e003ca38819f176e2a6405f8b5b078216847a081951706031415284ff0d4e0a0431643dd80320ed45d88e2f067a47245c943d3a2ea10b48bd43a79bd652246d5436b81c606821abc09b173d0c7e40b80570ccd0c5e2049191009a405a184c7350e6e0522174c2e905d50bfe2c783f485d70f4c40442e9898247da162c0190ec21f645a8426586ce3cfa126c079084900ee252809c807300e42fd803a848b12bc25b844d285908a62918ae6844716942ba421d8032179a064c019019107ae2c186dd0e5607ac409880f10ae2304275847904cd07ae2c186dd08ee11d418b82668367006410e8ae2834b006410e417786ae4802089c29f1bd90376005832e8147047c08d8be8809f2ecc5858d6f2002361a00cc019014603742da80190146013c06e82448147037405181a501ba013c00c83e102ed040e35191530e021aec37d81b281bb006406e404f87c2013c1d189550032044a027c04f00320fc406ed2c30225013e9cc83a707c24e6400c80a30bbe013c00c84ce80b30cf43e740338696180200cc5b7035601642db883b00322dec0f585b710760064184852d074600cc05185910e8a1b5c111835300b2037429081210f4232cc2a48879049a08a464a401983d60e8c01980a30b221d1436b88270cb2006413282230b6e0d4c975828912aa1cc4162852d0bbe040c250817d0af20e4402c803317f22e342cc83bf041a11ac2d985750996139c429885905c61fa43f28879045e08a42de80eb179e08dc20d8792820707ac11183a312aa00cc05188270cb20b142c887450dae16dc1a992eb051202ac3d181030a421edc175879f0a810b161ee810305d1099608d811f07b9088e0f583a30e62016401982c70b6e0994553946f0d7a028c29680dd0d0e00642c887b50e8a215c36b852109d2139c0c983f709960d4c975846b25b610842d5944b05fe15d20f5c059006616dc268857f072603743dd88cd0bbe172c41d88dd03d6130c150895506d6138420f84bf00224bbc16282b30672367411187db04ce0c7c2cc8e2889c315fc02c80330b76379c071812d0fc2111416244bf80b200cc268859301ba1edc3cf85b7107623740558541103e07ac26182a106a6107c0808011010e14e410487c70bd219120f5c0590066164c26885b70bbe172c1e3883b11ba02ac1a980dd0f6a215c3d587b70f3e1ec43f4811b072615fc0ba820d051a150440f87db0a5a12fc714872d0b320efc711884103d61c3c162826902e204b40778356897f14b402c80330e560b9436e8e230022139c16285390832051c265944e894301645b243dd80b22f92184c05919550bae02c8cf9049a3442174c0591a15099602c8b3e83a74fc4641405986b601620e5c349114a23ac0d141858672195c09c88070f5a50ba0c0c3370bfd01662888033014651c401981d3030200cc79d9471030a00440e98851078e016415683530f4a072c1b4918b0ada0ce4132875f16fa2f4414684bf242d09961db8bfb16fe2f4c2be820d0a620bac5f441d39e7651c40c2801110a20f1c02c803301ba1ed43d581d3055a0d4c3d281cb06d21e348c584bf04ca16642fa426599ca046c0458531067205c20e9d47103a61d7c2cc82ad06a60f740e58c97097e17d20e9c0dd0f6a1eac1e38033055a0d4c3d281cb06d2462c08d830918fe) (ReplayFast.packedGroup 6 0x381c1da82111bf6048420f91c903d20b6c65080ab0522087a16dc41f239207a48ce8df50dae149418742699bf60e3420f84931b0e0cec09c827d1be908c69618d00843f0e341f942118ec238120c6c7611c0d05fe0f4811f17c9048655380718a9201c455e821f16a6051c0cf8b1b071a2cfc2c2817f16aa0ed4266858f239207a418985250f320cf4585948b024204b436b919d0e8a14541b4919482ff15240388abd043e2d4c0a3819f16362cfc2d483d50eb2084437781e9154e474c585833b0a4a04e4134414780e22af40c9814706362d520a3c1470a92064c10f8b530b1e14dc28d8b3f0a9201c455e8aa70b0a067c58d83b5043e2d4c8e481e90f321cb40c98ad30a2a05fc9778b0a828f15240388abd033e2c6c59f8aa726b61e8440d838d0326087c5a9814716160cec1d791c906360f6c0f48b550c720acc39686d70462063213dd2c30a2909a616d853f04d1087e0388abd0a92087c58d838f0ec22d54249831b1616064c553833b027209f459f421f80e20b9c55e418da33a2b4a0bfc337056614342c28231043e0602038c17f0a920d045a9872b031a064c13d8b1b0ec22d542498b0b0c7601c437782eb15c909ee0c681930b3e05fc2a4827b16aa1544377845109262c2a13dc18d03260d045a9817f0782190c553418d954e09ec58581330772063458d834116a605fc2a4858b023615a4a3a86ef0b4215445aa427b831a2c6c2a482578a6e09ea0c6c34116a606345858761070906360bf833d07660d045a983950e560acc3b08b550faa2b9412b818c870b12d45aa4341824605fc1a081930a92014436b8b3f0a4a0c3c5534341954e15240d88b550b4205fc29b8b3f279a1ec493b931d161609ee1a48bf082ff07a4091827b02fe2d541e085a106822a9c2a491c916a651d408e8b3e868304cc09a8b0b0912064a13dc12d02fe2d549d787bf0f4215248e48b53070a2a9a0bfc2e7157a152455381b116a60e7c9618ae5077a09ec58584b505720d040c9859f026a51d408a817e84f70b9c55e8549154e06c45a9827b0f7e1e841c2ce41167d0b9e0cf854884f73bec137819284bb2ca467c828f1b5508961a8872481e732cc13d8225180a03cc257825d19120b9c12e8c8903d20cf40f48145023632ac0068525069645ba12ec19f095d03ce0a284af044a3014079819f191103ce1128c0504f632cc07987b10f42200440d8c7b04ba0ebc1c683d7095e04e419d864107b607a428a91c9197e0d443b08cc1070a1c9a079cc7b075e0e342578225180a32cc22b8cbf239207a412e81390676046c32085170306201c56980f30f5a05a222bd2f1023a32aa12ec6ef0de620cc660422584f632cc2578145044a322412e81e9094231ec22b8ad2894312bc173d1c905ce32fa22bc38d095e3bec3df87a1099239ec6504225895e09740f4839f069e115c1d683c107720ef41f28cc118f6089462d4457895e09740f491c9197e32cc0a2857f195509ee6598cab04f630140a284af04ba07a48e48cbf0afe0f041de8cc12586316a13dccb3028a12bc655853b192a147c08e827b03d2472465f92f10f6a1eac569808b02d604e40cf8c7b19120b9e24987f084f712bc655811d0a7632549e6819f0f6a2b4c64487ab067a19aa12ec1450726097428f8537196632ac09a830f0b0a522c36e947305ce0cf465f83ad191205e405e425d828a32ac9e687b124ee097465993c9026e31ec2498cc084bb168c1c993cd0f620974096813318f61c2c28c84cb0ce609ec36b81210a5e1a2c64a427b86961c8a12ed277275e330424987d518f6316c1598339263a153412e41858cb2151a0a2c53304f62dfc0a28b590942067c54a8b6f076a0cf42da8b770b6e147c29d8b7116ea061408f8b6d0cd61eac40e8b7b08ae0b422dbc14516b212840cf8b6f04f62dfc2d4876110de2df22dac5b516fa128429b84a1028a0dfc5ac45b5894205145ac819f0b6e2dba299c4a10a662dbc13d8b7f16d647242da45b784f61d845bf4533828a2d640cf84a084f705145ac83d504f50d7641986fb018618bc299835c84f73e145bd4145828a2dea0c6c133030209ec45a4145831a05140d045b58ec22df20a2cb750b6e2ddc0a2835b16d105160a285b48b6f12842d18537125a21bc15683530d861b14393863d0905051654a8f410f821df43df82e306ea2db41e1865116d60b940a28b7c8b6b4e645bf41b3897617aa0bcc2a102f206ca2d9d2710be116be171850081cb16340728e768b574294872816521f50a06a25934923fd050e2eb814282f30a8415682a702f20a0468e848b1a3e2b9462d83e3033e2e346078ee90f6249dc09b914f1a2233842ccc53717e10b5e2c690ac85032b9462d848b1a3e067c6078e570cb2163c5c680ab1a1638b43d887b724ee211c64780c51cfa34043458ff319f105e615082ad054e05e468f81b11a3a2e342d28ae518b6477c137819f19c2004477493c7181d05e615682a115ca0a9c5c68353033e303c0bc8d1d074601442c7812723921b5c1408d0b0e4a147c29b830f1a2105e662d8b8d033e303c2d083c115ca1a5477487b124ee233c9d78751025a1bbc09b81791a210ade1de80cb05ae3c320b3c599056e059c0b290228b3340ec8d581632279165e31380ab17bd0b2e66082cb1c0d16564508c3c8b232dec8028bda8b0704d409c8c228afb))))) (q (q (q (ReplayFast.packedGroup 6 0x31dc0138cda830733145c98c611a4e009c69141818302060c10e8ba517360fa45ce421d8cb6351463380271999060e6988b950d5634ba0c0c2b30306196c0c08dc311aa36ea0c1c2b30422060c1fc811f22f24564188913e83072fa446a8be08303196c08d81710f521eac3d087f9103a060c2fb84c30302088464d40c780de03ec0ba83831b4a33d46ef8d3b018e32420f2c43f22e5064637186e7079d0226250808881ff51dc43481aa80df01bc5e8847701fe2ee40f78bce82ef04cc12b80fa81ff51645e7847700de2f4407f8337179503fe0378bd108ee47245cb819f17722a7489a81450522163c1ae8bd3076a0b4440e87ab103220043f4881b0e5a0cf42d4865701f60f345e4849d001a14940b6812d069603640ce8edf170e03140bb406f83222f4c0f28b9701fe2f2c0378bb908ee067c5ae81370f7e0b8c1728bc883cb01bc5dc821d03ca09645e941e580de2ee410e81f901f603fc5e584770de60eec0cf81e516b9087607f8bcb00de2ee423b828903222f4c5e7819f054a0aac5ae8b87224a051454e82b70e9a07962a18bc8832303fc5e5806f177211dc2a886ef033e2d7454e859f026a07940c887c10efa0c645e441e581964b0c5c341d59d5251920e5c7531f0903fe23b8537179e07545e984770b4601bc5dc892d03962d7407f82ab058203ec8a787bf0ff20d045e48f6b172e12741ca82b3067247aa07fcbc7153a2d740a280bf084e03fc5c3806f177201b45cb82a50e721a9c3608bc9093a0034176822d0dba42a20eac06f04de2ee20e5c47700de067c5dc406f88a22a7423b8bcf0c8e2e1c24980fb00de1f645ae40fb83aa359c580852101f635fc0d88d811752067c60e81cb18e635f4a388d751c961ec493b8f410c6e33620e5c52101f6072c6bf40fb975207546b38b010a42162c1178cd901f631cc77487b124ee067c60e8f41046e17146c040fb845e336429081d51ace2c0413c821d183a3d040f287bf1aea35f43d0867f01f61e2213cc1d51ace36646c0422f9afa07546b385210c8e01b46c08d2527a21ec493b822f18e609e46ba819f183a323c9d780c50eea4c2213cc8811aed08be0ea84f71acd08760cf852083ab08746bf8d7d03aa08bc3ec8c1c845f14840ea8647250a48248a98d790dde150c6bb421d8a4247246928b011752051c63981cba26a35f20a3c11b07120a440558183043e1edc1af9285028e1f9411782e90cb2069637388688083137402041a3893a4bc46a04147875e0ed46c040cd834a0062064c1a505a902f60648019803202f40a381a2817b00640d581a308ea02f437780cd0692158c26782ad03961c8439281930dae147c18784fe819b02f40d1831507c215e437983b2817b068c18a83e1043a11d405e856d00da133c06c80cd0af20eec159833906a6131413c40bd83460f1c25f831507c21cb423a839702ea08341df82ad06a602f42068421099e06bc2c593d10a621ec43dd8e23119a0a642bc4315834613e40d5427fa79a232c133427991a6200c18a421d8b3a0eca0f1c0cd035505e6055821e819b23a400c827f0a220fd43ec84210032087426082b30a7a0e4c08d817507e20e141dd80cd0aa605e41b2927503064bfc05280ab0a82078c25b4179803208742608421019a154c0bc93e0819b0fc41dd838506720acc29e8393023600641bc84b705560e8413c820b095e060c3d888010cae033427044af896e0294056824b0af6150213cc39305660e141f883bb06f212dc0ba836504f249d40dc818325fe029485e854086f305d4055820d06f10ece066819286373864177427f8766068a09fc13f0cf200ba068c0d106361134219906c84d309a413f8d84844716342358222887b086c2cb843c8943086c21387d101562f1a244c48902c605648094489a126057480841d3859a074c0558bba89030a0c09e8b9488f72f045fc876117ed115e3b08b3888a72d045a18761162911463b08bd282ff07a408d817e884f0b343e8441f970a33ac2f78ce887e745d40ab91b087bf132405685b2819b069406642cd815a02bc0a242c5890206aa0a3c5d103550336066853907be108416280cd07be1982066c1470032094c16a8475099e0b342b68de725de04b42bc80cd09fd0b361ef842108ea051c267811b25e21ec441d84bf003205d41ca872b041a388c166857887bf47e429c83b3878e0e8c3d28018870b1cb439583f0828f03240d583c709de155c0a343439b6202b45de4341834e109a04bc343012d0cde2d1859286371124068c4b1089e4ff2014c3df01a200a2189c50908a62b2a175d02d087e40c2173d235247211ec87242db813a4fd2134c27f026630ea108cbdf17ae2f541f48baa82a7107c13491c91c0a054c6fd82db187a08c470383c117b615fc6fa4153842236d420f92bd0462381c0a98d8705ce38142d08bdb0bda37d20a9c2e71c0a09a41188e07042236d420f819f187a0f042d0870b17b6054c0969475023a37d2173c41f239209a216dc41f0422067c6da4269883e09a41088db5033e30f409a8dfb0266095c6c3426983d208c470382111b6a107c0cf8c3d17b64ebc1c987bf0f424d446fa4231842236d420f819f024208c461e841f042236d45ed81b11c0a162c2d393190d2a08dc6cc8ca084232f6c0c6c41f0422168c0c685931c0906361eb81a104220c6c0c6421184d2) (ReplayFast.packedGroup 6 0x44c596853702620cec97780fa82633ba43d0881b0f6e1f9414880c900e204f42d1821b02620d7c3c58182828f044c03892c3019230dc596806f027a47246a192ef028d044ea2c818d00e23d74089418d80e24b0c64c40718ec251640388b2b031a325c1da81b31c5e06ac0388b2b1bd6063464b81b300de06443db87e50f621fa446780ab02ea0ed4717833505224a4c39683d7079a036467d82d10be608346a0865910161a94059859d0d761a5443841b380e22cac0c68c9710361e8403781919c5a37720c6c0710e960f5c0c68761074e350415481c306a23ecc104807722ae024a0c6c389031a01c41da81910ec230d419e81b319f60a3c93c41b380e20f5c3a5835b074d06460c68071076a1d2c1eb8761074e01bc1818dd7015a087c147829f19f506360388761165501c6064818d00de032439c83b5004e1a1c8e4819100e234fa072c0e5208e0a0473e41ab867603ea0c6c3d701120682082c08900de472424e818d1b4a34ec6178dd100a206c41c985890dae377c0c3831b07821ec407d947324ee04140d5418d80de06340bc81a1279a1ed442b87b124ee1614013805103621b5c18d926701f637b40d5c1ab069206cc2cc8c3083673d049d7817719ed06ae0d88b2d156a064c0bb93ae831b47240c68a791a55063603793cd0f6249dc082ca7918524b0c6d78137275e453c6d3812d020a03ea044c027033e36ac8e4800d093a009c6ed802700de06342c091c903be0cf40cf80891bda0ed43cc929904ba46745f184fa8113163c24981ed08621bd407d8089017e0cec84d41a99a724f346e84179a392009c0f4407180e24a640bc4191992a009c64b4183925a376209ec06f1bca0f7409e8def0b1e47246a183931bbe14942c29351061e14ac3da87a10dae03ec3d5881b00a246743a28daf19320da419e81a904c604b48ca8cfc827b37940c18daf032204f46a141a58a4a047415a9350827b0f740cf8c37027a2cb20c1cde5165a060c6a18191a7a21ed442b82e51bbd060e6f6839b1bbe4d443d887b524ee215ca2a8501186e1b5c39d815101f6023c64c8f9d01b233f20a8c139067609f209ec1350b3e0f741c08cfd1e1a1efc3d0813d1bde014436b85af1bbd04f61c08cfd077a0d347749475193204541538360826338bc3b08c9881ab156ca4040c7952e0b345cc403781aa00da030c40727f2069201cc42b0fda2ada013c739004e078c2c780610072031c028403980721ce401381e30b1e04c201cc739004e078c8e4813d0df2054413586bd093a12ec0459135059a02fc80b8061007207fc36141518e72009c0f191c9001a00e42c7813d0e8a1d6c1c388690cea1be40308335036614ec29b871b080e054436181ff03030bac223844d22e90546059873903c644d405f806f011208bc13e90a721561d346ef413d804e1ce40f1815100c103861668bd50156326a040c4892145018639c802703c6163c0f787970e72009c0f181ef0342075c0da8739004e078c29d80390d7619a433a8659066e07bc05986c3054644d48e4858f0b520d74006806101c216b4040849d027a04e48d4843f234904f60c1811b0fc502068b5913d22da10fc11740618102018407d8339067634aa040c081067a04f2040c18306761b82030c0b30302022c05f800d0a3e0a24040808500c21b5c38b81ab032216b43ca8f88832306440fd81e503060cfc164909483cb04e41839146832340d48089023061a0cfa030c17d00c10606006817d0a3e06040c886bd0dae0204030c7450e4201843148367094a0672070c00d01c21af424e808b0979075e01c867b0d7506d639c802703c614ec01c840727f24e2c43441b38e72009c2a281e2810302041e940dd897203720a8c58f018f1c74a1f4027858a009c0f781a0804f0d2c16280c70cf619f405f8625001a0f340cf86750cd2089c32c81510e4a1c8428f853b0a6e1b5c37193f9016606d430c80d903ce3cb419783e7056204b414481ab004e1af48b6909b03ae45aa013c027028a01bca1787a90f56210c171881d03ca2eec0d98bbc83cb09c4717402783ca0e34a458027023606a43fe82dc804f009c6a241ab817e06440d581e5071a0cf40138c65042a22a466580ab1cf20de2013c38d07be33240138c6283cb07946968d2f0bde34aa0f2c30f072636941ef8db08357051403781ab083e2eec5de8b95178a08341df82cd097616041c8872d0aa906ae0a2833d04e20e2c5c08b9b174a2e6410685810e5a0b3425d85548323064454d833d152d06460d5833d03222bc20d5cb15061e2bb20c8c33d15b2009c561418180de2c445648b21004e2b72070c0bf213640ac8b584470111031e35d80398072031c39486c4818f1ce401c81e30d724ce40d540398b1e50fc3538038810310cc0f24039832221a433a86690066163c3a283670a761be49fc86b9239200340288337226a031c0c08029093a08bc01c863325a6007c009808101c2068201cc02904060f9c278871b0f2a087489d9141227e00e489c422f81f604e4059421da05e408c81388752069060604293490406004c27840c7832221a433a86690066163c3a283870a761be49fc86b90cb2472400680510a3e0cdc89a8695010e131c1f383350e36143c1e782c3250e031c0c08183043a35ac1c18ba6843b08740a28b8317562eb414583f9023e458210ec65b1b06)) (q (ReplayFast.packedGroup 6 0x1b940e08fb2846f109401442318cfe42b210ec6c30a761994362864d03de1c92062c4eb043a312c0628c0b0c8e311a062d459185613ac10e8c4b16c206c46248ab91b32300477487b70fca169c8ef8c2109161a5414683b70e2219540628c391092311a117c53b12590876623945918562ae40138c4909d62d8410e8c3925e61ec446780ad055a0d4c36286c30cb21a5484686d70e4e1c841ad85370dde302c62183bf229908760138c4909d651646158b610736162c15683531572008418186c31886300434a8ee90f621eec46788cd18f20a6461042158c625132109c39b07320512106c6b9270107be36583ca83cb06a40ca924c80db111c03641e3888601b20efc4bb00d9076e220806c83af10fc03641c387f601b20dac52900d906ce21d806c835f10dc03641ab886a01b20d4c43300d9068e217806c832b10b40364191885201b20c7c44f00d90636226806c830711240364059871201620c0c175035d031e31380c6827f0f3409f417ba8d214720bcc36f05e902f68e480bc80370c2400d41778612108a0b3c52f00d905763818bc082b3168c29b892d08321a2c8f7855b02b9022e045806c8247048c0ac416381e24072091c12302cd05762ae92d5095615840cb88ed0341031e21e8ca4807700ec2124037806e031a0acc1670f1e05640ae902a828f1dfc0a3815902c641020a3d17d22820574818413d848a118c03641318b120c6a051c0a319a9048e0ab815f02b640ca089d27f2779041623e8fd88207028c5d240fb830201b2076c60d267903468ea832481733cbc3ca80b881931184068806c81532264a1b40a185ce438423c90e280531174014806c811302a4036407187f201b2037c753050901b6038806d1b5601b4038806f039636ba037c06f00da01c40818dad073603240448da70b3a13440508c290b5236942c28b110e5a14949a887b10f6a217c42b83750a020b9407d86d71a56023c640892d0156368c05f80ed21e1040e036807109a20324050837f1851032603680710112369c0508c2900de36942c28b1109a2147c2e080c9020a05e434383930a560c3c9e68c8101f61b5c3db80ab079a134c3a091970fca19641b485f3286a339a064c06f00da01c46d284d1023a02242e0851f1b4e13342ce85850e5a05d46d68e410f621ed442f880f10ae0dd4232850105ca139407d86d71a560fdc1a28dab0192368c24b829d0e4103260368071014230a40448da71b4a01bc72087b110be0dd407d87b510ae140436b82e51a56023c6408dab0f6e1f94588865501b2339a044c0c900da01c40508c2909a214dc73d8088819301b403880a118522c44268806f1b5a032464085371b56040c6d18ee90f6e1f9432a8ce701c62342064c07100da13446d68537014230a40378da50b0a36ac081943f0ab61c1c95080fb042634ac36e831a8143048c036c0c9033e01b405086bf02260284036806f093a4bfc0ca81a90d0e32449e68c6282270284036806f034601b403793d1279a3772050c0a123920322050c0a100da01bc0898789014a390459192f31dd237446488ddb0b620aac33f8264822701b4064806f165637749a8811d02f608d41aa92ff192e02946eb81311bde154424586ef0c5e150c6f1870d022504c6036806f02f6325c08e92ff1bae04c407d80c9229e1f043be83750042378a098c2a703f10286036806f014230d47208c2e82270a6c73b40a180da01bc617811d02f62ff43438c2d25fe2ad2036c0c9022602840cf8c110192472403640a1819201b42c78c9f019201b40d881130f6249dc6a193af026e05dc69e406d8192044c3d8927700da13bc0c1813101921ec493b806d09de060c42f839f033e30bc61980a103b604f41ba80fa81970d3c15381c328f901b6065801100da03240898131833e3042036c0c90f6e1f940cf8f6b186a30cc010806d185a302455a865517fa0aac1a040cb82261ec493b801104de04c407d914f077204cc5968d43031e032c67e806d1bd9044e3d892770192044c0a3818d0022060e77d813703050636064819f0f6a215c0a38c35022630c41728c2e830703ec249813c828f044c3da88570f6249dc064806f00a2067c36b8147186214046174147819206c409e819f074601c49d7812d261204141e1834907de1c241964113826203ec06481130a6e051c0cf8c32828f1ed43fd806f05de1b5c3d888010f0e1bbc38f413184ae0322089c18302620324249813d028e1ce400881470f6a215c3d8927701920b9409b81128307032412b8130828f04c40648027028e095c6f141478262009c3d892770192124c6f78137030504c63d8880124ee032407d8131004e067c0a38c35229e37ba0c1c19f186904c603780fb05660ce468d8130828f067c2a8864704de1bbc00887870a263022098d39901921ec493b8ddf229e044e0cf8c2e820701c401084d080e3044c06483d700e2124c07d928500de0e34081833b026214dc0598151164633d43ae8dd0826303240388131241220f2098c10300de0e3408980c900e2124c94280fb07ae097459487570461040e037838d019201c424980fb07ae040c73d85371bb60544059407180e237b403880271bde0e3c064813d0b4614dc4968dd9165a044c67e828f07620f5c06a806f20021e8440d83db03424a840d541138f6601bc9618071028e37bc064813d186e) (q (ReplayFast.packedGroup 6 0x8dc22a91fe846f08dc03f825504b6095e12b806d03ae41f212dc25b04ba0334235858d031e06347f692651fde0274a2e425d819a096c83e8183210a14dca2e425b819a11ac2c6801704b641f47388e730306088c16d908484b70334235858d031e06347f692651fde0b6c1114257a0d206349274255819a2154023845525b908de11b925d03ae063492388b720e508de0d48229032a2154026924e845306a40d9907c81cb0334235858d0b4a098c072944b1716050c9ee41d18832116a0e1c1350e8e30943b08c268363022c0904193a36206548db40f18326011429291b901e244420c9d10d01e246c2044c45f011104be066853b046d0116022812e806b18840228034830f1a2c0664181a5ba03320bac20308260322069c70b01a505ae116871e82c70d4c36186c50d4e1a840e84131832240fa07cc087028e03e406040fd82c640e205bc60d10c900ce6df829f19d6139c3ec8dc3077e44d46e0872b162a022c4fd8bbd02ea162c1cd83031b620d0c0ef80fd25e61ec43db87bb119e1e7c42388cd0202096c14482550d86069c1a086490d3a1b1c32c873d090a121c36b81c30a96119c01987511ad61bc470880b6822f139c2d4812d027206741e68d6a81bf13342928820819708a41478d1c818b0b9c0904039a106060c83d4019824200e400c8231004e0ab4062819f069e032c155840d03f22acc05f812728260eb45828b0d0afe059c03881930a6e43aa062c027007208c435e80c501be2c145758b0d02ce01c436e84e910ba1eec9e840df855a1b1400c82ad0d7a08c42c488a5070e061c3da87ab05820d240cf8493018a009c9fc84830c8a147c29b81930e42037ca4286910052183c043820102d6078409a8aaf157e2ac45608aad077e0602062c2ad004e00e400c853b0d8a196406283490582120c39340c5960a2bac13f8b0c807306c401c825d0242009c0628b4316820ee4099914f0b4251d43df86bd0f42032c20040398032067c08e8131017a0d3c1cf81b10602006411883810242032c3d280bf06e20aac0ea8071022e4274313803904ae037208bd3e9022d0aae156834f0a761c1410e4117855a4fcc439811725a617a49ae413183620064118858906120aac09886d70dba0d4c3328abf02ce04cc2224131826208c2155cab115f6095c57e41b1846200640d882ab05c20b9412e8abf156222046cc8aac85cb0b8400c819f01890b86037819307720aac118858928e621fc3df87a11c96366456142ab879210341568120846300640f78ab705562c4c54f8231167206c459b849300de2c0c0c983b90afe2cba118c1ef156e16841188af105562c4c54f839f017a2cdc09082ad114a2c0c2f68b2e855708c457882ab1672072c09042ab817a0b82118c23103de2adc00c82ab1672124c0378b030326167c2b88a9e855707bc55b83c10b420aac1728192855707bc55b85a1078200642d185370b862a7c2b886cd05562c0a172c1350d9a2a7a170c761166d07be00c819f162607bc118c309166d07be22b87d9024107069f493f28373037c0f7415d82aa42da093c4e31531037659b8aa901622b5202cc6c30d8a19dc0e083e680373f0400d400fa3f216a406e8525023e0be4187833d07ae003c0938bf700b2217492a84e90aee16041fb8bdd045e2aa40458171062e0364118941c80b30e2419e87af0f0201640b882e10512021c0dc834b0411049e8fc8525061e047c17c80dd001e124c412876105ca196442e8bf900b20a24362400f801e153c5da40dd819a149408f82f90612009c187833d058e0f5c2c785a9001a0c541868bb3051213b40ae834b028a078426b820f080a45bc1d48197024e037218ac525023e0c3c18a431787121ea43d587f9103a13f217cc33d02720be43364315804e2fe48e9883317661bbc1d781390cda1fdc320430d823e016442e92550b020cf429283b505a2054c40e822f0f56022c0b84309804e0482119c08504650c1e2fd92e71116498217ac01d197a052a177d0b921f6057c87242eb8da24da2174c2e903ae065492c42e9a48606a492542e783be054a171c10726510a7614e84948567124415942dd97ba00ac6fb42d5835240ba136c2d503ae09b216ad23100da4162136c18d20a9083673b820d1cf9068e0d191b684c716341318e770cce050c009842504d90b260eb806d20f50b160eb806d20ed0b0e042820485170a2c161924085170b0c036828b20d90b0e0d781b3032a41820c5c6030c12492a082c11d06ea4e940c540a185ce041405042b797ce046c15acd53023a2e8a067c4070c2209cc9fc861504d61af404581df20f641dc18b80950e7602b416682d9019e2e8a159d26324b251ac8dd42b18ab64a840d042ab825a09462ac855b0a6e4712119c2510c5208ca152d231032a48da151c4ab0c52100a14ec36728650a6e11e852310d6223a146c08b051903f66e08bbd06860e6c07e84c88533226479a428d82ce0a320b1c16320810a3603890608517078c82e4285850a43ac0ca90ee850b06bc0f190e6850343a40f190f0813f1694347809f269d09c620a827084fb02b40a942799cee03320e2c0d5038909c6042832e84df213c35a42658a760332131cb8b208d09760cf801884b3048c0de813c84af16842f642458a6a106441441ef8e4e1c940f786c281970d3c155840d06e23f0436286c30196) (ReplayFast.packedGroup 6 0x1a63ca9320800f014401482e7000e041c1329328800f014413282e7032e01a4994859b038200c40258005012e0a941c3826b0d7a0b4c0ef800721d220e4876400783be06b405380ad015e2e6c0dd811900e21f24897923f00d6001a04bc26505ce01a42d682772652012c0e0859b033205f413f825b00a202f40e4822b02f2430c1498097070e066c37281f503ce15ac225814905d21b1432985910596031430d864b023a0382034c02900a30994028806904e6504c40b80cf05a906261e3903e822306cc0c691b680d301441328069009a0dfa034c11100d20144132800d077101a60288069056d0446028826504fe096c0c58ea905ce064411582fb07723d5c08893c10dca041c0cc879508da0624980419184ca062c02b935528720aec1e581d480d3065c18d405183160144132806900a20b9c132889b04ba10949a485e30bae0c541ff8e610952127c390418b806e265a034d2810e41014617382651136021401b86290626004c8e08003132e0f02001c37d06ee000a01bc26505ce00dc034808500a23aa41024051806e0c0c1328393006e0c0c1328051017a09b40ab815b001a04c6309810b83ae40b2028c051055a067c17380110b0609941738069010a0144156803706060f0c119832f06524d5c006837d057e184c08583de80d300dc034802880ef01dc8d881a3208101de09881ab03b646ba034c2651d5200dc18183b9230a00349aa839f2295014601b830304ca01441dc8029001a4614754947c80a300dc13282e7010a081a01bc2e704ca00dc02c81c1060601a403b82011d520142034c093009a014202cc079010a21ca01bc265033e0b9c15682a705424abc01b837b00b20fec20a824d0e420b940c085e30bae0ad4376405984ca0cdc1de403785ce02f400882c70606067c13282a1255e07ec00282a703ea0ab401b837b038208ac8618059113a4cf412688b901ca186402e80c5031606fc2c187c9235246fc8cf910f24fa01a49b0405986060994861933d00a30e1c1528157072a075c0c9403786060f0c01b912b03ea07e201bc26517b20dec1e183030f9a0b9c138819f001a0144988866303e201dc9578005012601341c382a507f6055c1698059006e0642028c30304ca2f641bd82e704e2067c15681f505420cbc957871700a20fec10683bc87f70034193c17f070d0c0e17382650606067c171430384ca0b9c0cf814d07860adc1f08028856f0b9c1328326856b0994173805106061b9c02e868d049a126208fc2b5058e047c15b43f38352064a1cac38707e6055c1ca43b987720b52193cea9040a041c0a6832727821c821dcc3b90c2605540b081ab234d0fe627a83c7835241021dcc2d5078e184c0ab81a9207d0ede31f888b25ce4c9409d83c70e3a41c2088c721093e044214ad191076e0b9418d807b00a6123ca1b82950bb620d216ac2d5077206348bd43f58ec2363a1d6c3ad17d10fc624693f88777513410a889b0bae0c54a1b80171cfd0e1e1dd838687df065c18a43e98616085a1f3c18d03ae394a1f0c4a7029a0afc8f343df844603121c9c39300da06348d84131826240f21eec2b9010a479c89543db8d4e00521e9c2ad0d850f2e1b78222878f41640d49056854b0f1c15243c989ea41aa1e3c1d7035248ba17ec575057a0db417e43bfa6921b0a162c07909464d220c7c18f058a41bc0d49076858b06340d9925885670064549418f858a002204ec2d708d6097404e83c08013063c831800920fe060c83b400985ce399c00483c11135063e0c683bf0792063c44d8009078d063e0c6818f0822002428182b31fca088a159c817080e175c15943c9831a063c93143c79fca0f0613c822300a650dc2ed85d70aca13521dfc18d24950ef622c8272877706a40eb917285ab0b548184237846e0e3c0eb81a9248d08de114823704e508a61149073031a4972141c28302361d846aa43b9836606a48184337809a0cda1dbc25d2321078e0f1917487670d2c3ca43ad97c21bcc5d643a99132102a1d3c18d20590b0e17382650e3a4fcc161802887470b9c079439980ba51ac9fc802883cb07940eb81a924890e5e90e81a924350e560d491ae832342c485a819121650e4e82081d720790b2616490668723488c0ca921c83cb079492d438fa4ba0654927438ba42606549084389859a048201dc07f00750e1e8bd819522e90e160eb90ea80b7016c348864f1d5d0e0e038816724910aae9f18316835f06bc155437f90aa0c6a1bcc4db008906be0c182ab035e078c91f4369818e1d840e9436597761d845ef43619b7e01c40a942ab855649240d492408557075c0ca9256819b0aac06642d785ae0332128c2510199083610680cc845f08bc06641c5838a033210ec21d0199027e04f80cc848b0914066415982b20332010c02101990d7e3ff80cc86bb20a406640d581aa0332111c2230199018603080cc86ab21bc06642ff85fe033218fc31f01990cfe33280cc8673173406643378cce0332196c8b301990c969f280cc863747fc0664319895a033218bd43f019907b60f680cc80a3014406643159cfa0332187ce9d01990c3649680cc861339ec06643039cae0332180d19d01990be62d180cc85cf14dc06642e58b4a0332170c5a90199067e0cf80cc853f170c066427f8b820332131c58f019909762c680cc84b716fc0664237819a)))) (q (q (ReplayFast.packedGroup 6 0x1e000871b04ca000c00580150452001c754871d066a147c00b81a90c3a41c482286c90bf209d41db888b111a0b540b888a711b2015c3d580a923822074144818f0e761b7c29685270e9e0b4200bc2650319005600382650002000c00580270e3a1c6c17383bb002a0634042801d05ca226c12e8ea9002e15bc2b9803d1c6a39b417e873b023d00767378e3b1c8638dc1b18e73022604ea00bc25d07820c748e083f1002e004c16d401584ca0b9c73085d727d21092003c2650002000c005802705ce001c02b91c10d76063c21c801527d24d2200ac26500b20004132871b046e0b9c008871d09ea04e4835925b01161cec1a58b0c801707fc07686c4800f0994173800705aa3bcc778827f113600541e040078006009c000871b04ca0b9c0038011001600741a58649081202e413c400b805e002c44d805100aa0272003c2652382007401780070afa396a017ce5d02aa3c72003c26523820074009801727f21f7c1f880010e360b9c00383c500160b6c111401d80020b9c1d9400b846e01640aa83c8800f0d44000400380021c7413280030e62098c00580bd01fe01ac1b6800700c205fc00ad1c10026005c306933d07e20b5412d82db0639001e000871d000601ac07f8301017a09941738007002a0c9c126802f00b9005600a817f0215005604381db02fe0e9a003c00100061c7403580ff060209941738007010e01cc0148393042a02641f78398800f000c000871d00d60c0405e8007000209940ff871d06f607f404a81e902fe0e8c239822122c9001e0bf90308007000c003807f014e0b9c132809f0362048472e817d04fe096c00a87bd0bb251ac212803b27d200740ce862d20620dc41b3823b04c205fa00ac2e704ca00548e0809f00021bd40d88e5d02fa09fc12d92db08d600c401b82430482029481840a784ca0b9c0018007002a470404f800100fe03141f386f502fa09fc12d81d725b611ac0188037048609041d380a5814a05fa04fc24d005e1ef203fc07f0341026600082e7271d01fe1a98000802b09941738085002e004c9fa842526920b942eb85e102861ef418a87f304ba4b6c235831f1d524cf403f81a103e6005203fc25d04ca05f4254836f02420294045817f1c6d001e001800704ca000401491c100ae0b541a8817e80b304440c440078006000413280ed000e0d44193400380b201fc04c800104ca07fc38e82e70022000c0038351069607f4124809f009a07941748097070e126c39d825f0272181204fc00104ca07fc0fe824906a2001c38e82e710aa001413c827305d2027c12f409980fe016404c409f83ca0b641c34099808e099442a809e80ff016403f827904ca0164173800100220484045871b046e1c7404c40a585ce0af41304099814a00a41fb851f013238540328bf68133063c014901f0e760a541fc907080cb133408e82350b0a019203fc2650052205c16a80c504ca00040148ea9012a1c74090808b20f60b641a881e880b3000413282e700b207fc03c802f286207f412483a3018a026202cc26505ce000438e871b031e016403f889b014e0eec05a901f0e7639b41e040b59c3a226c04280b5026a04e46298d9f02fa0f34199837d078102d644d8e3b1c720f02053c265036101fe13282d701890166132818f00021c7402c82d703620b2482f873b02a601c470a407382aa01b48ba405984ca0b9c0d8805080ab02d4283857c80a3226c72e8e5b078100de19680e4800f0004132835106b1000e000826505ce0d2c2d640018006014401b826505ce001c014826d010a00041c9815700aa056c09889970063088c9f4810d27e9000628391d70a0a08140008222805f01e49a482550629001e001800700f201cc18d400784ca50c40288181000709fc03f800304ca00bc02880a704da056c0ab8131019e1c82001c26505ce001c0178003006e00c40d040498b06364c0998c4c8063379c126861900f2031402c809303f60abc0188095043617f49854003800609941738007004e01240be807f0e4203ec12682c500b2175c2f086bb05521a4207dc02f014e0144132826d02b6055c09880cfa7d2003417982c280ff00bc053800700a2099417383310c6a04bc03f826c8093009c01780a704ca0b9c0038051006e0124198863504da109403fc15b02ae4fa40984049810a0cbc8a980b30272070c0594003805e029c13282e7000e0144001934900f20152001c265000e00bc17380850006029c028872100aa12cc03f84250bae127c024885480ab09b41f3815b1cb900be003826505ce085413f802f06ee12cc0cb83e0805f099400382e523ae1414a3585d705ce08542838083095215d4238802f00aa03ec01380cf0d8503ee132800705ce014401b93290b5a4c0c08383cd07ba07a40bf917522da0cf41b04055805e001c132946b0bae475c31482e7265216b40628107079a009c1ee8cce805f0994003946b0bae0b9c10a862901060214028826d04ae081c102802f01f6058402a80c5004e033e35d82a900b5015682683e920f100be0848055005d029e02882650726099400382e700f24d2420a80a7010a033c0eb91a8819f09940eb919f237a0fa48df40a784ca0b9c003808500a246948cd8393082a01e48da93490616085c8d9400784ca01441528007012e055c1c381c10051025e0c981d707e646ba035c0bd0019) (ReplayFast.packedGroup 6 0xd1c134403b810a0bc444283a88073000409e401581ae030a004c009000a054a004c0010462022c0a9804701660be4037829f056200540bd805107ee09cc01d93f900ce0494004872700720a2439d833505ba36da028c0010462054c02380b305f2035414f82b1002a211403781af027a01e42cd93f30026006c1548fb30d8609ac255801f01ee078c143401b86d2006a023c00109de011409e889b019101160008273035e0cc412682250d061c7a020c083019100fe002803d800206ba01dc001000a032402680a9278207fc3934037833e0532018c3730bb900b61478d1e80571d84013801b81ba006c16680ab17b9006e06e82cd1945005e13f84a2801f005c881400583960014007834b067d003e000800500360684170829f061a2034007802b068a1c94113869d1a12065c016402b801e0004002802706960762007c001000a006c00781a105c20c3440686d7053e15dc2af802701aa4a8400883cd0c161bac9c586110d8a12ac09e80150512445404381f5025a0d2c00082e1061a009c39282df24f60eac0d2832308a6082c0158dc11b622324642402b805637e46878d55015a0ec410f402b8ec20ed43cc8d5280370ab41a486c5067e182c10e400f800a009c000802b00360d2c19f872525da034c36b801103420b8406c830d104600b40cb936d061e0f3c31e82df001e0514a0e876106ca1f4c5c8402d883a0004170830d079a0d2c19f8259033a024425580db0d8607d409f400f97ce003c5d1401b8056001400080d5004e06845e28bc3177a05f417083cd25420c3414f8011177616742668525003612040068b951dea07ac8be401b9776009c5e18001068a0ae419f872525da1c1436b87090372006c1448015028a1f4c5c2402b95362aac013876115510016129800480330ebc7094005805600140138001002200b4172830d053e15dc00c8aff163e2c7454d8b150736041200cc19f07a6006434a8031155500b61eb8027002200b4002800103420b841868037066a337c31a8822805b001401380010e4a0cd4016819f002200ec01bc037161e2aac36c86ab168500ee57f8a9b163a2c541cd86aa806f1d845548b0d16820e34355402d86321b5c0158005005a009c00881a1004e0ab41e986c50d2a1964018908d161a06dc55f4031952606dc54c402d80560014013801116ae2c3c5608efb0f7e4b24555402b800a009c0188037033e00ac5548b1d161a2d041c68151007500ae018803700020b8414f819f000a009c0168b1f15562c3c5a186d9075e0cec0a886990056004457e82891ed61b1436181a7049e105c01f402d8ec200b201dc253002100b60cf8aff15362c541cd93510f62217c1ba8253005900de002802703420ab432e8019019a0acc3628aab15522a6454b914f0cb21efc4618267154100c60028027000600c4013823101ba0684093858704260ab400c80cd0d8a2a5c55086bd030900c60f7819f01ba031c3b0802f912e2a6a00ec4890039005e80d80f521110016000818706120054002872525da208c31a84190e29005635383d306d63422002c35300020c24013825306a2001436186bb05560aa4241841b05da1c5418c400586a2094c0138001000a176c17b816b06321b143088882800b1a541a8800d004e0684129801102f60cd40008309002a001445d840f10ca05d402f879505120aa400b8525003a074c166802b04210076040815d2031005e0708031091242da002c0010342094c00a835d08260f3c3638351001a009c0088309027a220c04881fd0d8a00149bb821b002e00dc00e803b0a4a011401880f11e5e02ec017909c807700ec50c802f22ed00ee973888b047900de00880370a4a4834915921f0c560c1c50c4037808a4584910811f05060eb200bc00111060684129813d03fa00141ae8413083a0d44006802700220c2438c8017197a053c01b803b008a00c48d0403b8a4a1bf201bc0f1006200bc292824705d64412018c139022e0fd46c840178002005c00e802f2152427485184d9008900be240811f0ec20a3c051401d81d203dc897913306f2440a00bc017003e007408f401fa2ca03ac880401d890209ac3b080ad0205005e000909921be010486d401580020c249c484ab10ca1182009c28103060e12005c55d053d001e000835480070c24000c0010e3a1c6c13282e70006001c0058085002a095c01d8013003a0e4c00b818d00da00c49084017859200bc188801f002e41e200fc1d7002e419200ec00300261b0c00580830039005e3a686c90c3a09bc37b401384ca000438e800705ce000c005801500761c6c12b8085042a0e4c01b800700020b9c13280030016005410a83932692004c00f818d002d00ee2fd85f9059206349264037805e00c630e863f268e4ef2017d04d03ae412200ec2e704ca002c21285d700064d2435d80270132065c15493b100b5005e000826500e60d44094401583fe01e41df400b84ca0004003802903fe002c0d48391032a187c38e81e50bf218fc444927d002a07dc1c5401584ca000438d838f05ce4ef43978097002a44ba005c0010e3a001c13281e50bf200a40ff871b05ce002c0eb838f2446187431f888924fa07dc90993bd0e5e025c8988015832e4e3a005c029248e0e5c30e85f90c7e222c44492e724fa002c0fb8855241e1cbc896400b808e012c873915523d9)) (q (ReplayFast.packedGroup 6 0x5c001806f0d4a020403f838d0f42206c0168019008301643b0806a805b00b43b08086807700040be83090006038c6f383d1258604b401d8075017a0cac040807300fe1edc3da879f0f56018c12280090126022c033828907b20fac0b486ad0d660454020406380020c243ca8f2f0176018a03ac20f07a2379c071807500f60bfc27d86b3064101ee03a803b1bce4b0c0718003010201cc26b800301660004184839d0f2a3cbc05d80430112149485140758076379c09692c301c6000c97782450282022c03a808100fe1ed402987ab067a046c0b4407586021b3c27d403b80020c2401d40419f1605da005c07b001500fe03a8040805f00bc01f406188d200fa002c00500c1003e007803e808700140214057800a015a023c047007d006e00d803e803f007c01f4095800a1a22049c0050189009e0028027007d024600284de8117022c01f408d859a00fa044c00502fd021e00280ca810b00141654083800a1452040c00508f501fe800803e80f70a4401f407981ee00fa03bc0af007d01ce056803e80db03ac01f406b800a3682033c101007d019600285d880bb039c01f4059800a367a029c00503d101460028cbe809f00145e0404d800a0aba016c03f000a00b2025c3ed0dd600c2022c003034100fe0028120806f065c2b3402fa11242840779010804f09f423d40238a4a0192009c00108c500460008022801703cc002c00b05ca000418681cb004e00140118067007e04f411c8013000601e40498009004a18a4198825106b6156c43687f50552005c008801b005d00c6000872680570004411400b85ca002a008c2cd006202c40008005002200ac5664031859a00040028011154200ae0108382802303140e5802b018d001e0e9802f0461000e1a980110006001c172800100060c34393803102461f7400883d703a2203420d8cdf0e960a6a018c2e500024bb4392872700060c34008800d27d206f40cf86eb05e60e049b7820502e64e7c0e883171a120ff4864400782b200da001c2e50022000439392ed0062001c00140398c6a00f2018c2ad07a60d0431e8162800700043928003004200e4022819f00610116198803c8063000400880030072166c0108045050a01341d0847f054e0144018824b01a2014a022c0010e4a000c01c81c10b36008431480790126012c0228297054e0134009404580024bb4393822d0b7201340bf80588073008401c402580021c92008c00117e2000418482e5033e00941e1800100ba013c1aa82ad000a00440229311024a06d4042828a80bb2f6405f404f97b2067c01282770002013c08a806b0022176402682ef02420b2c2c88595026e1efc3d092ff002d013e172819f004a0004003804e80b3426c849815f2145013e00885d9009a16ac2ca8135216e424c0b290ae809b0e2400b4025820e0f0c0008309009a0b94000831700b2001c1ae830f0abe129c00283c304ee00045ec804f0e4e4bb4012938703990166000807b02964e7c23f82a1070207841678726809b0f84171804d08160222027c2a103c20a72026c0010e4e184409e404980020054393403b86b6054a014c2e5000d008e00487268043002400080670e4d00560048001004200541a7834907c631ac000819f000a0034090804901f200a401d80fc802b005401081a1000204f41fb8009000a0b84003829f045e11ec09080430aee005c08e92ff0f6a215c02e8c6b0165005600080210192008c00a81a08047002413b806f000a00041a7819f07c6478400684ab0242012407c80fc80430d4c010806f000207b40088009067200140d0840301860c14255845b117602dc0ff824906a200340bf827b09e500861a580090042098c0c3402180020084008801d06a60c240048005010e0cd4021852502de1e9c3d4885f0f4201641ba804e8043000406a8561001100760438009000a0cd4008858305c2067c117812108f6010c00b80ad0a4a047499b40098002002406481af003a0d2c026800104e650dc9e0825d0bb6175c38f83250e2900760048001019206bc026809300ea0712004c2e500120974005c001053d0026000800b027a002444d400b8012000422a8079049a50c49a4835303fe0b940c086c30166001c3de81b50046054a004c2f900de0d4c1a8800b003a115403c943106be000400993f3000e002401081df015a0e0c5f48be70ec20d0a010c6bd08a601c40b39176803b000409e82f9000e0d4c01080672322205c9fc818f00da142c00e800880db0004285814680170be4000800a80c30484004828d0085007623e801c8087010c70b405f849a00f202ec4cd0a4a139201ad0d721b6434401a90de80b722ec05b824880b3385c6e7935b17f1015e6e68bc1251e36fa02ac7850a01014e95787f5265211ba028c1f1011a4aac38587e68077026c00183570176014c01c4017802e054a014c0c1028e03dc00e4017800a002401d801710aa0f4c0cf83da802f00ec00482ad005204942cd8017069a00c494a81c1055a0e7c1f2837125124de41e940178462003413582ad0b36011c49283d3070e060c0eb8eeb002e45da023d0a1220603a48b2403b80120ab4092803880530024156803b07a6011401482f104060824023834703b9011e118819f00760ab43168299017e0bd4160826900ed00ee156803b010a0ab41e98631042a09340cf82070726) (q (ReplayFast.packedGroup 4 0xc24001800d008a003c0048013004200cc00f80110049007e0b38017004e0014038859b21d5004e0008309018620cc15180210079003e0008045001a0c240018317005203542bb80190166004c06183d504ee4b0c41986fb07fa01f400a803f00d21b4c087801f001e1b5c02b401f8dd6073ca21401580020c2488a8015095600aa00ec0b30a4a01a43ca8f2f0176428c08e804e802700a400b8003004e004c0214019806e0912009c0030052020403087b510ae1eac08e80b30046149492a83f70dae0cfc0098335069600740b6401180720bfa006c04500020c24001803b0096004400683170052005c040802d00860224039807f071a1e8440d801900820ac4059852501be45f48b390a308f208fc8c0401190660f541f6803b04ee01f400083090256005c061806f0096003c04a86110e320044151803c80234e244068403219632f4050833d00a5003e0008089001a0f541f6830904ee01bc008803100923cbc0cb8795038e02ec017800f03fe011c03c801e801f003c02e806d206100be84b802f212a42240ff805b05d600d2025c03b00020e9402c805507aa09dc025883307da1c640e7801500d200fc9fb86d280ab000c01d80590166000418480bd002e0204016807f071a1e8440d80190082023c36b8055008501660008309017a) (ReplayFast.packedGroup 3 0x680290012001c00083090006019400b804300160084002807102ce4ba492890eb010a01dc3b0805080170004184801700ca002400180d5034202fc00c801b002202ca004c00700020c24001806f258602cc005804d0052005c1848065017e023486d90dd0a4a0242003c0010612000c00780b3001200a405f8065002e001c0d0801101860f5413b92c3009a020c00a90dd003a0242008c0010052000c02180810a4a0864011400980020c240108003001e02cc0da808b017e001c80c800900be00f431a8024801f0114000800f01aa0062007c001061201bc00180210052007c021400d8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35367 : (runProg 6 (evenMask 217) (s35367,get4 s35367 0) p35367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [12] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [12] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [12] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h52 h56 h64 h72 h76 h78 h80 h84 h103 h104 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35367 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z6681,(R u1 Z3 1)⟩,⟨(R (R u84 Z1037 84) u116 116),Z4530,(R Z7544 u104 104),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1736,(R Z5215 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2528 49),(R Z5807 u56 56),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3763,Z6865,(R u65 Z128 65)⟩,⟨Z1197,(R Z4714 u56 56),Z1197,Z1197⟩,⟨Z1945,Z5454,Z1945,Z1945⟩,⟨Z2777,Z6054,Z2777,Z2777⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4022 u72 72) u106 106),Z7041,(R Z379 u16 16)⟩,⟨Z1360,(R Z4839 u72 72),Z1360,Z1360⟩,⟨Z2215,(R Z5555 u56 56),Z2215,Z2215⟩,⟨(R u124 Z3030 124),Z6220,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4240 u56 56),Z7273,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),(R Z5102 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z5671,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,Z6474,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,(R Z6740 u104 104),(R u65 Z26 65)⟩,⟨Z1107,(R Z4563 u106 106),Z7650,Z1107⟩,⟨(R u103 Z1808 103),(R Z5251 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u52 (R u49 Z2579 49) 52),Z5862,(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R Z6909 u104 104),(R u65 Z232 65)⟩,⟨(R u84 Z1232 84),(R (R (R Z4761 u72 72) u78 78) u106 106),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z1976 u104 104),(R Z5477 u56 56),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2819 103),Z6092,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z478,(R Z4122 u78 78),Z7088,Z478⟩,⟨Z1400,(R Z4859 u72 72),Z1400,Z1400⟩,⟨Z2243,Z5586,Z2243,Z2243⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),Z6274,(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z4356 u56 56),Z7333,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5123 u56 56) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),(R Z5704 u56 56),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3397,Z6514,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R Z6771 u104 104),(R u1 Z43 1)⟩,⟨Z1140,(R Z4608 u56 56),Z7734,Z1140⟩,⟨Z1831,Z5284,Z1831,Z1831⟩,⟨(R (R u52 (R Z2651 u20 20) 52) u56 56),Z5978,(R (R u52 (R Z2651 u20 20) 52) u56 56),(R (R u52 (R Z2651 u20 20) 52) u56 56)⟩⟩,⟨⟨(R Z298 u78 78),Z3873,Z6949,(R Z298 u78 78)⟩,⟨(R u93 Z1293 93),(R Z4783 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z5505 u56 56),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R (R Z2890 u104 104) u128 128),Z6144,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z551,(R Z4152 u78 78),(R Z7180 u104 104),Z551⟩,⟨Z1440,(R (R Z4887 u72 72) u106 106),Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z5615,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3205 u128 128),Z6376,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z908,Z4426,Z7390,Z908⟩,⟨(R u29 Z1569 29),(R (R Z5144 u56 56) u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2474 80),(R Z5736 u106 106),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3463,Z6550,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,Z6841,(R u1 Z90 1)⟩,⟨Z1167,Z4676,Z7789,Z1167⟩,⟨(R (R Z1869 u104 104) u116 116),Z5431,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2754,Z6002,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z344 103),(R Z3983 u72 72),Z6982,(R u103 Z344 103)⟩,⟨Z1333,(R Z4820 u72 72),Z1333,Z1333⟩,⟨Z2156,(R Z5528 u56 56),Z2156,Z2156⟩,⟨(R Z2970 u60 60),Z6190,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4184 u78 78),Z7228,(R u12 Z579 12)⟩,⟨(R u29 Z1476 29),(R (R Z5066 u78 78) u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),(R Z5648 u56 56),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3268 64),Z6434,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u84 Z967 84),Z4491,Z7512,(R u84 Z967 84)⟩,⟨(R u80 Z1646 80),(R (R Z5172 u78 78) u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2511 113),(R Z5775 u56 56),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3527,Z6596,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3585,Z6692,(R u1 Z8 1)⟩,⟨(R (R u84 Z1041 84) u116 116),(R Z4539 u56 56),Z7550,(R (R u84 Z1041 84) u116 116)⟩,⟨(R Z1760 u106 106),Z5225,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2532 49),Z5816,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u12 Z146 12),Z3793,Z6884,(R u12 Z146 12)⟩,⟨Z1201,(R Z4719 u56 56),Z1201,Z1201⟩,⟨Z1949,(R Z5460 u56 56),Z1949,Z1949⟩,⟨Z2781,Z6061,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),(R Z4030 u72 72),Z7055,(R u65 Z434 65)⟩,⟨Z1368,(R Z4844 u72 72),Z1368,Z1368⟩,⟨Z2223,(R Z5567 u106 106),Z2223,Z2223⟩,⟨(R u124 Z3034 124),Z6240,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4251,Z7309,(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5109 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z5678,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3353,Z6481,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z6752,(R u65 Z30 65)⟩,⟨Z1116,Z4568,Z7670,Z1116⟩,⟨Z1819,Z5258,Z1819,Z1819⟩,⟨(R u49 Z2589 49),(R Z5871 u56 56),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z256,Z3845,Z6914,Z256⟩,⟨(R u84 Z1240 84),(R (R Z4766 u72 72) u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 Z2021 103),(R Z5489 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2827 103),Z6115,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4132 u78 78),Z7093,(R (R Z509 u76 76) u106 106)⟩,⟨Z1407,(R (R Z4864 u56 56) u72 72),Z1407,Z1407⟩,⟨(R u12 Z2251 12),(R Z5594 u56 56),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3105,Z6288,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4367,(R Z7345 u104 104),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),(R Z5128 u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z5712,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3433,Z6522,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,Z6808,(R u65 Z63 65)⟩,⟨Z1144,Z4618,(R Z7741 u104 104),Z1144⟩,⟨(R u52 Z1835 52),(R Z5296 u106 106),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u49 Z2682 49),Z5984,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z306,Z3877,Z6954,Z306⟩,⟨Z1309,(R Z4803 u72 72),Z1309,Z1309⟩,⟨(R Z2056 u56 56),Z5511,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u49 Z2895 49),Z6156,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4163 u78 78) u106 106),Z7202,(R Z559 u76 76)⟩,⟨(R u124 Z1446 124),(R Z4892 u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2302 45),(R Z5621 u56 56),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3209,Z6402,Z3209,Z3209⟩⟩,⟨⟨(R u84 Z923 84),Z4446,Z7492,(R u84 Z923 84)⟩,⟨(R u93 Z1583 93),(R (R Z5150 u78 78) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2492 49),Z5742,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3488,Z6557,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3729,Z6846,(R u1 Z100 1)⟩,⟨Z1173,Z4686,Z7825,Z1173⟩,⟨(R u45 Z1880 45),Z5437,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2762,Z6014,Z2762,Z2762⟩⟩,⟨⟨Z356,(R Z3992 u72 72),(R Z6993 u104 104),Z356⟩,⟨Z1347,(R Z4825 u72 72),Z1347,Z1347⟩,⟨Z2160,Z5533,Z2160,Z2160⟩,⟨(R u124 Z2985 124),Z6194,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4202,Z7235,(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1485 93),(R Z5088 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z5654,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R (R Z3286 u56 56) u60 60) 64),Z6449,(R u64 (R (R Z3286 u56 56) u60 60) 64),(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩⟩,⟨⟨Z980,Z4506,Z7518,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5177 u78 78) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z5782,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3536,(R Z6616 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,Z6714,(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),Z4548,(R Z7589 u104 104),(R u93 Z1076 93)⟩,⟨Z1765,Z5237,Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R (R Z5843 u56 56) u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3799,(R Z6893 u104 104),(R u84 Z183 84)⟩,⟨Z1215,Z4732,Z1215,Z1215⟩,⟨Z1967,(R Z5466 u106 106),Z1967,Z1967⟩,⟨Z2785,Z6068,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4035 u56 56) u72 72),Z7061,(R u65 Z447 65)⟩,⟨Z1380,(R Z4849 u72 72),Z1380,Z1380⟩,⟨Z2233,(R Z5573 u56 56),Z2233,Z2233⟩,⟨Z3043,Z6250,Z3043,Z3043⟩⟩,⟨⟨(R Z746 u16 16),Z4326,Z7313,(R Z746 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5114 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),(R Z5692 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3373,Z6493,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R Z6756 u104 104),Z35⟩,⟨Z1120,Z4582,(R Z7689 u104 104),Z1120⟩,⟨Z1823,Z5271,Z1823,Z1823⟩,⟨(R u113 Z2613 113),Z5958,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3853,Z6922,Z267⟩,⟨Z1254,(R Z4771 u72 72),Z1254,Z1254⟩,⟨(R (R u103 Z2026 103) u104 104),Z5494,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2831,Z6124,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z515 12),(R Z4139 u78 78),(R Z7137 u104 104),(R u12 Z515 12)⟩,⟨Z1411,(R Z4870 u72 72),Z1411,Z1411⟩,⟨(R u12 Z2260 12),Z5602,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6358,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4388,(R Z7354 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5133 u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5718 u106 106),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3451,Z6533,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,(R Z6821 u104 104),(R u65 Z67 65)⟩,⟨Z1148,(R (R Z4659 u56 56) u106 106),Z7749,Z1148⟩,⟨Z1840,Z5305,Z1840,Z1840⟩,⟨(R u113 Z2714 113),Z5990,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3881,Z6959,(R Z323 u39 39)⟩,⟨Z1316,(R Z4808 u72 72),Z1316,Z1316⟩,⟨(R u109 Z2121 109),(R Z5517 u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),Z6172,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4170 u78 78),Z7206,(R Z563 u76 76)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z4897 u72 72),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2307 45),(R (R Z5634 u56 56) u106 106),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3237,Z6410,Z3237,Z3237⟩⟩,⟨⟨Z934,Z4466,Z7501,Z934⟩,⟨(R u93 Z1593 93),(R Z5155 u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2500 49),(R Z5754 u106 106),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3495,(R Z6572 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3738,Z6853,(R u1 Z104 1)⟩,⟨Z1181,Z4691,Z1181,Z1181⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5442,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2769,Z6022,Z2769,Z2769⟩⟩,⟨⟨Z363,(R Z4003 u72 72),(R Z7009 u104 104),Z363⟩,⟨Z1352,(R Z4829 u72 72),Z1352,Z1352⟩,⟨Z2197,Z5540,Z2197,Z2197⟩,⟨Z3017,(R Z6202 u104 104),Z3017,Z3017⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4211,Z7245,(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1489 93),(R Z5092 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z5661,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,Z6454,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z1018 84),Z4515,Z7524,(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5183 u56 56) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R Z5796 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3545,Z6633,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z6724,(R u65 Z22 65)⟩,⟨Z1091,Z4554,Z7636,Z1091⟩,⟨(R u103 Z1796 103),Z5246,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2575,(R Z5853 u56 56),Z2575,Z2575⟩⟩,⟨⟨Z218,Z3813,Z6905,Z218⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z4756 u72 72) u78 78),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R Z1972 u104 104),Z5472,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6074,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4044 u72 72),Z7084,(R u12 Z463 12)⟩,⟨Z1384,(R Z4854 u72 72),Z1384,Z1384⟩,⟨Z2238,Z5579,Z2238,Z2238⟩,⟨(R u124 Z3082 124),Z6260,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4336,Z7321,(R u80 Z756 80)⟩,⟨(R u29 Z1509 29),(R Z5118 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),(R Z5698 u56 56),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3385,Z6500,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,Z6767,(R u1 Z39 1)⟩,⟨Z1133,Z4588,(R Z7707 u104 104),Z1133⟩,⟨Z1827,(R Z5278 u106 106),Z1827,Z1827⟩,⟨(R u113 Z2617 113),Z5966,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3857,Z6927,(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1281 93),(R (R Z4777 u72 72) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,(R Z5499 u56 56),Z2041,Z2041⟩,⟨Z2870,Z6132,Z2870,Z2870⟩⟩,⟨⟨(R u12 Z522 12),(R Z4147 u78 78),Z7175,(R u12 Z522 12)⟩,⟨(R u12 Z1416 12),(R Z4875 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u124 Z2276 124),Z5608,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3158,Z6368,Z3158,Z3158⟩⟩,⟨⟨Z883,Z4415,(R Z7370 u104 104),Z883⟩,⟨(R u29 Z1565 29),(R Z5138 u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u64 Z2441 64),Z5724,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3456,(R Z6540 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,(R Z6831 u104 104),(R u65 Z71 65)⟩,⟨Z1155,(R Z4668 u106 106),(R Z7771 u104 104),Z1155⟩,⟨Z1859,Z5425,Z1859,Z1859⟩,⟨Z2734,Z5996,Z2734,Z2734⟩⟩,⟨⟨Z340,Z3889,(R Z6974 u104 104),Z340⟩,⟨Z1327,(R Z4813 u72 72),Z1327,Z1327⟩,⟨Z2150,Z5522,Z2150,Z2150⟩,⟨Z2952,Z6184,Z2952,Z2952⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4175 u56 56) u78 78),Z7217,(R u12 Z569 12)⟩,⟨(R u29 Z1470 29),(R Z5058 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z5641,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3260 u128 128),(R Z6420 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z958 u20 20),Z4471,Z7505,(R Z958 u20 20)⟩,⟨(R u64 Z1624 64),(R Z5160 u78 78),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2507 113),Z5760,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3501,Z6582,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R Z6859 u104 104),(R u65 Z118 65)⟩,⟨Z1191,(R Z4695 u56 56),Z1191,Z1191⟩,⟨Z1936,Z5449,Z1936,Z1936⟩,⟨Z2773,Z6035,Z2773,Z2773⟩⟩,⟨⟨Z372,(R Z4010 u72 72),(R Z7014 u104 104),Z372⟩,⟨Z1356,(R (R Z4834 u56 56) u72 72),Z1356,Z1356⟩,⟨Z2211,(R Z5547 u56 56),Z2211,Z2211⟩,⟨(R Z3023 u60 60),Z6208,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4231,Z7255,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),(R Z5097 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z5666,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3327,(R Z6462 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u84 Z1026 84),Z4520,(R Z7539 u104 104),(R u84 Z1026 84)⟩,⟨Z1723,(R (R Z5189 u56 56) u78 78),Z1723,Z1723⟩,⟨(R u52 (R u49 Z2524 49) 52),(R Z5801 u106 106),(R u52 (R u49 Z2524 49) 52),(R u52 (R u49 Z2524 49) 52)⟩,⟨Z3564,Z6648,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z6682,(R u1 Z4 1)⟩,⟨(R (R u84 Z1038 84) u116 116),Z4531,Z7547,(R (R u84 Z1038 84) u116 116)⟩,⟨Z1737,Z5216,Z1737,Z1737⟩,⟨(R u49 Z2529 49),Z5809,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3764,Z6866,(R u65 Z129 65)⟩,⟨Z1198,(R Z4715 u56 56),Z1198,Z1198⟩,⟨Z1946,Z5455,Z1946,Z1946⟩,⟨Z2778,Z6056,Z2778,Z2778⟩⟩,⟨⟨Z406,(R (R Z4023 u72 72) u106 106),(R Z7045 u104 104),Z406⟩,⟨Z1362,(R Z4840 u72 72),Z1362,Z1362⟩,⟨Z2217,Z5557,Z2217,Z2217⟩,⟨(R u124 Z3031 124),Z6224,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4246,Z7285,(R Z692 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5103 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),(R Z5673 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3341,Z6476,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z6748,(R u65 Z27 65)⟩,⟨Z1108,(R Z4564 u106 106),(R Z7652 u104 104),Z1108⟩,⟨(R u103 Z1810 103),(R Z5254 u56 56),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2586 49),(R Z5864 u56 56),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z244,Z3825,Z6910,Z244⟩,⟨(R u84 Z1234 84),(R (R Z4762 u72 72) u78 78),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2015 103),Z5479,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2821 103),Z6108,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4123 u78 78),Z7090,(R (R Z506 u76 76) u78 78)⟩,⟨Z1402,(R (R Z4861 u72 72) u106 106),Z1402,Z1402⟩,⟨Z2244,Z5587,Z2244,Z2244⟩,⟨(R (R u124 Z3101 124) u128 128),Z6276,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4362,Z7336,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1530 93),(R Z5125 u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z5708,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3399,Z6516,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,Z6772,(R u1 Z44 1)⟩,⟨Z1141,Z4614,Z7736,Z1141⟩,⟨(R u52 Z1832 52),(R Z5292 u106 106),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R u52 (R Z2652 u20 20) 52) u60 60),Z5980,(R (R u52 (R Z2652 u20 20) 52) u60 60),(R (R u52 (R Z2652 u20 20) 52) u60 60)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3874,Z6950,(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1299 93),(R Z4800 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5508,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R (R (R Z2891 u104 104) u116 116) u128 128),Z6150,(R (R (R Z2891 u104 104) u116 116) u128 128),(R (R (R Z2891 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z555,(R Z4155 u78 78),Z7181,Z555⟩,⟨(R u84 Z1441 84),(R (R Z4888 u72 72) u106 106),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2299 45),Z5616,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3206 u128 128),Z6382,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u84 Z920 84),Z4430,Z7489,(R u84 Z920 84)⟩,⟨(R u93 Z1580 93),(R Z5146 u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5737 u106 106),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3464,Z6552,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z6843,(R u1 Z91 1)⟩,⟨Z1169,(R Z4678 u56 56),(R Z7798 u104 104),Z1169⟩,⟨(R (R Z1870 u104 104) u116 116),Z5433,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2755 u56 56),Z6004,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u103 Z346 103),(R Z3984 u72 72),(R Z6984 u104 104),(R u103 Z346 103)⟩,⟨Z1336,(R Z4821 u72 72),Z1336,Z1336⟩,⟨Z2157,Z5530,Z2157,Z2157⟩,⟨(R u124 Z2973 124),Z6191,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4186 u78 78),Z7229,(R u12 Z580 12)⟩,⟨(R u29 Z1477 29),(R Z5067 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R Z5649 u56 56),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3274 64),Z6436,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4498 u56 56),Z7513,(R u84 Z969 84)⟩,⟨(R u80 Z1649 80),(R (R Z5173 u78 78) u106 106),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2512 113),Z5777,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,(R Z6610 u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,Z6696,(R u1 Z11 1)⟩,⟨Z1042,(R Z4540 u56 56),Z7559,Z1042⟩,⟨Z1761,(R Z5228 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2553 113),(R (R Z5839 u56 56) u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3794,Z6887,(R u12 Z159 12)⟩,⟨Z1203,(R Z4720 u56 56),Z1203,Z1203⟩,⟨Z1950,Z5462,Z1950,Z1950⟩,⟨Z2782,Z6062,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z440 65),(R Z4031 u72 72),Z7057,(R u65 Z440 65)⟩,⟨Z1369,(R (R Z4845 u56 56) u72 72),Z1369,Z1369⟩,⟨Z2224,(R (R Z5568 u56 56) u106 106),Z2224,Z2224⟩,⟨(R u124 Z3035 124),Z6244,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z696,Z4252,Z7310,Z696⟩,⟨(R u29 Z1502 29),(R Z5110 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),Z5679,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3357,Z6482,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z6753,(R u65 Z31 65)⟩,⟨Z1117,(R Z4574 u56 56),Z7671,Z1117⟩,⟨Z1820,(R Z5261 u106 106),Z1820,Z1820⟩,⟨(R u49 Z2590 49),Z5902,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z261,Z3847,Z6915,Z261⟩,⟨Z1242,(R (R Z4767 u72 72) u78 78),Z1242,Z1242⟩,⟨(R u103 Z2022 103),(R (R Z5490 u56 56) u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2828,Z6118,Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4135 u78 78),(R Z7110 u104 104),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1408,(R Z4866 u72 72),Z1408,Z1408⟩,⟨Z2253,Z5598,Z2253,Z2253⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6350,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4368,Z7346,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R Z1552 u78 78),(R Z5129 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5713 u56 56),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3434,Z6524,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3679,Z6809,(R u65 Z64 65)⟩,⟨Z1145,Z4619,(R Z7743 u104 104),Z1145⟩,⟨Z1836,(R Z5297 u106 106),Z1836,Z1836⟩,⟨Z2705,Z5986,Z2705,Z2705⟩⟩,⟨⟨Z308,Z3878,Z6955,Z308⟩,⟨Z1310,(R Z4804 u72 72),Z1310,Z1310⟩,⟨Z2083,Z5512,Z2083,Z2083⟩,⟨(R u113 Z2921 113),Z6160,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4164 u78 78) u106 106),Z7203,(R Z560 u76 76)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z4893 u72 72),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2303 45),Z5623,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3211,Z6404,Z3211,Z3211⟩⟩,⟨⟨(R u84 Z924 84),(R Z4454 u56 56),(R Z7493 u104 104),(R u84 Z924 84)⟩,⟨(R u93 Z1590 93),(R Z5151 u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),(R Z5743 u56 56),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3489,Z6560,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R Z6848 u104 104),(R u1 Z101 1)⟩,⟨Z1174,Z4687,Z7844,Z1174⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5438,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2763,Z6016,Z2763,Z2763⟩⟩,⟨⟨Z357,(R Z3998 u72 72),Z6994,Z357⟩,⟨Z1348,(R Z4826 u72 72),Z1348,Z1348⟩,⟨Z2161,(R Z5535 u106 106),Z2161,Z2161⟩,⟨(R u124 Z2987 124),Z6196,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4203,Z7238,(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1486 93),(R Z5089 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R Z5656 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),Z6450,(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩,⟨⟨Z988,Z4510,Z7520,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5179 u56 56) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R Z5784 u56 56),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3538,(R Z6620 u104 104),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,Z6715,(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),Z4550,(R Z7597 u104 104),(R u93 Z1077 93)⟩,⟨(R Z1786 u39 39),Z5241,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),(R Z5845 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3800,Z6901,(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z4751 u72 72) u78 78),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1968,Z5467,Z1968,Z1968⟩,⟨Z2786,(R Z6070 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4036 u56 56) u72 72),Z7066,(R u65 Z452 65)⟩,⟨Z1381,(R Z4850 u72 72),Z1381,Z1381⟩,⟨Z2235,Z5575,Z2235,Z2235⟩,⟨Z3044,Z6252,Z3044,Z3044⟩⟩,⟨⟨(R Z747 u16 16),Z4327,Z7316,(R Z747 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5115 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z5694 u56 56),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3375,Z6494,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,Z6757,(R u1 Z36 1)⟩,⟨Z1121,Z4583,Z7690,Z1121⟩,⟨(R u52 Z1824 52),(R Z5273 u56 56),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u113 Z2614 113),Z5960,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z269,Z3854,Z6923,Z269⟩,⟨(R u29 Z1255 29),(R Z4772 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5495 u56 56),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2832 103),Z6128,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4142 u78 78),(R Z7145 u104 104),(R u12 Z518 12)⟩,⟨Z1412,(R Z4871 u72 72),Z1412,Z1412⟩,⟨(R Z2263 u60 60),(R Z5604 u56 56),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6360,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4399,Z7358,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),(R (R Z5134 u56 56) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5719,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3452,Z6534,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,Z6822,(R u65 Z68 65)⟩,⟨Z1149,(R (R Z4660 u56 56) u106 106),Z7750,Z1149⟩,⟨Z1846,(R Z5308 u56 56),Z1846,Z1846⟩,⟨(R u113 Z2719 113),Z5992,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3882,Z6960,(R Z324 u39 39)⟩,⟨Z1321,(R (R Z4809 u56 56) u72 72),Z1321,Z1321⟩,⟨(R u109 Z2128 109),Z5519,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z6178,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z564,(R Z4171 u78 78),(R Z7207 u104 104),Z564⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z4899 u56 56) u72 72),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2308 45),(R Z5636 u106 106),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3255,Z6412,Z3255,Z3255⟩⟩,⟨⟨Z936,Z4467,Z7502,Z936⟩,⟨(R u93 Z1594 93),(R Z5156 u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2502 49),Z5755,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3496,Z6573,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,Z6854,(R u65 Z115 65)⟩,⟨Z1184,Z4692,Z1184,Z1184⟩,⟨Z1924,Z5444,Z1924,Z1924⟩,⟨Z2770,Z6024,Z2770,Z2770⟩⟩,⟨⟨Z365,(R Z4006 u72 72),(R Z7011 u104 104),Z365⟩,⟨Z1353,(R (R Z4831 u72 72) u106 106),Z1353,Z1353⟩,⟨Z2198,Z5541,Z2198,Z2198⟩,⟨Z3018,(R Z6204 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z618,Z4215,Z7248,Z618⟩,⟨(R u93 Z1490 93),(R Z5093 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z5662,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,Z6456,Z3320,Z3320⟩⟩,⟨⟨(R u84 Z1020 84),Z4516,(R Z7531 u104 104),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5185 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R Z5797 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3546,Z6634,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,Z6731,(R u65 Z23 65)⟩,⟨Z1095,Z4555,Z7643,Z1095⟩,⟨(R u103 Z1797 103),Z5247,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u52 (R u49 Z2576 49) 52),Z5855,(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩⟩,⟨⟨(R u65 Z221 65),Z3816,Z6906,(R u65 Z221 65)⟩,⟨(R u84 Z1228 84),(R (R Z4757 u72 72) u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1973 u104 104),(R Z5474 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2815,Z6082,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z471 12),(R Z4046 u72 72),Z7085,(R u12 Z471 12)⟩,⟨Z1385,(R (R Z4855 u56 56) u72 72),Z1385,Z1385⟩,⟨Z2239,Z5580,Z2239,Z2239⟩,⟨(R u124 Z3088 124),(R Z6262 u104 104),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4342 u106 106),Z7322,(R u80 Z757 80)⟩,⟨(R u29 Z1510 29),(R (R Z5120 u78 78) u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),Z5700,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3393,(R Z6504 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,Z6768,(R u1 Z40 1)⟩,⟨Z1134,(R Z4594 u106 106),Z7715,Z1134⟩,⟨(R u52 Z1828 52),Z5279,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2626 u116 116),Z5968,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3861,Z6946,(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1286 93),(R Z4778 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2043,Z5501,Z2043,Z2043⟩,⟨(R (R (R Z2887 u104 104) u116 116) u128 128),Z6136,(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R (R Z2887 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z524,(R Z4148 u78 78),Z7176,Z524⟩,⟨(R u12 Z1419 12),(R (R Z4883 u72 72) u106 106),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u124 Z2285 124),(R Z5610 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u64 Z3169 64),(R Z6370 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z904 u20 20),Z4418,(R Z7372 u104 104),(R Z904 u20 20)⟩,⟨(R u29 Z1566 29),(R Z5139 u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u64 Z2452 64),(R Z5732 u106 106),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3458,Z6541,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z87,Z3713,Z6832,Z87⟩,⟨Z1158,(R Z4670 u106 106),(R Z7773 u104 104),Z1158⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5427 u56 56),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2742,(R Z5998 u104 104),Z2742,Z2742⟩⟩,⟨⟨(R u103 Z341 103),Z3890,Z6975,(R u103 Z341 103)⟩,⟨Z1328,(R Z4814 u72 72),Z1328,Z1328⟩,⟨Z2151,(R Z5525 u106 106),Z2151,Z2151⟩,⟨Z2956,Z6186,Z2956,Z2956⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4176 u56 56) u78 78),Z7220,(R u12 Z573 12)⟩,⟨(R u29 Z1472 29),(R Z5061 u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),Z5642,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3261 u128 128),Z6424,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z959 u20 20),Z4479,Z7508,(R Z959 u20 20)⟩,⟨(R Z1627 u16 16),(R (R Z5161 u56 56) u78 78),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2508 113),(R (R Z5770 u56 56) u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3503,Z6584,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R Z6860 u104 104),(R u65 Z125 65)⟩,⟨Z1193,(R Z4696 u56 56),Z1193,Z1193⟩,⟨Z1937,(R Z5450 u56 56),Z1937,Z1937⟩,⟨Z2774,Z6038,Z2774,Z2774⟩⟩,⟨⟨(R Z374 u16 16),(R Z4012 u72 72),Z7017,(R Z374 u16 16)⟩,⟨Z1357,(R Z4836 u72 72),Z1357,Z1357⟩,⟨Z2212,Z5549,Z2212,Z2212⟩,⟨(R u124 Z3026 124),Z6214,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4234,(R Z7257 u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z5098 u56 56) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z5667,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,(R Z6464 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4525 u106 106),(R Z7541 u104 104),(R u84 Z1027 84)⟩,⟨Z1724,(R Z5192 u78 78),Z1724,Z1724⟩,⟨(R u52 (R u49 Z2525 49) 52),(R Z5803 u56 56),(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩,⟨Z3566,Z6674,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z6683,(R u1 Z5 1)⟩,⟨(R (R u84 Z1039 84) u116 116),Z4534,Z7548,(R (R u84 Z1039 84) u116 116)⟩,⟨Z1750,(R Z5218 u56 56),Z1750,Z1750⟩,⟨(R u49 Z2530 49),(R Z5812 u56 56),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3767,Z6867,(R u65 Z130 65)⟩,⟨Z1199,(R Z4716 u56 56),Z1199,Z1199⟩,⟨Z1947,(R Z5457 u106 106),Z1947,Z1947⟩,⟨Z2779,Z6058,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z408 1),(R Z4027 u72 72),Z7046,(R u1 Z408 1)⟩,⟨Z1363,(R (R Z4842 u72 72) u106 106),Z1363,Z1363⟩,⟨Z2219,Z5558,Z2219,Z2219⟩,⟨(R u124 Z3032 124),Z6228,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4247,Z7307,(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),(R Z5104 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),Z5674,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3351,Z6478,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z6750,(R u65 Z28 65)⟩,⟨Z1111,Z4566,(R Z7660 u104 104),Z1111⟩,⟨Z1815,Z5256,Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R Z5865 u56 56),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z3830,Z6912,Z247⟩,⟨Z1236,(R (R Z4763 u72 72) u78 78),Z1236,Z1236⟩,⟨(R u103 Z2016 103),Z5480,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2822,Z6113,Z2822,Z2822⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4130 u78 78),Z7091,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1405,(R Z4862 u72 72),Z1405,Z1405⟩,⟨(R u12 Z2246 12),Z5588,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),Z6280,(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4364,Z7343,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1531 93),(R Z5126 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5710 u106 106),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3403,Z6518,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,Z6797,(R u1 Z45 1)⟩,⟨Z1142,Z4615,Z7738,Z1142⟩,⟨Z1833,(R Z5293 u106 106),Z1833,Z1833⟩,⟨(R (R (R u52 (R Z2653 u20 20) 52) u56 56) u60 60),Z5981,(R (R (R u52 (R Z2653 u20 20) 52) u56 56) u60 60),(R (R (R u52 (R Z2653 u20 20) 52) u56 56) u60 60)⟩⟩,⟨⟨Z300,Z3875,(R Z6951 u104 104),Z300⟩,⟨Z1304,(R Z4801 u72 72),Z1304,Z1304⟩,⟨(R (R Z2054 u39 39) u56 56),Z5509,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R (R (R Z2892 u104 104) u116 116) u128 128),Z6152,(R (R (R Z2892 u104 104) u116 116) u128 128),(R (R (R Z2892 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z556,(R Z4156 u78 78),Z7185,Z556⟩,⟨(R u124 Z1443 124),(R Z4889 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2300 45),(R Z5618 u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3207 u128 128),Z6386,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4442 u106 106),Z7490,(R u84 Z921 84)⟩,⟨(R u93 Z1581 93),(R Z5147 u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),(R Z5739 u56 56),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3465,Z6554,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,Z6844,(R u1 Z92 1)⟩,⟨Z1170,(R Z4679 u56 56),(R Z7801 u104 104),Z1170⟩,⟨Z1871,Z5434,Z1871,Z1871⟩,⟨(R Z2756 u56 56),Z6010,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z347 u72 72),(R Z3990 u72 72),Z6987,(R Z347 u72 72)⟩,⟨Z1341,(R (R Z4822 u56 56) u72 72),Z1341,Z1341⟩,⟨Z2158,Z5531,Z2158,Z2158⟩,⟨(R u124 Z2976 124),Z6192,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4187 u78 78),(R Z7230 u104 104),(R u12 Z581 12)⟩,⟨(R u29 Z1483 29),(R (R Z5069 u56 56) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z5652,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3280 64),Z6440,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u84 Z970 84),(R Z4499 u56 56),(R Z7514 u104 104),(R u84 Z970 84)⟩,⟨(R Z1654 u128 128),(R (R (R Z5174 u56 56) u78 78) u106 106),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2513 113),Z5778,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,(R Z6612 u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z6704,(R u1 Z12 1)⟩,⟨(R u29 Z1044 29),Z4546,Z7571,(R u29 Z1044 29)⟩,⟨(R Z1762 u106 106),Z5229,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2554 113),(R Z5841 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3795,Z6889,(R Z164 u20 20)⟩,⟨Z1204,Z4730,Z1204,Z1204⟩,⟨Z1956,Z5463,Z1956,Z1956⟩,⟨Z2783,Z6065,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z441 65),(R Z4032 u72 72),Z7058,(R u65 Z441 65)⟩,⟨Z1370,(R Z4847 u72 72),Z1370,Z1370⟩,⟨Z2225,(R Z5570 u106 106),Z2225,Z2225⟩,⟨Z3037,Z6246,Z3037,Z3037⟩⟩,⟨⟨Z724,Z4314,Z7311,Z724⟩,⟨(R u29 Z1503 29),(R (R Z5111 u56 56) u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),(R (R Z5689 u56 56) u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3359,Z6484,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,Z6754,(R u65 Z32 65)⟩,⟨Z1118,(R Z4575 u56 56),Z7680,Z1118⟩,⟨(R u52 Z1821 52),Z5268,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u49 Z2591 49),Z5935,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z262,Z3848,Z6918,Z262⟩,⟨(R u84 Z1245 84),(R Z4769 u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5492 u106 106),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2829 103),Z6120,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z512,(R Z4136 u78 78),Z7128,Z512⟩,⟨Z1409,(R Z4867 u72 72),Z1409,Z1409⟩,⟨(R u12 Z2255 12),Z5599,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6353,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4370,Z7351,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R (R Z5131 u78 78) u106 106),Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z5715,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3437,Z6526,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R Z6810 u104 104),(R u65 Z65 65)⟩,⟨Z1146,Z4620,(R Z7745 u104 104),Z1146⟩,⟨(R u52 Z1837 52),(R Z5299 u56 56),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u113 Z2708 113),Z5988,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z321,Z3879,Z6956,Z321⟩,⟨Z1311,(R (R Z4806 u72 72) u106 106),Z1311,Z1311⟩,⟨(R u45 Z2084 45),(R Z5514 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),Z6164,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4166 u78 78),Z7204,(R Z561 u76 76)⟩,⟨(R u84 Z1450 84),(R (R Z4894 u56 56) u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2304 45),Z5624,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3216 64),Z6406,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u84 Z925 84),Z4462,Z7494,(R u84 Z925 84)⟩,⟨(R u93 Z1591 93),(R Z5152 u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),(R Z5748 u56 56),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3491,Z6564,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,Z6849,(R u1 Z102 1)⟩,⟨Z1177,Z4688,Z7846,Z1177⟩,⟨(R u109 Z1905 109),(R Z5439 u56 56),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,Z6018,Z2764,Z2764⟩⟩,⟨⟨Z359,(R Z3999 u72 72),(R Z7001 u104 104),Z359⟩,⟨Z1349,(R Z4827 u72 72),Z1349,Z1349⟩,⟨Z2162,Z5536,Z2162,Z2162⟩,⟨(R Z2997 u106 106),Z6198,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4206,(R Z7240 u104 104),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1487 93),(R Z5090 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z5657,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R (R Z3290 u56 56) u60 60) 64),Z6452,(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u84 Z1016 84),Z4511,Z7522,(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5181 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R Z5785 u56 56),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3540,(R Z6622 u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,Z6719,(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),Z4551,Z7625,(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),(R Z5243 u56 56),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2558 113),(R (R Z5848 u56 56) u106 106),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z3808,Z6903,Z194⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z4753 u72 72) u78 78),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1969,(R Z5469 u56 56),Z1969,Z1969⟩,⟨Z2787,(R Z6072 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z459,(R Z4042 u72 72),Z7082,Z459⟩,⟨Z1382,(R (R Z4852 u72 72) u106 106),Z1382,Z1382⟩,⟨Z2236,Z5576,Z2236,Z2236⟩,⟨Z3051,Z6254,Z3051,Z3051⟩⟩,⟨⟨(R Z748 u16 16),Z4330,Z7317,(R Z748 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5116 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,Z5696,Z2382,Z2382⟩,⟨Z3382,Z6496,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,Z6762,(R u1 Z37 1)⟩,⟨Z1124,Z4584,Z7692,Z1124⟩,⟨Z1825,Z5275,Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z5962,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z270,Z3855,(R Z6924 u104 104),Z270⟩,⟨(R u29 Z1266 29),(R Z4774 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5497,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2833 103),Z6129,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4143 u78 78),Z7165,(R u12 Z519 12)⟩,⟨Z1413,(R (R Z4872 u56 56) u72 72),Z1413,Z1413⟩,⟨Z2273,Z5606,Z2273,Z2273⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6362,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4406 u56 56),Z7360,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),(R Z5136 u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2424 109),(R Z5721 u56 56),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3454,Z6536,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,Z6829,(R u65 Z69 65)⟩,⟨Z1151,(R Z4666 u106 106),Z7761,Z1151⟩,⟨Z1848,(R Z5309 u56 56),Z1848,Z1848⟩,⟨(R u113 Z2720 113),Z5993,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3883,Z6971,(R Z325 u39 39)⟩,⟨Z1322,(R Z4811 u72 72),Z1322,Z1322⟩,⟨(R Z2133 u106 106),Z5520,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2942,Z6180,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z567 12),(R Z4172 u78 78),Z7208,(R u12 Z567 12)⟩,⟨(R u29 Z1468 29),(R (R Z4900 u56 56) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2310 45),(R Z5637 u106 106),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3258 u128 128),Z6416,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z953,Z4468,Z7503,Z953⟩,⟨(R u93 Z1595 93),(R (R Z5158 u78 78) u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),(R Z5757 u56 56),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,Z6576,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R Z6856 u104 104),(R u65 Z116 65)⟩,⟨Z1186,(R Z4693 u56 56),Z1186,Z1186⟩,⟨Z1925,Z5445,Z1925,Z1925⟩,⟨Z2771,Z6030,Z2771,Z2771⟩⟩,⟨⟨Z366,(R Z4007 u72 72),(R Z7012 u104 104),Z366⟩,⟨Z1354,(R Z4832 u72 72),Z1354,Z1354⟩,⟨Z2209,(R Z5544 u106 106),Z2209,Z2209⟩,⟨(R Z3020 u60 60),Z6205,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4219,(R Z7249 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R (R Z5095 u78 78) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z5663,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3325,Z6458,Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1021 84),Z4518,Z7532,(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5186 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,(R (R Z5798 u56 56) u106 106),Z2522,Z2522⟩,⟨Z3547,Z6636,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,Z6732,(R u65 Z24 65)⟩,⟨Z1096,Z4556,(R Z7644 u104 104),Z1096⟩,⟨(R u103 Z1798 103),Z5248,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u52 (R u49 Z2577 49) 52),(R Z5858 u56 56),(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩⟩,⟨⟨(R u65 Z226 65),Z3818,Z6907,(R u65 Z226 65)⟩,⟨Z1229,(R (R Z4758 u72 72) u78 78),Z1229,Z1229⟩,⟨(R Z1974 u104 104),Z5475,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2816 103),Z6086,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4047 u72 72),Z7086,(R u12 Z472 12)⟩,⟨Z1394,(R Z4857 u72 72),Z1394,Z1394⟩,⟨Z2240,(R Z5582 u56 56),Z2240,Z2240⟩,⟨(R u124 Z3094 124),(R Z6264 u104 104),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z776,(R Z4343 u106 106),Z7323,Z776⟩,⟨Z1526,(R Z5121 u78 78),Z1526,Z1526⟩,⟨(R u45 Z2394 45),Z5701,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3394,Z6506,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,Z6769,(R u1 Z41 1)⟩,⟨Z1135,(R Z4595 u106 106),Z7725,Z1135⟩,⟨Z1829,(R Z5281 u56 56),Z1829,Z1829⟩,⟨(R (R (R u52 Z2649 52) u56 56) u60 60),Z5974,(R (R (R u52 Z2649 52) u56 56) u60 60),(R (R (R u52 Z2649 52) u56 56) u60 60)⟩⟩,⟨⟨(R Z296 u72 72),Z3866,Z6947,(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z4780 u56 56) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,Z5502,Z2045,Z2045⟩,⟨(R (R Z2888 u116 116) u128 128),(R Z6138 u104 104),(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨Z531,(R Z4150 u78 78),Z7177,Z531⟩,⟨(R u12 Z1425 12),(R (R Z4884 u72 72) u106 106),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5611,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3183,(R Z6372 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R Z906 u20 20),Z4420,(R Z7373 u104 104),(R Z906 u20 20)⟩,⟨(R u29 Z1567 29),(R (R Z5141 u78 78) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2457 u16 16),(R Z5733 u106 106),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3460,Z6544,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3715,Z6839,Z88⟩,⟨Z1160,(R Z4671 u106 106),(R Z7774 u104 104),Z1160⟩,⟨(R (R Z1867 u104 104) u116 116),Z5429,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2743,(R Z6000 u104 104),Z2743,Z2743⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z3979 u72 72) u78 78),Z6977,(R u103 Z342 103)⟩,⟨Z1330,(R Z4816 u72 72),Z1330,Z1330⟩,⟨Z2152,Z5526,Z2152,Z2152⟩,⟨Z2965,Z6188,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z574 12),(R Z4182 u78 78),Z7224,(R u12 Z574 12)⟩,⟨(R u29 Z1473 29),(R Z5063 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R Z5643 u56 56),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3263,Z6430,Z3263,Z3263⟩⟩,⟨⟨(R Z960 u20 20),(R Z4487 u106 106),Z7509,(R Z960 u20 20)⟩,⟨(R u80 Z1640 80),(R Z5163 u78 78),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2509 113),(R Z5772 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,Z6588,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R Z6861 u104 104),(R u65 Z126 65)⟩,⟨Z1195,Z4702,Z1195,Z1195⟩,⟨Z1940,Z5452,Z1940,Z1940⟩,⟨Z2775,Z6046,Z2775,Z2775⟩⟩,⟨⟨(R Z375 u16 16),(R Z4013 u72 72),Z7029,(R Z375 u16 16)⟩,⟨Z1358,(R Z4837 u72 72),Z1358,Z1358⟩,⟨Z2213,Z5550,Z2213,Z2213⟩,⟨(R u124 Z3028 124),Z6216,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4238 u56 56),(R Z7265 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5100 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),(R Z5668 u56 56),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3333,Z6466,Z3333,Z3333⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4526 u106 106),(R Z7542 u104 104),(R u84 Z1029 84)⟩,⟨Z1733,Z5212,Z1733,Z1733⟩,⟨(R u52 (R u49 Z2526 49) 52),Z5805,(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩,⟨Z3569,Z6676,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3578,Z6684,(R u1 Z7 1)⟩,⟨(R (R u84 Z1040 84) u116 116),(R Z4538 u56 56),Z7549,(R (R u84 Z1040 84) u116 116)⟩,⟨(R Z1759 u106 106),Z5221,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2531 49),(R Z5813 u56 56),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z141,Z3771,Z6876,Z141⟩,⟨Z1200,(R Z4718 u56 56),Z1200,Z1200⟩,⟨Z1948,Z5458,Z1948,Z1948⟩,⟨Z2780,Z6059,Z2780,Z2780⟩⟩,⟨⟨Z429,(R Z4028 u72 72),Z7054,Z429⟩,⟨Z1364,(R Z4843 u72 72),Z1364,Z1364⟩,⟨Z2220,(R Z5566 u106 106),Z2220,Z2220⟩,⟨(R u124 Z3033 124),Z6238,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4248,Z7308,(R Z694 u16 16)⟩,⟨Z1500,(R Z5105 u78 78),Z1500,Z1500⟩,⟨(R u45 Z2337 45),(R Z5676 u56 56),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3352,Z6480,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z6751,(R u65 Z29 65)⟩,⟨Z1114,Z4567,(R Z7662 u104 104),Z1114⟩,⟨Z1818,Z5257,Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z5868,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z251,Z3843,Z6913,Z251⟩,⟨(R u84 Z1238 84),(R (R (R Z4764 u56 56) u72 72) u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2020 103),(R Z5488 u106 106),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2823 103),Z6114,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4131 u78 78),Z7092,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1406,(R Z4863 u72 72),Z1406,Z1406⟩,⟨(R u12 Z2249 12),Z5589,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),Z6284,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4366,Z7344,(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1533 93),(R Z5127 u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2411 109),Z5711,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3432,Z6520,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R Z6798 u104 104),(R u65 Z62 65)⟩,⟨Z1143,Z4616,Z7739,Z1143⟩,⟨(R u52 Z1834 52),(R (R Z5294 u56 56) u106 106),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R (R u52 (R Z2654 u20 20) 52) u56 56) u60 60),Z5982,(R (R (R u52 (R Z2654 u20 20) 52) u56 56) u60 60),(R (R (R u52 (R Z2654 u20 20) 52) u56 56) u60 60)⟩⟩,⟨⟨Z303,Z3876,Z6952,Z303⟩,⟨Z1307,(R Z4802 u72 72),Z1307,Z1307⟩,⟨(R (R Z2055 u39 39) u56 56),Z5510,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2893,Z6154,Z2893,Z2893⟩⟩,⟨⟨Z557,(R (R Z4162 u78 78) u106 106),Z7186,Z557⟩,⟨(R u84 Z1444 84),(R (R Z4890 u56 56) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2301 45),Z5619,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3208 u128 128),Z6392,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4443 u106 106),Z7491,(R u84 Z922 84)⟩,⟨(R u93 Z1582 93),(R Z5148 u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2491 49),Z5741,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3467,Z6556,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3724,Z6845,(R u1 Z99 1)⟩,⟨Z1172,(R Z4680 u56 56),(R Z7810 u104 104),Z1172⟩,⟨(R u45 Z1879 45),(R Z5436 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2757 u56 56),Z6012,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z354,(R Z3991 u72 72),Z6992,Z354⟩,⟨Z1345,(R Z4824 u72 72),Z1345,Z1345⟩,⟨Z2159,Z5532,Z2159,Z2159⟩,⟨(R u124 Z2983 124),Z6193,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4188 u78 78),Z7231,(R u12 Z585 12)⟩,⟨(R u93 Z1484 93),(R Z5072 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z5653,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z6444,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u84 Z971 84),(R Z4500 u56 56),Z7515,(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5176 u78 78) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R Z5779 u56 56),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3533,(R Z6614 u104 104),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,Z6713,(R u1 Z14 1)⟩,⟨(R u93 Z1070 93),Z4547,Z7588,(R u93 Z1070 93)⟩,⟨(R Z1763 u106 106),(R Z5231 u56 56),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2555 113),(R Z5842 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3797,Z6890,(R u84 Z177 84)⟩,⟨Z1209,Z4731,Z1209,Z1209⟩,⟨Z1957,Z5464,Z1957,Z1957⟩,⟨Z2784,Z6066,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4034 u56 56) u72 72),(R Z7060 u104 104),(R u65 Z446 65)⟩,⟨Z1375,(R Z4848 u72 72),Z1375,Z1375⟩,⟨Z2230,(R Z5571 u106 106),Z2230,Z2230⟩,⟨Z3038,Z6248,Z3038,Z3038⟩⟩,⟨⟨(R Z745 u16 16),Z4316,(R Z7312 u104 104),(R Z745 u16 16)⟩,⟨(R u29 Z1504 29),(R Z5113 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),(R Z5691 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3368,Z6488,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,Z6755,(R u65 Z34 65)⟩,⟨Z1119,(R Z4576 u56 56),Z7688,Z1119⟩,⟨Z1822,(R Z5270 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z5954,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z263,Z3850,Z6921,Z263⟩,⟨(R Z1251 u72 72),(R Z4770 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5493 u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2830 103),Z6122,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4138 u78 78),(R Z7129 u104 104),(R u12 Z513 12)⟩,⟨Z1410,(R (R Z4869 u72 72) u106 106),Z1410,Z1410⟩,⟨(R u12 Z2257 12),(R Z5601 u106 106),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6354,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4378,Z7353,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5132 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z5716,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3439,Z6528,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,Z6818,(R u65 Z66 65)⟩,⟨Z1147,(R Z4651 u106 106),(R Z7746 u104 104),Z1147⟩,⟨(R u52 Z1838 52),Z5301,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u113 Z2713 113),Z5989,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3880,Z6957,(R Z322 u39 39)⟩,⟨Z1315,(R Z4807 u72 72),Z1315,Z1315⟩,⟨(R u45 Z2095 45),Z5516,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2928 113),Z6170,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4167 u78 78),Z7205,(R Z562 u76 76)⟩,⟨(R u124 Z1452 124),(R Z4896 u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2306 45),(R Z5632 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3218 64),Z6408,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z927,Z4464,Z7496,Z927⟩,⟨(R u93 Z1592 93),(R (R Z5153 u56 56) u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2499 49),(R Z5749 u56 56),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3493,(R Z6570 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,Z6851,(R u1 Z103 1)⟩,⟨Z1180,Z4690,Z1180,Z1180⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5441,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2768,Z6020,Z2768,Z2768⟩⟩,⟨⟨Z360,(R Z4000 u72 72),Z7002,Z360⟩,⟨Z1350,(R Z4828 u72 72),Z1350,Z1350⟩,⟨Z2189,(R Z5538 u56 56),Z2189,Z2189⟩,⟨Z2999,Z6200,Z2999,Z2999⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4210,Z7241,(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1488 93),(R Z5091 u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R Z5659 u56 56),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,Z6453,Z3317,Z3317⟩⟩,⟨⟨(R u84 Z1017 84),Z4512,(R Z7523 u104 104),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5182 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z5788,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3542,(R Z6624 u104 104),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R Z6723 u104 104),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),Z4552,(R Z7635 u104 104),(R u93 Z1083 93)⟩,⟨Z1789,Z5245,Z1789,Z1789⟩,⟨(R Z2574 u116 116),(R (R Z5849 u56 56) u106 106),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u1 Z195 1),Z3811,Z6904,(R u1 Z195 1)⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z4755 u72 72) u78 78),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R Z1971 u104 104),Z5471,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2808 u39 39) u56 56),Z6073,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4043 u72 72),Z7083,(R u12 Z460 12)⟩,⟨Z1383,(R Z4853 u72 72),Z1383,Z1383⟩,⟨Z2237,(R Z5577 u56 56),Z2237,Z2237⟩,⟨(R u124 Z3081 124),Z6256,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4334,Z7318,(R u80 Z755 80)⟩,⟨(R u29 Z1508 29),(R Z5117 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z5697,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3384,Z6498,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,Z6766,(R u1 Z38 1)⟩,⟨Z1125,Z4587,(R Z7697 u104 104),Z1125⟩,⟨(R u52 Z1826 52),Z5276,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u113 Z2616 113),Z5964,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,Z3856,Z6925,Z292⟩,⟨(R u29 Z1267 29),(R Z4775 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2029 103),Z5498,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2835,Z6130,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z521 12),(R Z4146 u78 78),Z7174,(R u12 Z521 12)⟩,⟨Z1414,(R Z4874 u72 72),Z1414,Z1414⟩,⟨(R u124 Z2274 124),Z5607,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6366,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4414,(R Z7362 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5137 u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z5723,Z2435,Z2435⟩,⟨Z3455,(R Z6538 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,Z6830,(R u65 Z70 65)⟩,⟨Z1154,(R Z4667 u106 106),(R Z7769 u104 104),Z1154⟩,⟨Z1853,Z5422,Z1853,Z1853⟩,⟨Z2731,Z5994,Z2731,Z2731⟩⟩,⟨⟨(R Z326 u39 39),Z3885,Z6972,(R Z326 u39 39)⟩,⟨Z1323,(R Z4812 u72 72),Z1323,Z1323⟩,⟨Z2144,Z5521,Z2144,Z2144⟩,⟨Z2946,Z6182,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4174 u56 56) u78 78),Z7211,(R u12 Z568 12)⟩,⟨(R u29 Z1469 29),(R Z4903 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),(R Z5639 u56 56),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3259 u128 128),(R Z6418 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z957 u20 20),Z4470,(R Z7504 u104 104),(R Z957 u20 20)⟩,⟨Z1606,(R Z5159 u78 78),Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z5759,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,Z6581,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R Z6858 u104 104),(R u65 Z117 65)⟩,⟨Z1190,(R Z4694 u56 56),Z1190,Z1190⟩,⟨Z1927,(R Z5447 u106 106),Z1927,Z1927⟩,⟨Z2772,Z6034,Z2772,Z2772⟩⟩,⟨⟨Z369,(R Z4008 u72 72),(R Z7013 u104 104),Z369⟩,⟨Z1355,(R Z4833 u72 72),Z1355,Z1355⟩,⟨Z2210,Z5545,Z2210,Z2210⟩,⟨(R Z3021 u60 60),Z6206,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4227 u106 106),Z7250,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5096 u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R Z5665 u106 106),Z2329,Z2329⟩,⟨Z3326,Z6460,Z3326,Z3326⟩⟩,⟨⟨(R u84 Z1023 84),Z4519,Z7534,(R u84 Z1023 84)⟩,⟨Z1712,(R (R Z5188 u56 56) u78 78),Z1712,Z1712⟩,⟨(R u52 (R u49 Z2523 49) 52),(R Z5800 u106 106),(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩,⟨Z3563,Z6644,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,Z6736,(R u65 Z25 65)⟩,⟨Z1101,(R Z4562 u106 106),Z7645,Z1101⟩,⟨Z1799,Z5249,Z1799,Z1799⟩,⟨(R u52 (R u49 Z2578 49) 52),(R Z5859 u56 56),(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩⟩,⟨⟨(R u65 Z227 65),Z3821,Z6908,(R u65 Z227 65)⟩,⟨Z1231,(R (R Z4759 u72 72) u78 78),Z1231,Z1231⟩,⟨Z1975,Z5476,Z1975,Z1975⟩,⟨Z2818,Z6088,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z475 12),(R Z4048 u72 72),(R Z7087 u104 104),(R u12 Z475 12)⟩,⟨Z1396,(R Z4858 u72 72),Z1396,Z1396⟩,⟨Z2242,(R Z5583 u56 56),Z2242,Z2242⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),Z6268,(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4354 u56 56),(R Z7324 u104 104),(R u80 Z813 80)⟩,⟨(R u93 Z1527 93),(R Z5122 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),(R Z5703 u56 56),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3395,Z6508,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,Z6770,(R u1 Z42 1)⟩,⟨Z1137,(R Z4596 u106 106),(R Z7733 u104 104),Z1137⟩,⟨(R u52 Z1830 52),Z5283,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R (R u52 (R Z2650 u20 20) 52) u56 56) u60 60),Z5976,(R (R (R u52 (R Z2650 u20 20) 52) u56 56) u60 60),(R (R (R u52 (R Z2650 u20 20) 52) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3868,Z6948,(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1292 93),(R Z4782 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,(R Z5504 u56 56),Z2048,Z2048⟩,⟨(R (R Z2889 u104 104) u116 116),(R Z6140 u104 104),(R (R Z2889 u104 104) u116 116),(R (R Z2889 u104 104) u116 116)⟩⟩,⟨⟨Z550,(R Z4151 u78 78),Z7178,Z550⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R (R Z4885 u56 56) u72 72) u106 106),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2297 45),(R Z5613 u56 56),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3201,Z6374,Z3201,Z3201⟩⟩,⟨⟨(R Z907 u20 20),Z4422,(R Z7375 u104 104),(R Z907 u20 20)⟩,⟨(R u29 Z1568 29),(R Z5142 u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2468 80),(R (R Z5734 u56 56) u106 106),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3462,Z6549,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R Z6840 u104 104),(R u1 Z89 1)⟩,⟨Z1165,(R Z4672 u106 106),Z7777,Z1165⟩,⟨(R Z1868 u116 116),Z5430,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2752,Z6001,Z2752,Z2752⟩⟩,⟨⟨Z343,(R (R Z3980 u72 72) u78 78),Z6979,Z343⟩,⟨Z1332,(R Z4817 u72 72),Z1332,Z1332⟩,⟨Z2153,Z5527,Z2153,Z2153⟩,⟨(R Z2968 u60 60),Z6189,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4183 u78 78),Z7227,(R u12 Z575 12)⟩,⟨(R u29 Z1474 29),(R Z5064 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),Z5645,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3267 64),Z6432,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z962,Z4490,Z7510,Z962⟩,⟨(R u80 Z1644 80),(R Z5164 u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2510 113),(R Z5773 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,Z6592,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,Z6864,(R u65 Z127 65)⟩,⟨Z1196,Z4706,Z1196,Z1196⟩,⟨Z1943,Z5453,Z1943,Z1943⟩,⟨Z2776,Z6050,Z2776,Z2776⟩⟩,⟨⟨(R Z377 u16 16),(R Z4016 u72 72),Z7039,(R Z377 u16 16)⟩,⟨Z1359,(R Z4838 u72 72),Z1359,Z1359⟩,⟨Z2214,Z5553,Z2214,Z2214⟩,⟨(R u124 Z3029 124),Z6218,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4239 u56 56),(R Z7267 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5101 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),Z5670,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3337,Z6468,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4527 u106 106),(R Z7543 u104 104),(R u84 Z1032 84)⟩,⟨Z1735,Z5213,Z1735,Z1735⟩,⟨(R u49 Z2527 49),Z5806,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3570,Z6680,Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35367 ok35367)
