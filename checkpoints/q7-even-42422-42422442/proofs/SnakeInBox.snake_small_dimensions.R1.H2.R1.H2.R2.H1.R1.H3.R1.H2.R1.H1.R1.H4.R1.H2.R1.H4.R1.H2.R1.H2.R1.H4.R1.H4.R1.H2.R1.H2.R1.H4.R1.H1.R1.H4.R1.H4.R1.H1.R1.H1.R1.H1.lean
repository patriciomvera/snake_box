import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s36449 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 8707601871202370748430) (lf 57349)) (node (lf 100616656707719) (lf 15033172035) (lf 100616656707719) (lf 100616656707719)) (node (lf 48933703852101) (lf 7527136367765052981292) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726059) (lf 85222083821588) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004103) (lf 3359103) (lf 747680004737122326) (lf 13490004103)) (node (lf 1062944631225090188) (lf 8855247889082935050268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443449555) (lf 9372026949020989390894) (lf 16443449555) (lf 16443449555)) (node (lf 62129856716849) (lf 10402447408) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 774711505823563816) (lf 9076770951952484466724) (lf 1204243)) (node (lf 846776247694688404) (lf 7527055295275178770462) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6241755165) (lf 7527172407557188288576) (lf 6241755165) (lf 6241755165)) (node (lf 2056435) (lf 1130533264412213352) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606860) (lf 1135006070465912884) (lf 5369282628) (lf 10478164998020038606860)) (node (lf 4094009373) (lf 7895990182247599030312) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 698134917183275016) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 8707836055084459556872) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3490139) (lf 140747018371086) (lf 1204363)) (node (lf 57727649128487) (lf 6198817663272125448220) (lf 57727649128487) (lf 57727649128487)) (node (lf 127557845983368) (lf 9371909854331165917228) (lf 127557845983368) (lf 127557845983368)) (node (lf 132507057873069) (lf 137998776188950) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42333143932939) (lf 878297595318222876) (lf 82468741365782) (lf 42333143932939)) (node (lf 91277957943850287122169870) (lf 9371810766343270563868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426915254295) (lf 7527172400960118521908) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753663541484) (lf 16844898372) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537312389) (lf 1134999476013858856) (lf 1107976775717650470) (lf 10537312389)) (node (lf 135802505322663) (lf 7084369466302363254814) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523604055) (lf 123158187999296) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902398014) (lf 666607517010395144) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302685) (lf 900827140743299136) (lf 140751984590916) (lf 1302685)) (node (lf 8523358271) (lf 105564391079976) (lf 8523358271) (lf 8523358271)) (node (lf 6778560549) (lf 1044920334828765192) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 675616915288408076) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 675621313334919188) (lf 4630814725)) (node (lf 128104447385737) (lf 7379454319987958022172) (lf 128104447385737) (lf 128104447385737)) (node (lf 129757137707210) (lf 98967723868206) (lf 129757137707210) (lf 129757137707210)) (node (lf 8855504637150434525356) (lf 137999715696676) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95118293049477) (lf 1080949679992627228) (lf 8781397866791225835556) (lf 95118293049477)) (node (lf 35737416605737) (lf 9371954881531346681884) (lf 35737416605737) (lf 35737416605737)) (node (lf 5973401673) (lf 9371954894725486215220) (lf 5973401673) (lf 5973401673)) (node (lf 16980549875) (lf 17181925444) (lf 16980549875) (lf 16980549875))) (node (node (lf 118208171532435) (lf 1135014320024813612) (lf 1153052357631524902) (lf 118208171532435)) (node (lf 516157) (lf 109961766567966) (lf 516157) (lf 516157)) (node (lf 1585320401457348696) (lf 139651399532616) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358772929) (lf 747672309497905160) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1466531) (lf 918844288233209928) (lf 1071984262045827142) (lf 1466531)) (node (lf 1581121) (lf 9298122875837170237480) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 1130494775330652172) (lf 7986798631) (lf 7986798631)) (node (lf 3506477) (lf 76970512121868) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4764852231) (lf 3228021) (lf 81369229721620) (lf 4764852231)) (node (lf 26941055082509) (lf 9371720694350722990108) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 9371810776238875213870) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735727) (lf 137999849914406) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171591) (lf 900806791725080606) (lf 1107975676206022692) (lf 1171591)) (node (lf 12282388627) (lf 9371702681051725103134) (lf 12282388627) (lf 12282388627)) (node (lf 1810587) (lf 8265060179407863906358) (lf 1810587) (lf 1810587)) (node (lf 140204310421719) (lf 17181925446) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 729111) (lf 11677491246) (lf 130849266335792) (lf 729111)) (node (lf 2056383) (lf 131951999451166) (lf 2056383) (lf 2056383)) (node (lf 843843) (lf 9371954913417183887446) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 1098953083654275080) (lf 3350935) (lf 3350935))) (node (node (lf 125906229436549) (lf 13690830915) (lf 1099008059235991632) (lf 125906229436549)) (node (lf 12027736550504451858498) (lf 6715425585324827770924) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 132506789404841) (lf 1130493675953225742) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506497) (lf 8707836057283482812428) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548871) (lf 3293521) (lf 1153011674090078222) (lf 548871)) (node (lf 6715398561535624495238) (lf 16107724912) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166948361) (lf 105564659515436) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 85222083919892) (lf 1941613) (lf 1941613))) (node (node (lf 110512261111941) (lf 3506559) (lf 82467935879190) (lf 110512261111941)) (node (lf 1433647) (lf 7084369465202851627036) (lf 1433647) (lf 1433647)) (node (lf 14832836757) (lf 7084369478396991160372) (lf 14832836757) (lf 14832836757)) (node (lf 62129454063665) (lf 118757658394672) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 900827139132686376) (lf 9076861023945032040484) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 95668115193886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980386013) (lf 109964048269376) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675216444) (lf 140754334580840) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 121506572181645) (lf 864791188308672547) (lf 130849266253892) (lf 121506572181645)) (node (lf 12953559213) (lf 9371729708147047514152) (lf 12953559213) (lf 12953559213)) (node (lf 1597603) (lf 1130493675550572552) (lf 1597603) (lf 1597603)) (node (lf 3244303) (lf 9076861008551869251592) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3408225) (lf 140747018387470) (lf 1597587)) (node (lf 3288670245) (lf 6715326497336932417564) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 9371954890327439704108) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 1062934734277804054) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797112474035109892) (lf 878301993364799516) (lf 1044917583902015510) (lf 9887797112474035109892)) (node (lf 855780147877691534) (lf 7896125283639350624284) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103366625961301253300994070) (lf 8265060178308352278580) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913395) (lf 118757658394692) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 878307491996762156) (lf 1044926379994955814) (lf 1237015)) (node (lf 1107989974220161174) (lf 8855256897381701435422) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843423) (lf 9372026958916594040896) (lf 1843423) (lf 1843423)) (node (lf 141304358953183) (lf 675614714117668872) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 15101075615) (lf 963875879145463872) (lf 140753461166148) (lf 15101075615)) (node (lf 8523341871) (lf 8855337967672552390696) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 1071941932593037320) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 738667309400621068) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 6125057704176870785044) (lf 11074084997)) (node (lf 1044928033423917192) (lf 8855193845887406506012) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 129757137707148) (lf 7527091332868290822190) (lf 129757137707148) (lf 129757137707148)) (node (lf 1957999) (lf 1044925283906158628) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 13087506460) (lf 90164651491364) (lf 1171471)) (node (lf 11215908654132681343016) (lf 9372080982320913285148) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14564384969) (lf 138550545711156) (lf 14564384969) (lf 14564384969)) (node (lf 139104664461493) (lf 138003205521478) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782210711) (lf 864786796906020910) (lf 127550328700976) (lf 118209782210711)) (node (lf 516139) (lf 112160789856286) (lf 516139) (lf 516139)) (node (lf 15101321433) (lf 9371909871923351961676) (lf 15101321433) (lf 15101321433)) (node (lf 1157564759124345056) (lf 1153012773199069192) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 88253503491431971867082756) (lf 13423108168) (lf 140753326932038) (lf 88253503491431971867082756)) (node (lf 140750441922748) (lf 9371954888128416448552) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257831) (lf 137998105083916) (lf 15638257831) (lf 15638257831)) (node (lf 3178801) (lf 1062926485121695756) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79187223900077411688054791) (lf 3252619) (lf 1044916484390387732) (lf 79187223900077411688054791)) (node (lf 90671650296583557193433100) (lf 7527055294175667142684) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1513271053890756684) (lf 112161863598126) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16040943791) (lf 137999850012710) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938911371) (lf 963857187447791646) (lf 1044925280483328036) (lf 96217938911371)) (node (lf 1482805) (lf 7084324430306089467934) (lf 1482805) (lf 1482805)) (node (lf 1826971) (lf 8855401025763917086774) (lf 1826971) (lf 1826971)) (node (lf 140204310323383) (lf 138004279394384) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1261056275651919880) (lf 819754099167117364) (lf 1062968266563715120) (lf 1261056275651919880)) (node (lf 1400987) (lf 139648580960286) (lf 1400987) (lf 1400987)) (node (lf 548899) (lf 138552827412566) (lf 548899) (lf 548899)) (node (lf 3482023) (lf 1044909887320539144) (lf 3482023) (lf 3482023))) (node (node (lf 8412526040113556504708) (lf 1144026463994478659) (lf 140753461166160) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 8264952087519248678956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108474212521) (lf 85221681184782) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195205) (lf 6051198666989325418510) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 78070694674446) (lf 1106053)) (node (lf 8486322024707295297670) (lf 16912769148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 7896125292435443646508) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930605) (lf 1130533258775068692) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1006739467) (lf 756694358065217564) (lf 1062931982679670806) (lf 1006739467)) (node (lf 26941189316623) (lf 100066027552796) (lf 26941189316623) (lf 26941189316623)) (node (lf 120960776290452) (lf 9371765743541136310324) (lf 120960776290452) (lf 120960776290452)) (node (lf 13577312604388730732592) (lf 138004547862576) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7748434236364146507923) (lf 918841537642201128) (lf 1044926379994775590) (lf 7748434236364146507923)) (node (lf 7986405415) (lf 7084360459103108497438) (lf 7986405415) (lf 7986405415)) (node (lf 1810589) (lf 112163071557696) (lf 1810589) (lf 1810589)) (node (lf 141304224653501) (lf 140754334613612) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10551960965571011592206) (lf 918834384642531382) (lf 127550328799300) (lf 10551960965571011592206)) (node (lf 12685058205) (lf 98967321215016) (lf 12685058205) (lf 12685058205)) (node (lf 7852597349) (lf 137997836484616) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 7969633027961332547596) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1071934784022380558) (lf 1409359877)) (node (lf 7046766629) (lf 7895918118056491204636) (lf 7046766629) (lf 7046766629)) (node (lf 59928551710733) (lf 138550008840236) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091565) (lf 1130538756467507222) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13758472331) (lf 900805692213190684) (lf 8781623039076013375510) (lf 13758472331)) (node (lf 1071961176664227982) (lf 9371864809538799108124) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568621101266) (lf 8265105214304626065460) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16577880243) (lf 129752774836292) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563207) (lf 918841537910636588) (lf 1062940778772955174) (lf 2080563207)) (node (lf 4362526773) (lf 7527136360068471586846) (lf 4362526773) (lf 4362526773)) (node (lf 14967038111) (lf 8855355999663247949896) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099733975230) (lf 8707538817509052563464) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123158188507292) (lf 12885426211) (lf 129749620490310) (lf 123158188507292)) (node (lf 12953575583) (lf 7896125290236420390952) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 1130538755527983112) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 9076536751577721241612) (lf 3162407) (lf 3162407)))) (node (node (node (lf 738671712145571973) (lf 3162479) (lf 7969732111551181389844) (lf 738671712145571973)) (node (lf 3154485291) (lf 6420241642551826022428) (lf 3154485291) (lf 3154485291)) (node (lf 14899822734) (lf 9297978763947629002798) (lf 14899822734) (lf 14899822734)) (node (lf 13503521126143666995246) (lf 1130533259848810532) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1215988393071165446) (lf 1144021518205829148) (lf 1062939679261065252) (lf 1215988393071165446)) (node (lf 1466419) (lf 6715371534432717832222) (lf 1466419) (lf 1466419)) (node (lf 778333) (lf 7896071254737473241142) (lf 778333) (lf 778333)) (node (lf 2023543) (lf 138004547862598) (lf 2023543) (lf 2023543))) (node (node (lf 963870386419851410) (lf 900827139535339566) (lf 118753161953328) (lf 963870386419851410)) (node (lf 1564861) (lf 8855401012569777553438) (lf 1564861) (lf 1564861)) (node (lf 17248821469) (lf 9371954907919625748556) (lf 17248821469) (lf 17248821469)) (node (lf 1157563658807279808) (lf 972852292208689160) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 88255274414894044026257412) (lf 1144024264971190339) (lf 1071975465952673872) (lf 88255274414894044026257412)) (node (lf 680003) (lf 9372080988917983051816) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 137998105182220) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 1044912086343794700) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 6125057705276382412822) (lf 10134610055)) (node (lf 90673421238057828838834188) (lf 95667980976156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7718232147) (lf 117659421818926) (lf 7718232147) (lf 7718232147)) (node (lf 17114718383) (lf 1062940781927301158) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671480967) (lf 1080971123556745246) (lf 1044925280483409956) (lf 10671480967)) (node (lf 7852171301) (lf 8264916051025648255006) (lf 7852171301) (lf 7852171301)) (node (lf 2056395) (lf 8855446061760190873654) (lf 2056395) (lf 2056395)) (node (lf 1144050111280365750) (lf 138005084799056) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1302683) (lf 918833285130903604) (lf 1062977062656868400) (lf 1302683)) (node (lf 1548349) (lf 7527046293573482151976) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 9298240000213807661152) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 1107960283043250184) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 14362001443) (lf 8707908156658962727000) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 9371756731943835041836) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855486620552901755048) (lf 1062934733740933134) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342661) (lf 675618014800035854) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 78070694838286) (lf 1138823)) (node (lf 22542605918217) (lf 17046683715) (lf 22542605918217) (lf 22542605918217)) (node (lf 14497161352) (lf 9298077842039919706156) (lf 14497161352) (lf 14497161352)) (node (lf 68726792233005) (lf 85222217875478) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624270987) (lf 878296495806578716) (lf 82468741349398) (lf 13624270987)) (node (lf 61026049810447) (lf 7896071240443822080028) (lf 61026049810447) (lf 61026049810447)) (node (lf 134155184308372) (lf 8855301945472603127860) (lf 134155184308372) (lf 134155184308372)) (node (lf 141303419347177) (lf 138005219033136) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516339626131) (lf 1080971124227833896) (lf 91264834371622) (lf 99516339626131)) (node (lf 100617327796375) (lf 8855247890182446678046) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 8855401031261475225664) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 630578719186059272) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12819095703) (lf 13087719478) (lf 17180524612) (lf 12819095703)) (node (lf 16980091037) (lf 9371765736944066543656) (lf 16980091037) (lf 16980091037)) (node (lf 7315693637) (lf 137997836664840) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 666609716033650700) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3260771) (lf 1153049057485979662) (lf 2483134469)) (node (lf 7046766601) (lf 9297870667660967264284) (lf 7046766601) (lf 7046766601)) (node (lf 59928551661581) (lf 7527082325669036064814) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 1130494776941264932) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13758472325) (lf 918841536836894748) (lf 747687702794911780) (lf 13758472325)) (node (lf 62125695688749) (lf 9298122869240100470812) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568621101206) (lf 9371909858729212428340) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 68727329300533) (lf 134150821412932) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 30238650327059) (lf 11544059948) (lf 8781623047872106397734) (lf 30238650327059)) (node (lf 4362510377) (lf 105563719991326) (lf 4362510377) (lf 4362510377)) (node (lf 1843297) (lf 123158724870216) (lf 1843297) (lf 1843297)) (node (lf 141304359002337) (lf 738665110377365512) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 417827) (lf 1135012667535679552) (lf 1044953867785797702) (lf 417827)) (node (lf 17114325175) (lf 9298077839840896450600) (lf 17114325175) (lf 17114325175)) (node (lf 7986864231) (lf 1130484879725854732) (lf 7986864231) (lf 7986864231)) (node (lf 3326247) (lf 76970511958028) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 81368424251412) (lf 2617319431)) (node (lf 11745452171) (lf 7527046286976412385308) (lf 11745452171) (lf 11745452171)) (node (lf 130856783528078) (lf 8265006131814288850990) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735783) (lf 140754334023716) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480971) (lf 810737553727979550) (lf 90164651655204) (lf 10671480971)) (node (lf 92487031301390908245950482) (lf 8264898036627138740254) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827037) (lf 9298023804341949300790) (lf 1827037) (lf 1827037)) (node (lf 69826975162455) (lf 135250333057094) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 188437) (lf 1008901984982138926) (lf 17180442672) (lf 188437)) (node (lf 2056381) (lf 8855446048566051340318) (lf 2056381) (lf 2056381)) (node (lf 942181) (lf 139651667968076) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 74772159954952) (lf 3219847) (lf 3219847))) (node (node (lf 125906229469349) (lf 1008918477656555596) (lf 1062977062656868432) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 8264925065921484406828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 1130533258238197772) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3350935) (lf 1044912086343876620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3416479) (lf 738672807629848598) (lf 1122313)) (node (lf 130304812884133) (lf 7379508363183486566428) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728659) (lf 123156980039726) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 1130538757541249062) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171597) (lf 1135014319085289502) (lf 1107975676206120996) (lf 1171597)) (node (lf 134702322573477) (lf 9371720695450234617886) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510321741) (lf 131953610063926) (lf 6510321741) (lf 6510321741)) (node (lf 1024123) (lf 1130533263338471512) (lf 1024123) (lf 1024123))) (node (node (lf 33537050976269) (lf 12080021539) (lf 140753326932016) (lf 33537050976269)) (node (lf 8389140541) (lf 94569274638376) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 9372081019704308629600) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 1062924286098538504) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120685952352403462) (lf 1144031961552699459) (lf 9076861061328427384936) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 8264961094718503436332) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 738675560972320788) (lf 1925227) (lf 1925227)) (node (lf 3293511) (lf 738668408912248846) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 8781388847497343172622) (lf 90117)) (node (lf 127005875314855) (lf 15033983072) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 7896071249239915102252) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 137998641954836) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261111943) (lf 3383707) (lf 747680006079299606) (lf 110512261111943)) (node (lf 1062952877763674252) (lf 98966515908636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14564352149) (lf 138550143057966) (lf 14564352149) (lf 14564352149)) (node (lf 62129722695761) (lf 16844898352) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 783718705078321192) (lf 8781695104366632828964) (lf 1543675923)) (node (lf 1098981675319574692) (lf 7895990176750040891422) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8389369885) (lf 7896107289032050409536) (lf 8389369885) (lf 8389369885)) (node (lf 2056427) (lf 1071984265065775208) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663780156267462668) (lf 1144013269854748707) (lf 118753161953348) (lf 85837127663780156267462668)) (node (lf 8389107757) (lf 8264925063722461151272) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 1130480481410842632) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 9076770936559321677832) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3539291) (lf 78070694854670) (lf 1335435)) (node (lf 2751782921) (lf 6346391615862070296604) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 8855446056262632734764) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 137998776270870) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42333143932933) (lf 810733698323603484) (lf 1044917583901933590) (lf 42333143932933)) (node (lf 131403384971431) (lf 7527172387765978988572) (lf 131403384971431) (lf 131403384971431)) (node (lf 65427317907527) (lf 109963242962996) (lf 65427317907527) (lf 65427317907527)) (node (lf 140753663541480) (lf 10402529348) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12147990677) (lf 1135014319756378152) (lf 140748628983846) (lf 12147990677)) (node (lf 135801968320663) (lf 7379517371482252951582) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054815) (lf 9371954901322555981888) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544365527102) (lf 7969660047360073564168) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15100797085) (lf 918839882200670272) (lf 140753058463812) (lf 15100797085)) (node (lf 4228309023) (lf 7527172394363048755240) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 1130531058946473992) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 6125057699778824273932) (lf 3522847) (lf 3522847)))) (node (node (node (lf 78582687194285503361908741) (lf 3228009) (lf 7969669061156398088212) (lf 78582687194285503361908741)) (node (lf 92919873962120) (lf 7527028272577902870556) (lf 92919873962120) (lf 92919873962120)) (node (lf 120960038027404) (lf 9297969756748374245422) (lf 120960038027404) (lf 120960038027404)) (node (lf 9298240007368015970476) (lf 90170355925028) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112710479093893) (lf 1080971123422527516) (lf 9076545771971115532324) (lf 112710479093893)) (node (lf 62125695672361) (lf 131951865233436) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510288969) (lf 131953475846196) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576181) (lf 10402529350) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782145171) (lf 810743593928343587) (lf 4698177584) (lf 118209782145171)) (node (lf 499755) (lf 7896125284738862252062) (lf 499755) (lf 499755)) (node (lf 1585320401457348688) (lf 8855401037858544992332) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224686305) (lf 747672309632122888) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1351717) (lf 963880277192015907) (lf 1108013059601662022) (lf 1351717)) (node (lf 1441187619047702576) (lf 8855446054063609479208) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6912794663) (lf 85221546786828) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 76971183210508) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617434119) (lf 3277173) (lf 1044916484390289428) (lf 2617434119)) (node (lf 59926672416805) (lf 6641611578635998052380) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396716473473078755400) (lf 109962840309806) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194287) (lf 91269867552806) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745353871) (lf 900827138461597726) (lf 140748494766116) (lf 11745353871)) (node (lf 16308953267) (lf 6420241643651337650206) (lf 16308953267) (lf 16308953267)) (node (lf 1827027) (lf 8855355989767643299894) (lf 1827027) (lf 1827027)) (node (lf 140204310421687) (lf 118757658394704) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 172041) (lf 1135002774548742190) (lf 134148203872304) (lf 172041)) (node (lf 1466539) (lf 9298239963929923944478) (lf 1466539) (lf 1466539)) (node (lf 843811) (lf 131955757547606) (lf 843811) (lf 843811)) (node (lf 3416479) (lf 140746615717896) (lf 3416479) (lf 3416479))) (node (node (lf 8412526040113757855906) (lf 13691805772) (lf 1108015258624950352) (lf 8412526040113757855906)) (node (lf 12027664485213765386246) (lf 7084360466799689891884) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108608430249) (lf 747682759824424974) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522881) (lf 1153049057351761932) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 747675608838094862) (lf 548875)) (node (lf 8486322024707362447522) (lf 1135039055815114819) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259970569) (lf 9298023798844391161900) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930667) (lf 137998642053140) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13490266249) (lf 3539327) (lf 82468070096918) (lf 13490266249)) (node (lf 26941189349415) (lf 7527091322972686172188) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443449493) (lf 7527091336166825705524) (lf 16443449493) (lf 16443449493)) (node (lf 13577312605488510992464) (lf 127553751547952) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161191059) (lf 918826688060915747) (lf 1153051257985663012) (lf 14161191059)) (node (lf 1098981675319459988) (lf 9297942726354516951070) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101304989) (lf 7896125303430559924288) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050138345532) (lf 1130537662727225452) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8117414155484147122316) (lf 864791194952532022) (lf 134148203790404) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 7379508369780556333096) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 747682759421771784) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326231) (lf 1153056753664835592) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 972855590743834638) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 7084261378811794538524) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925323) (lf 131952938975276) (lf 1925323) (lf 1925323)) (node (lf 132507057823949) (lf 1130533258909286422) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9887797121270128132100) (lf 864780749122306076) (lf 1062931982679932950) (lf 9887797121270128132100)) (node (lf 1071961176664260774) (lf 8855355975473992138780) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151126) (lf 8855355988668131672116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852679251) (lf 138003205521476) (lf 7852679251) (lf 7852679251))) (node (node (lf 2080563219) (lf 900814488306475052) (lf 140748629000230) (lf 2080563219)) (node (lf 1107986125593821334) (lf 100066161770526) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17114603743) (lf 138551351017536) (lf 17114603743) (lf 17114603743)) (node (lf 141304358887647) (lf 675614715594063880) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1581213) (lf 1008911876090257472) (lf 140753998102596) (lf 1581213)) (node (lf 8523341855) (lf 109962437656616) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 1130534357481406472) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 738667310071709708) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3195245) (lf 738671705970737172) (lf 10000375941)) (node (lf 127554691580040) (lf 92369446043676) (lf 127554691580040) (lf 127554691580040)) (node (lf 16040681615) (lf 7896026214343152943150) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574767) (lf 1044925281758674980) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25840603750411) (lf 1134992876326379548) (lf 90165322580004) (lf 25840603750411)) (node (lf 11216124826914795126824) (lf 6346436652957855711262) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 123709622509769) (lf 139650057355316) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549813) (lf 127553751547974) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782145159) (lf 864786790463569966) (lf 129749620391984) (lf 118209782145159)) (node (lf 516123) (lf 9298077834343338311710) (lf 516123) (lf 516123)) (node (lf 17248821471) (lf 8855446073854818779212) (lf 17248821471) (lf 17248821471)) (node (lf 1157564759124345024) (lf 74771354484744) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 88255274414894044227608610) (lf 13422362691) (lf 140753998102598) (lf 88255274414894044227608610)) (node (lf 565315) (lf 131952670539816) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 85221546967052) (lf 16577847527) (lf 16577847527)) (node (lf 3211569) (lf 140746884153356) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9597689991) (lf 3277175) (lf 1062930883168305172) (lf 9597689991)) (node (lf 90673421238059478307651620) (lf 7895990175650529263644) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1513271053890756680) (lf 9298077843139431333934) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17114718439) (lf 1130522264866586662) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671480971) (lf 963877533244899358) (lf 1062939679261245476) (lf 10671480971)) (node (lf 3557187605) (lf 7379472335485979164702) (lf 3557187605) (lf 3557187605)) (node (lf 1728715) (lf 117659958689846) (lf 1728715) (lf 1728715)) (node (lf 140204310192311) (lf 129752774836304) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 237595) (lf 864790095440904244) (lf 1071975465952673840) (lf 237595)) (node (lf 2056363) (lf 9372080983420424912926) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 139652339056726) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 1062924286098456584) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 1144026468625399884) (lf 1108019656671526992) (lf 1368103)) (node (lf 1646665) (lf 8855247897879028072492) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 137998239318030) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227973) (lf 666610814739972110) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 972855590743572494) (lf 1204357)) (node (lf 1384489) (lf 16912449603) (lf 1384489) (lf 1384489)) (node (lf 57730333745161) (lf 8265060173910305767468) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722466349) (lf 1130537656821645332) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9597722763) (lf 878294296783290396) (lf 1107967979624464406) (lf 9597722763)) (node (lf 61026184060967) (lf 9297978754052024352796) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098999269854691476) (lf 7527136372163099492404) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 132507192107241) (lf 130852286480432) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 1008898681950502947) (lf 1107976775717486630) (lf 1220629)) (node (lf 7986405399) (lf 7527082316872943042590) (lf 7986405399) (lf 7986405399)) (node (lf 16980353229) (lf 9298077853035035983936) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131228) (lf 1130538762373087342) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10551960982613777399830) (lf 963877534855512118) (lf 129749620490308) (lf 10551960982613777399830)) (node (lf 16980091061) (lf 7379517376979811090472) (lf 16980091061) (lf 16980091061)) (node (lf 7047258181) (lf 85221278515208) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 1152999579327774732) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 140747018469390) (lf 2483101701)) (node (lf 3288670217) (lf 8264852999531353325596) (lf 3288670217) (lf 3288670217)) (node (lf 59928820162629) (lf 139649520484396) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 140747891458070) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112710479093899) (lf 900805692213452828) (lf 9076861016248450646038) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 8265105201110486532124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999917878962176150) (lf 8855401024664405458996) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 9224480056519836713138) (lf 138004547862596) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691241495) (lf 963864884028997667) (lf 1071947978161913894) (lf 3691241495)) (node (lf 450613) (lf 7896071241543333707806) (lf 450613) (lf 450613)) (node (lf 2089183) (lf 112163608428616) (lf 2089183) (lf 2089183)) (node (lf 9445881521099197104318) (lf 8781325793804024987656) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 303139) (lf 12886237248) (lf 130849266335814) (lf 303139)) (node (lf 17114341567) (lf 8265060171711282511912) (lf 17114341567) (lf 17114341567)) (node (lf 7986815079) (lf 140747891343368) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 1153011673955860492) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3285391) (lf 8560027921910960783380) (lf 1105927)) (node (lf 11745468587) (lf 6641602571436743295004) (lf 11745468587) (lf 11745468587)) (node (lf 15973564558) (lf 9371765740242601426990) (lf 15973564558) (lf 15973564558)) (node (lf 140203907735787) (lf 1071946881670430756) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1215997189164187654) (lf 878296495940796446) (lf 1071946878650023972) (lf 1215997189164187654)) (node (lf 3691421747) (lf 7379454321087469649950) (lf 3691421747) (lf 3691421747)) (node (lf 761939) (lf 8265006136212335362102) (lf 761939) (lf 761939)) (node (lf 69826975260759) (lf 130852286480454) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 963870385950048390) (lf 918829986596020270) (lf 127550328717360) (lf 963870385950048390)) (node (lf 1548467) (lf 117658348077086) (lf 1548467) (lf 1548467)) (node (lf 17248821465) (lf 131955086458956) (lf 17248821465) (lf 17248821465)) (node (lf 3162371) (lf 1044909887320358920) (lf 3162371) (lf 3162371))) (node (node (lf 99517413531813) (lf 1144024269602144328) (lf 1098997064119550032) (lf 99517413531813)) (node (lf 1663171) (lf 6641611587432091074604) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 1044920335097200652) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391803) (lf 1062926485121712140) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 738672805482364950) (lf 11208351879)) (node (lf 90673421238059478307602444) (lf 9297942725255005323292) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12470512451469747699730) (lf 9298122879135705120814) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9372026984762366017710) (lf 1130533259983028262) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11745222791) (lf 10940039198) (lf 1062939679261327396) (lf 11745222791)) (node (lf 7852171285) (lf 8855211861385427648542) (lf 7852171285) (lf 7852171285)) (node (lf 1663131) (lf 123157516910646) (lf 1663131) (lf 1663131)) (node (lf 1144050111280234678) (lf 138005219033168) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1269907) (lf 918841538447507508) (lf 1071984262045827120) (lf 1269907)) (node (lf 4362575925) (lf 7895981175048344272936) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 9372026976508780085344) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 140746615734280) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120685952419553314) (lf 14362001475) (lf 1153049062452035672) (lf 88859811120685952419553314)) (node (lf 40136939708425) (lf 7084369473998944649260) (lf 40136939708425) (lf 40136939708425)) (node (lf 1049465172316979368) (lf 1071941932995690510) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162439) (lf 6125057700878335901710) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 972855590743736334) (lf 1204359)) (node (lf 57727112241189) (lf 17047249022) (lf 57727112241189) (lf 57727112241189)) (node (lf 15570903176) (lf 8855401020266358947884) (lf 15570903176) (lf 15570903176)) (node (lf 110016382146554406048989228) (lf 137998776008726) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624500363) (lf 783712100156727324) (lf 1044917583901917206) (lf 13624500363)) (node (lf 61026049777679) (lf 8265006121918684200988) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 105565196386356) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837160) (lf 17181138992) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537312403) (lf 11275624488) (lf 972868784883269670) (lf 10537312403)) (node (lf 135801968418983) (lf 98966650126366) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510338135) (lf 117660629778496) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 630578719320277000) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14966579351) (lf 1135007169977540662) (lf 1044953867785797700) (lf 14966579351)) (node (lf 1564735) (lf 7896071247040891846696) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 85221278613512) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 6051207673089068548108) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 9076861011850404134926) (lf 4630618117)) (node (lf 92919941079177) (lf 9371657643955939688476) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947140) (lf 7896017207143898185774) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 90170355744804) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11611119757) (lf 963856087936163868) (lf 747687703466000420) (lf 11611119757)) (node (lf 35737416622121) (lf 9371909845535072895004) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553951382) (lf 8855446060660679245876) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1675407238955417652) (lf 138005084799044) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 47832447049751) (lf 11543273516) (lf 1153040263003439142) (lf 47832447049751)) (node (lf 532533) (lf 9298023791147809767454) (lf 532533) (lf 532533)) (node (lf 53332690018385) (lf 131954818023496) (lf 53332690018385) (lf 53332690018385)) (node (lf 141304359002305) (lf 738665111048454152) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1351843) (lf 1135014321366990912) (lf 1062968266563715142) (lf 1351843)) (node (lf 12819226783) (lf 9371864816135868874792) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 738675560435449868) (lf 7449927751) (lf 7449927751)) (node (lf 3375405) (lf 76971183046668) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 81368558469140) (lf 4764803079)) (node (lf 15772016811) (lf 7895981168451274506268) (lf 15772016811) (lf 15772016811)) (node (lf 53331750395977) (lf 8855301942174068244526) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 91269867372582) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 878300893987373086) (lf 90165322743844) (lf 11745222795)) (node (lf 12282405043) (lf 8855193846986918133790) (lf 12282405043) (lf 12282405043)) (node (lf 1810643) (lf 7896107283534492270646) (lf 1810643) (lf 1810643)) (node (lf 69826975162423) (lf 138005219033158) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5972877333) (lf 1080959579020197934) (lf 118753162035248) (lf 5972877333)) (node (lf 1564851) (lf 123155906297886) (lf 1564851) (lf 1564851)) (node (lf 827459) (lf 9372081008709192351820) (lf 827459) (lf 827459)) (node (lf 3227907) (lf 972852292208853000) (lf 3227907) (lf 3227907))) (node (node (lf 99517413499013) (lf 1008918479804039244) (lf 1071984262045827152) (lf 99517413499013)) (node (lf 11953940559313576148996) (lf 95669054717996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960348811304) (lf 1130534357749841932) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3375425) (lf 1062926485121794060) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4899282953) (lf 3473789) (lf 8560027923010472411158) (lf 4899282953)) (node (lf 130303739076749) (lf 7527082315773431414812) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 9298167915131978907694) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946225) (lf 140754334040102) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1171593) (lf 1144003926154002462) (lf 140748494864420) (lf 1171593)) (node (lf 134702322573461) (lf 6641611579735509680158) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389402717) (lf 138550679928886) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 1130538760896692312) (lf 1040507) (lf 1040507))) (node (node (lf 10478020865789331144716) (lf 12080930868) (lf 140753461166128) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 9297933724652820332584) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 138554572243056) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 1098953083654373384) (lf 3326217) (lf 3326217))) (node (node (lf 100617059377319) (lf 1144031966183538774) (lf 1153051262549065832) (lf 100617059377319)) (node (lf 57730333745223) (lf 100067101294636) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 1130493676355878932) (lf 7449976939) (lf 7449976939)) (node (lf 3342663) (lf 738668409583337486) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 9002749776382260445198) (lf 548869)) (node (lf 100617059360903) (lf 1135030259721961507) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 8265006130714777223212) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 85222083837972) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342520453) (lf 3408255) (lf 747680006213517334) (lf 11342520453)) (node (lf 8707709974640019669132) (lf 9297969746852769595420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16443400341) (lf 139649654702126) (lf 16443400341) (lf 16443400341)) (node (lf 62129722695729) (lf 10402529328) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5570207763) (lf 864783498371137576) (lf 9076843009546522525732) (lf 5570207763)) (node (lf 1098981675319574676) (lf 8264925058224903012382) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1843421) (lf 8265042170506912530496) (lf 1843421) (lf 1843421)) (node (lf 2072701) (lf 1130534363923857512) (lf 2072701) (lf 2072701))) (node (node (lf 10537312397) (lf 1144013269854871604) (lf 127550328717380) (lf 10537312397)) (node (lf 8389107741) (lf 95668786282536) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 698136016694919176) (lf 1990851) (lf 1990851)) (node (lf 3162383) (lf 1153040260990173192) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3318163) (lf 972855590743752718) (lf 1597579)) (node (lf 7046766631) (lf 6420178592157042720796) (lf 7046766631) (lf 7046766631)) (node (lf 1679563) (lf 123156845821996) (lf 1679563) (lf 1679563)) (node (lf 139104127639725) (lf 1130522263792844822) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217674757) (lf 878300893853155356) (lf 140747555258390) (lf 42334217674757)) (node (lf 131403384971407) (lf 109961632350236) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426780905495) (lf 9371846808334429126708) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753663525096) (lf 16844980292) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12147925125) (lf 878300894926897196) (lf 91264834388006) (lf 12147925125)) (node (lf 855784546461073558) (lf 7527091324072197799966) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8523603999) (lf 131954281152576) (lf 8523603999) (lf 8523603999)) (node (lf 115457101795695841518534718) (lf 8707529810309797806088) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1581215) (lf 918841539252813888) (lf 1108015258624950340) (lf 1581215)) (node (lf 8523341879) (lf 7896107275837910876200) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 1062934733338279944) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 738667307924226060) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 8707538824106122330132) (lf 9463472261)) (node (lf 127554691580068) (lf 7895963154052764991516) (lf 127554691580068) (lf 127554691580068)) (node (lf 1062970472097464460) (lf 9371756733043346669614) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298226494919463764140) (lf 137999715713060) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552966797) (lf 10940022812) (lf 1153012775078117412) (lf 112711552966797)) (node (lf 62126769446957) (lf 138548935098396) (lf 62126769446957) (lf 62126769446957)) (node (lf 1549291054346977352) (lf 9298239976024551850036) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16443662517) (lf 16844980294) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985488007) (lf 819750793317302307) (lf 5369266224) (lf 100615985488007)) (node (lf 499739) (lf 8265060166213724373022) (lf 499739) (lf 499739)) (node (lf 1585320401457315920) (lf 117661435084876) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304224686273) (lf 747672310303211528) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 29140078370853) (lf 963880284506996808) (lf 140753058463814) (lf 29140078370853)) (node (lf 17248559295) (lf 123156577386536) (lf 17248559295) (lf 17248559295)) (node (lf 16040927463) (lf 137998104920076) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 972854491232108556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764917767) (lf 3162487) (lf 81369229738004) (lf 4764917767)) (node (lf 59926672416781) (lf 6715398554930970476572) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513262256791060552) (lf 7896125293534955274286) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114718443) (lf 137999849930790) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302671) (lf 918821190502998046) (lf 90165322760228) (lf 1302671)) (node (lf 16308920467) (lf 6641602572536254922782) (lf 16308920467) (lf 16308920467)) (node (lf 1827019) (lf 112162400469046) (lf 1827019) (lf 1827019)) (node (lf 135805995245751) (lf 138003205521488) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 729109) (lf 1135014320159031342) (lf 17180524592) (lf 729109)) (node (lf 1466523) (lf 9372026940224896368670) (lf 1466523) (lf 1466523)) (node (lf 876611) (lf 9298239994716249522262) (lf 876611) (lf 876611)) (node (lf 3449251) (lf 74772159971336) (lf 3449251) (lf 3449251))) (node (node (lf 8412490009117514285188) (lf 1135019264605519939) (lf 140753326932048) (lf 8412490009117514285188)) (node (lf 12027736542807803314182) (lf 7379508371979579588652) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789388489) (lf 137998239137806) (lf 132506789388489) (lf 132506789388489)) (node (lf 3547567) (lf 9076861010750892507148) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3162451) (lf 1153012773601722382) (lf 548883)) (node (lf 8486285992611741450374) (lf 1135039060579942512) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333810761) (lf 7527172396562072010796) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792478797) (lf 1130531059751780372) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 900812293645844612) (lf 711654507528044572) (lf 82468741185558) (lf 900812293645844612)) (node (lf 26941189349391) (lf 7896026204447548293148) (lf 26941189349391) (lf 26941189349391)) (node (lf 16443482261) (lf 8264961099116549947444) (lf 16443482261) (lf 16443482261)) (node (lf 13577312605488510795824) (lf 138004279394352) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 918826693899681832) (lf 91264834207782) (lf 12013723795)) (node (lf 1499191) (lf 9371729702649489375262) (lf 1499191) (lf 1499191)) (node (lf 1810637) (lf 8265060184905422045248) (lf 1810637) (lf 1810637)) (node (lf 114852565098911132447113276) (lf 1108015261108060268) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302559) (lf 864791188510081078) (lf 17180442692) (lf 1302559)) (node (lf 16980123837) (lf 7527082322370501181480) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 1130494775062216712) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 6051171644292049518604) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3473761) (lf 1044913185855504398) (lf 1089541)) (node (lf 57727649128485) (lf 7379409283991684235292) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663115) (lf 9298239971626505338924) (lf 1663115) (lf 1663115)) (node (lf 132507057823917) (lf 1071941933532561430) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10537246859) (lf 864776894858919964) (lf 140747555340310) (lf 10537246859)) (node (lf 1071952929991475342) (lf 112160655638556) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415255) (lf 112162266251316) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896979) (lf 127553751547972) (lf 7986896979) (lf 7986896979))) (node (node (lf 3691175955) (lf 918828892922937388) (lf 972868784883367974) (lf 3691175955)) (node (lf 1107989974220062870) (lf 9297978755151535980574) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827031) (lf 139650862661696) (lf 1827031) (lf 1827031)) (node (lf 9445881521099734106334) (lf 675614716265152520) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1843357) (lf 1080969474624847936) (lf 118753162035270) (lf 1843357)) (node (lf 12953575607) (lf 9298059825442386935848) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 1098963530357309448) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 7969732107153134878732) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 738671707447132180) (lf 11074117765)) (node (lf 127554691563656) (lf 9297915703657241051164) (lf 127554691563656) (lf 127554691563656)) (node (lf 16040845455) (lf 8855256906177794457646) (lf 16040845455) (lf 16040845455)) (node (lf 69826438324271) (lf 1130531060825522212) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 25840603750407) (lf 1135014318951071772) (lf 972867685371478052) (lf 25840603750407)) (node (lf 11216124835161333678124) (lf 6420223629252828135454) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101272265) (lf 9372080995515052818484) (lf 15101272265) (lf 15101272265)) (node (lf 16443547829) (lf 138004279394374) (lf 16443547829) (lf 16443547829))) (node (node (lf 819742003734659206) (lf 878307492130979886) (lf 17180426288) (lf 819742003734659206)) (node (lf 1007679) (lf 9371864810638310735902) (lf 1007679) (lf 1007679)) (node (lf 141302345474265) (lf 123158993305676) (lf 141302345474265) (lf 141302345474265)) (node (lf 1157564759124213952) (lf 74771488702472) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 88255274378863047984037892) (lf 13423370312) (lf 1044953867785797712) (lf 88255274378863047984037892)) (node (lf 581699) (lf 138549740404776) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 137998105100300) (lf 16040911015) (lf 16040911015)) (node (lf 3244337) (lf 76971183226892) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134560903) (lf 3342711) (lf 140747421122580) (lf 10134560903)) (node (lf 90673421184014633310388236) (lf 8264925057125391384604) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12396716473473078755400) (lf 9371864819434403758126) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773452463) (lf 1044926383417786406) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745222795) (lf 1008893184392585246) (lf 140748494782500) (lf 11745222795)) (node (lf 64324987412517) (lf 7527046288075924013086) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056403) (lf 9298122883533751631926) (lf 2056403) (lf 2056403)) (node (lf 135805189939383) (lf 138004547862608) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 253979) (lf 900818892459933748) (lf 1108004263508508720) (lf 253979)) (node (lf 2056347) (lf 6641602578033813061672) (lf 2056347) (lf 2056347)) (node (lf 1892581) (lf 9372081014206750490710) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 1071931485487415304) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 1080981565829988419) (lf 140753863868496) (lf 30239724216359)) (node (lf 44535120453701) (lf 98967589650476) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461640) (lf 137998239399950) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260741) (lf 6051207674188580175886) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 140747018207246) (lf 1335429)) (node (lf 26940786663461) (lf 16913031292) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 8855355984270085161004) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792429645) (lf 140754333892628) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11476770955) (lf 774708756574732316) (lf 140747555078166) (lf 11476770955)) (node (lf 34637904994319) (lf 9371765730346996776988) (lf 34637904994319) (lf 34637904994319)) (node (lf 134154915823764) (lf 7896071253637961613364) (lf 134154915823764) (lf 134154915823764)) (node (lf 141303419363565) (lf 138005084799024) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1946329107) (lf 1008913530189774888) (lf 140748628820006) (lf 1946329107)) (node (lf 65424633258007) (lf 7896017198347805163550) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832738461) (lf 9371864829330008408128) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345131196) (lf 140754334679156) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10551960982613777399822) (lf 12215148598) (lf 130849266335812) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 7896026211044618059816) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 137997836648456) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 6051198665889813790732) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 8707836058382994440206) (lf 4630585349)) (node (lf 7046832169) (lf 8855148809891132719132) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 9372080991117006307372) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 140754333909014) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10537246853) (lf 900827138327379996) (lf 747687701318516772) (lf 10537246853)) (node (lf 26941189365801) (lf 8855401011470265925660) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798002144061571222) (lf 117659824472116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 130852286480452) (lf 2007157) (lf 2007157))) (node (node (lf 5838725143) (lf 1008900880973791267) (lf 1098969576328790054) (lf 5838725143)) (node (lf 532535) (lf 8265006123018195828766) (lf 532535) (lf 532535)) (node (lf 1826975) (lf 9298077857433082495048) (lf 1826975) (lf 1826975)) (node (lf 9408965512754617893054) (lf 6125057697579801018376) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 319523) (lf 12885450816) (lf 134148203872326) (lf 319523)) (node (lf 12819292335) (lf 8855355982071061905448) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 140754333794312) (lf 7047274567) (lf 7047274567)) (node (lf 3227943) (lf 747674509326467084) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1153011674492731412) (lf 1006706695)) (node (lf 11611234443) (lf 6715389547731715719196) (lf 11611234443) (lf 11611234443)) (node (lf 130856783528078) (lf 7527136368864564609070) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194347) (lf 1130537657895387172) (lf 16175194347) (lf 16175194347))) (node (node (lf 1215997190170861578) (lf 878297595452440606) (lf 1107975676205858852) (lf 1215997190170861578)) (node (lf 3557187603) (lf 7527028273677414498334) (lf 3557187603) (lf 3557187603)) (node (lf 778315) (lf 8855301946572114755638) (lf 778315) (lf 778315)) (node (lf 69826975260727) (lf 138004682096710) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 963870386419851398) (lf 918841538044854318) (lf 129749620408368) (lf 963870386419851398)) (node (lf 1548459) (lf 9298122870339612098590) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942040) (lf 9298239989218691383372) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3187075) (lf 140746615554056) (lf 3187075) (lf 3187075))) (node (node (lf 95119098552453) (lf 963882476215304259) (lf 1108004263508508752) (lf 95119098552453)) (node (lf 1728707) (lf 6715398563727063498796) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040712) (lf 1130531059214909452) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506491) (lf 140746884169740) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 738672806824542230) (lf 11208417415)) (node (lf 130303739125925) (lf 9371729701549977747484) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761491) (lf 9371909855430677545006) (lf 1761491) (lf 1761491)) (node (lf 1974385) (lf 1071947981182058534) (lf 1974385) (lf 1974385))) (node (node (lf 11745353871) (lf 10603749406) (lf 1071946878650286116) (lf 11745353871)) (node (lf 64324987297813) (lf 94568603549726) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956932425629850) (lf 9298167919530025418806) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144050110474928310) (lf 17181139024) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1269899) (lf 963869282075697204) (lf 1071986461069115440) (lf 1269899)) (node (lf 4362575917) (lf 8264916056523206393896) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 138553498501216) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 972852292208951304) (lf 3211529) (lf 3211529))) (node (node (lf 88859811084653856798556166) (lf 14362894422) (lf 9076861052532334362712) (lf 88859811084653856798556166)) (node (lf 48933703852103) (lf 7527091331768779194412) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080992019110232232) (lf 1130534357884059662) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3211591) (lf 738668407435853838) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1044913185855406094) (lf 1335431)) (node (lf 3288670247) (lf 1144052852273938499) (lf 3288670247) (lf 3288670247)) (node (lf 127557845983368) (lf 117659287601196) (lf 127557845983368) (lf 127557845983368)) (node (lf 139104396091627) (lf 137998776172566) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7453250302387237781643) (lf 783715955829489692) (lf 1062931982679834646) (lf 7453250302387237781643)) (node (lf 91276186993368266130636814) (lf 105563585773596) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 65426915254343) (lf 9298023803242437673012) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153054011731837160) (lf 17181925424) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12147925139) (lf 11274838056) (lf 1044926379994939430) (lf 12147925139)) (node (lf 135801968418967) (lf 9297969747952281223198) (lf 135801968418967) (lf 135801968418967)) (node (lf 8523620447) (lf 9298122889031309770816) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 639585918575034376) (lf 2089087) (lf 2089087))) (node (node (lf 12819095695) (lf 1144014369366499382) (lf 1062968266563715140) (lf 12819095695)) (node (lf 4362592303) (lf 8265006128515753967656) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 137997836746760) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 675616914483101708) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 1153052356020912142) (lf 2483200005)) (node (lf 128104447402149) (lf 6346436651858344083484) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344237589254090412032012) (lf 8264952088618760306734) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167116) (lf 137999715532836) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13758603405) (lf 963877533110681628) (lf 7969741127546529169444) (lf 13758603405)) (node (lf 62125695688745) (lf 8855446047466539712540) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777753) (lf 123157382692916) (lf 1777753) (lf 1777753)) (node (lf 1675403390463279156) (lf 138005219033156) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 84023517546408279781031942) (lf 13087637548) (lf 9076861025044543668262) (lf 84023517546408279781031942)) (node (lf 434217) (lf 7896107270340352737310) (lf 434217) (lf 434217)) (node (lf 12986944728738600517712) (lf 9372026963314640552008) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358904033) (lf 8560027915313891016712) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1368227) (lf 1144019866924638272) (lf 140751984590918) (lf 1368227)) (node (lf 17114325167) (lf 8855401018067335692328) (lf 17114325167) (lf 17114325167)) (node (lf 7449927719) (lf 1130493675819008012) (lf 7449927719) (lf 7449927719)) (node (lf 3391789) (lf 972854491231944716) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1543626759) (lf 3178869) (lf 140747420860436) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 94568469331996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843418185) (lf 105564793733166) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058031) (lf 137999849750566) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1171595) (lf 864777994370547742) (lf 972867685371641892) (lf 1171595)) (node (lf 12148170899) (lf 92369580261406) (lf 12148170899) (lf 12148170899)) (node (lf 1810635) (lf 109963377180726) (lf 1810635) (lf 1810635)) (node (lf 69826975031351) (lf 17181139014) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 188425) (lf 1080971124630487086) (lf 127550328799280) (lf 188425)) (node (lf 1564843) (lf 9298167906335885885470) (lf 1564843) (lf 1564843)) (node (lf 827427) (lf 8855446079352376918102) (lf 827427) (lf 827427)) (node (lf 3293443) (lf 1044909887320522760) (lf 3293443) (lf 3293443))) (node (node (lf 125906229502117) (lf 1080976073842098252) (lf 140753058463824) (lf 125906229502117)) (node (lf 11953940561512599404548) (lf 9297942734051098345516) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282160193960214593576) (lf 1130538755796418572) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3408193) (lf 1098955282677628940) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205152082650513412) (lf 3506557) (lf 8707601875600417259542) (lf 9740205152082650513412)) (node (lf 846771849111306380) (lf 7896017197248293535772) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134419) (lf 9371954891426951331886) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 10402431024) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1155209) (lf 1144001175226966046) (lf 8560262117887677497380) (lf 1155209)) (node (lf 134702859460757) (lf 6715398556030482104350) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510321693) (lf 139650191573046) (lf 6510321693) (lf 6510321693)) (node (lf 2072827) (lf 140754334449752) (lf 2072827) (lf 2072827))) (node (node (lf 10478164980977407000588) (lf 12080144436) (lf 140753863868464) (lf 10478164980977407000588)) (node (lf 4094074909) (lf 6715398561528040243240) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 139654083887216) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 140746615816200) (lf 3178765) (lf 3178765))) (node (node (lf 96218610196615) (lf 15033172003) (lf 9076870070726705397868) (lf 96218610196615)) (node (lf 48933166964745) (lf 9297978762848117375020) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 747682760227078164) (lf 16040960235) (lf 16040960235)) (node (lf 3391821) (lf 7969732108252646506510) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 9076536752677232869390) (lf 90119)) (node (lf 127005875364007) (lf 16107044931) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745221) (lf 8855301941074556616748) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224444023324234301610) (lf 137998641971220) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490004101) (lf 3473791) (lf 8707610882799672016918) (lf 13490004101)) (node (lf 1062952877763625100) (lf 9371756723147742019612) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443482329) (lf 9372080992216517935150) (lf 16443482329) (lf 16443482329)) (node (lf 62129722499121) (lf 16844980272) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10134659219) (lf 900812289282998307) (lf 1153049058962374692) (lf 10134659219)) (node (lf 1098977826827436180) (lf 8855220868584682405918) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305037) (lf 8855337980866691924032) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347548) (lf 1130538761970434152) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12684861589) (lf 1144021519816441908) (lf 129749620408388) (lf 12684861589)) (node (lf 12953559221) (lf 9297942731852075089960) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 738675560167014408) (lf 1990819) (lf 1990819)) (node (lf 3211535) (lf 1153049057083326472) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1044913185855422478) (lf 1335443)) (node (lf 57727112241161) (lf 6641539521041959993372) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 9298167914032467279916) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 1130531059885998102) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217805837) (lf 819740898585133084) (lf 972859988790345750) (lf 42334217805837)) (node (lf 131403384938639) (lf 9298059818845317169180) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151174) (lf 7896125296833490157620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1990771) (lf 118753161936923) (lf 1990771) (lf 1990771))) (node (node (lf 810733704834072708) (lf 864785697394393132) (lf 972868784883286054) (lf 810733704834072708)) (node (lf 1107989974220161190) (lf 8264961087021922041886) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321431) (lf 9298239982621621616704) (lf 15101321431) (lf 15101321431)) (node (lf 141304358953199) (lf 6124994647185017716744) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1843359) (lf 963875879145439267) (lf 140753326932036) (lf 1843359)) (node (lf 4228243487) (lf 8265042157312772997160) (lf 4228243487) (lf 4228243487)) (node (lf 15638241445) (lf 1130533257969762312) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 738667309266403340) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 8781325800401094754324) (lf 10000343173)) (node (lf 1044928033423917192) (lf 8264898035527627112476) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062970472097464460) (lf 7084369475098456277038) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007367613317292) (lf 1044925280483049499) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7527046286980775231620) (lf 10469531676) (lf 90164517273636) (lf 7527046286980775231620)) (node (lf 62126769446953) (lf 139648446742556) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101272279) (lf 9372026952319524274228) (lf 15101272279) (lf 15101272279)) (node (lf 16980549861) (lf 118757658394694) (lf 16980549861) (lf 16980549861))) (node (node (lf 118208171532423) (lf 819750800632234030) (lf 118753161936944) (lf 118208171532423)) (node (lf 1007677) (lf 8855355976573503766558) (lf 1007677) (lf 1007677)) (node (lf 1585320401323098192) (lf 9298122895628379537484) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304224555201) (lf 8560036922513145774088) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 29140078338053) (lf 1080973874818842696) (lf 1108015258624950342) (lf 29140078338053)) (node (lf 17248559293) (lf 9298167911833444024360) (lf 17248559293) (lf 17248559293)) (node (lf 16577798375) (lf 85221546950668) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 1044912086343778316) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3211639) (lf 1044916484390305812) (lf 4765048839)) (node (lf 59926403915789) (lf 7084333436405832597532) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271052884082760) (lf 8265060175009817395246) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140203773485231) (lf 91269867634726) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1433743) (lf 918841536971112478) (lf 972867685371658276) (lf 1433743)) (node (lf 8929043885775664726162) (lf 6715389548831227346974) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056415) (lf 8265105215404137693238) (lf 2056415) (lf 2056415)) (node (lf 140204310323415) (lf 127553751547984) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 729097) (lf 1144021519413788718) (lf 1044953867785797680) (lf 729097)) (node (lf 2056371) (lf 138549069316126) (lf 2056371) (lf 2056371)) (node (lf 942147) (lf 9372026971011221946454) (lf 942147) (lf 942147)) (node (lf 3457285) (lf 972852292208869384) (lf 3457285) (lf 3457285))) (node (node (lf 8412526037914533249156) (lf 1135019269370642508) (lf 1099009158747635792) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 7527082324569524437036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388457) (lf 137998239301646) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178821) (lf 1153051256375050252) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195219) (lf 78069889368078) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 1144046259834699888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933703852041) (lf 109962706092076) (lf 48933703852041) (lf 48933703852041)) (node (lf 68727060930637) (lf 1062934734143586324) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1138699) (lf 878288799225069596) (lf 972859988790083606) (lf 1138699)) (node (lf 61026184060971) (lf 8264961085922410414108) (lf 61026184060971) (lf 61026184060971)) (node (lf 134155184308434) (lf 100067638165556) (lf 134155184308434) (lf 134155184308434)) (node (lf 13577312605488242360368) (lf 129752774836272) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14161207443) (lf 918826688061136936) (lf 972868784883105830) (lf 14161207443)) (node (lf 3691307031) (lf 6715425577628246376478) (lf 3691307031) (lf 3691307031)) (node (lf 2072797) (lf 8855355995265201438784) (lf 2072797) (lf 2072797)) (node (lf 141304224719085) (lf 1130538762238869612) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10551816850382935736334) (lf 900827140072210486) (lf 118753162035268) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 8264952085320225423400) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 85221278351368) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 639588118269378572) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3490145) (lf 1062927584633421838) (lf 872488965)) (node (lf 2751766537) (lf 7526983236581629083676) (lf 2751766537) (lf 2751766537)) (node (lf 1679437) (lf 9372026947921477763116) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 1130534358420930582) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11610988683) (lf 878307490923020316) (lf 8707836062781040951318) (lf 11610988683)) (node (lf 1071961176664260750) (lf 9298077833243826683932) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164759) (lf 9298077846437966217268) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896691) (lf 138004279394372) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659603) (lf 918828887084392492) (lf 1044926379995037734) (lf 5838659603)) (node (lf 9076653868811560468630) (lf 9371765731446508404766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587351) (lf 9372081002112122585152) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106302) (lf 7969669054559328321544) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1843393) (lf 1080971125838446656) (lf 127550328799302) (lf 1843393)) (node (lf 12953575599) (lf 9371846801737359360040) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 1130537656016338952) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 8560027917512914272268) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 738671708118220820) (lf 11074183301)) (node (lf 1400875) (lf 9371702679952213475356) (lf 1400875) (lf 1400875)) (node (lf 15973728458) (lf 100067235512366) (lf 15973728458) (lf 15973728458)) (node (lf 69826438291503) (lf 1062939682415673380) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961448981879698046982) (lf 1144000075715338268) (lf 1044925280483147812) (lf 9961448981879698046982)) (node (lf 11216124835161333661736) (lf 6641584558137745408030) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123159866687688) (lf 7527136373262611120182) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135041812513980596) (lf 129752774836294) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963857191810515078) (lf 900815587818102830) (lf 5369282608) (lf 963857191810515078)) (node (lf 94905178124558540946620442) (lf 8265105202209998159902) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305049) (lf 9298167931624653324364) (lf 15101305049) (lf 15101305049)) (node (lf 1157564758318907584) (lf 74772159791112) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 88255274414891845003001860) (lf 1135017070347386952) (lf 1062968266563715152) (lf 88255274414891845003001860)) (node (lf 614467) (lf 139649252048936) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 85221547048972) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 972854491232124940) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 9076861015148939018260) (lf 11208302727)) (node (lf 90673421238059478307651596) (lf 8855220867485170778140) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 8855401021365870575662) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 1130531060959739942) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911367) (lf 1080950779504255006) (lf 972867685371740196) (lf 96217938911367)) (node (lf 3557072917) (lf 7895981169550786134046) (lf 3557072917) (lf 3557072917)) (node (lf 1728667) (lf 9371909859828724056118) (lf 1728667) (lf 1728667)) (node (lf 1144050111280365782) (lf 138004682096720) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1286299) (lf 918833285130780707) (lf 140751984590896) (lf 1286299)) (node (lf 9224227824150015983770) (lf 7379472340983537303592) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925349) (lf 131956428636256) (lf 1925349) (lf 1925349)) (node (lf 3358983) (lf 1098953083654291464) (lf 3358983) (lf 3358983))) (node (node (lf 56628003266567) (lf 1080981571400237142) (lf 140753998102608) (lf 56628003266567)) (node (lf 48933166964805) (lf 9297969755648862617644) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080992019110461608) (lf 1130531059349127182) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293509) (lf 675618013994729486) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 78070023749646) (lf 1597573)) (node (lf 2751782949) (lf 17046986878) (lf 2751782949) (lf 2751782949)) (node (lf 15571026121) (lf 112161729380396) (lf 15571026121) (lf 15571026121)) (node (lf 59930162339885) (lf 1130494776001740822) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 11476787339) (lf 774704902311346204) (lf 82468070260758) (lf 11476787339)) (node (lf 61026184060943) (lf 7527136358968959959068) (lf 61026184060943) (lf 61026184060943)) (node (lf 134155184259220) (lf 8265006135112823734324) (lf 134155184259220) (lf 134155184259220)) (node (lf 141303419363561) (lf 135250333057072) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3557007381) (lf 1080956280485314600) (lf 91264163282982) (lf 3557007381)) (node (lf 65424633159703) (lf 8264952079822667284510) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353181) (lf 8265105220901695832128) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 140754334695542) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10671546511) (lf 12214362166) (lf 134148203872324) (lf 10671546511)) (node (lf 16980091053) (lf 100066832859176) (lf 16980091053) (lf 16980091053)) (node (lf 7852630117) (lf 85221278531592) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 666609715228344332) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3195235) (lf 1153040261392826382) (lf 1409392645)) (node (lf 57727649128457) (lf 86871887822876) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162573) (lf 7084360467899201519662) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 747687708499165220) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988677) (lf 918820090991370268) (lf 747687702660694052) (lf 11610988677)) (node (lf 35737416622125) (lf 117658213859356) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108004270019068054) (lf 9298122882434240004148) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727329415221) (lf 138004682096708) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5838921751) (lf 1080971124496269356) (lf 140748629082150) (lf 5838921751)) (node (lf 450601) (lf 8855301933377975222302) (lf 450601) (lf 450601)) (node (lf 17114587295) (lf 117661166649416) (lf 17114587295) (lf 17114587295)) (node (lf 141304359002353) (lf 738665108900970504) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 352291) (lf 1135012670153392192) (lf 17180524614) (lf 352291)) (node (lf 12819292319) (lf 112161460944936) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 1130481581190922252) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 76970377740300) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543577607) (lf 3408241) (lf 747678906567671828) (lf 1543577607)) (node (lf 15772000427) (lf 7084324429206577840156) (lf 15772000427) (lf 15772000427)) (node (lf 15973728398) (lf 7896071250339426730030) (lf 15973728398) (lf 15973728398)) (node (lf 132507192090799) (lf 140748495478820) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1215997190170861574) (lf 810734797835231262) (lf 140748494602276) (lf 1215997190170861574)) (node (lf 7717953587) (lf 7895963155152276619294) (lf 7717953587) (lf 7717953587)) (node (lf 104576584825608356753915930) (lf 105565330604086) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 65428660084791) (lf 138005084799046) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1543675913) (lf 963877534318641198) (lf 135247849635888) (lf 1543675913)) (node (lf 1548443) (lf 9371909846634584522782) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 138552156323916) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 74771488866312) (lf 3195139) (lf 3195139))) (node (node (lf 99517145063557) (lf 963882483530252364) (lf 140751984590928) (lf 99517145063557)) (node (lf 11953832472922519257092) (lf 7895990184446622285868) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807456308923179341512744) (lf 1062934733606715404) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522875) (lf 972854491232206860) (lf 3522875) (lf 3522875)))) (node (node (node (lf 747680011046158471) (lf 3391869) (lf 738672806958759958) (lf 747680011046158471)) (node (lf 130303739125901) (lf 7084360458003596869660) (lf 130303739125901) (lf 130303739125901)) (node (lf 1990867) (lf 8855446057362144362542) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 1130534359494672422) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9597722761) (lf 13087522846) (lf 1098968476817162276) (lf 9597722761)) (node (lf 99517816152213) (lf 9297933719155262193694) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810525) (lf 9371954895824997842998) (lf 1810525) (lf 1810525)) (node (lf 9372058511608756486326) (lf 17181925456) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1286173) (lf 1008905283517022260) (lf 1108015258624950320) (lf 1286173)) (node (lf 4362575901) (lf 8855211866882985787432) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 139653010145376) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 1044909887320621064) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120682653817520134) (lf 1135024762163740739) (lf 8781713156148537688168) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 7896026213243641315372) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992018976014504) (lf 140754333843470) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3227975) (lf 738668408778031118) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1062927584633323534) (lf 1597575)) (node (lf 26940786663433) (lf 1144052856904466556) (lf 26940786663433) (lf 26940786663433)) (node (lf 127557845983368) (lf 9298122878036193493036) (lf 127557845983368) (lf 127557845983368)) (node (lf 132507057873101) (lf 85222218055702) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1155085) (lf 783712101566103580) (lf 140747555242006) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 9298023790048298139676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106488855) (lf 9371810779537410097204) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507124990184) (lf 10402447428) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 99516339626117) (lf 13087604776) (lf 1062940778772856870) (lf 99516339626117)) (node (lf 105015642742935) (lf 9371756724247253647390) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338079) (lf 9371909865326282195008) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902529118) (lf 5534689829625983565832) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140077751713934) (lf 1144021519950659638) (lf 1071975465952673860) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 8855301938875533361192) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 1130522262853320712) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 675616914617319436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 675621311187435540) (lf 4630683653)) (node (lf 128104447402121) (lf 6715371533333206204444) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 8855247898978539700270) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167084) (lf 90170355908644) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13758734477) (lf 1008892084880957468) (lf 8560036937906308562980) (lf 13758734477)) (node (lf 62126769446959) (lf 123155772080156) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510288983) (lf 9298167918430513791028) (lf 6510288983) (lf 6510288983)) (node (lf 1675407238955302964) (lf 17181139012) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 100615985488019) (lf 1135001675037114412) (lf 1153051258119880742) (lf 100615985488019)) (node (lf 532521) (lf 8855337962174994251806) (lf 532521) (lf 532521)) (node (lf 12986944728738600517712) (lf 138551887888456) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358904001) (lf 747672308155727880) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1400995) (lf 1144021520621748288) (lf 1062977062656868422) (lf 1400995)) (node (lf 17114325151) (lf 117659019165736) (lf 17114325151) (lf 17114325151)) (node (lf 7986798663) (lf 747682759690207244) (lf 7986798663) (lf 7986798663)) (node (lf 3457325) (lf 140746883989516) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617368583) (lf 3195253) (lf 81368558632980) (lf 2617368583)) (node (lf 1417261) (lf 9297933718055750565916) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 9298023799943902789678) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 91269867536422) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745222791) (lf 878307491057238046) (lf 1044925280483311652) (lf 11745222791)) (node (lf 16308936883) (lf 9297915704756752678942) (lf 16308936883) (lf 16308936883)) (node (lf 2056413) (lf 7896125297933001785398) (lf 2056413) (lf 2056413)) (node (lf 13798700558169410289718) (lf 17180876870) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5972877321) (lf 11678277678) (lf 129749620490288) (lf 5972877321)) (node (lf 1564827) (lf 9371954882630858309662) (lf 1564827) (lf 1564827)) (node (lf 876647) (lf 123159664394326) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 1062924286098440200) (lf 3326211) (lf 3326211))) (node (node (lf 125905692565637) (lf 13690830883) (lf 1071986461069115472) (lf 125905692565637)) (node (lf 56630687883271) (lf 9371729710346070769708) (lf 56630687883271) (lf 56630687883271)) (node (lf 132506789404873) (lf 738675560569667598) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473729) (lf 140746884251660) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11342520455) (lf 3539325) (lf 1153011674626949142) (lf 11342520455)) (node (lf 1062952877763674276) (lf 8264952078723155656732) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309182611) (lf 131953073193006) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913457) (lf 16844881968) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9530605704) (lf 1144021518340046878) (lf 8707836070477622345764) (lf 9530605704)) (node (lf 134702322458773) (lf 7084333437505344225310) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369933) (lf 9372080996614564446262) (lf 8389369933) (lf 8389369933)) (node (lf 2089211) (lf 1062977065811017832) (lf 2089211) (lf 2089211))) (node (node (lf 10478164998020038606868) (lf 1135006073083625524) (lf 140753998102576) (lf 10478164998020038606868)) (node (lf 8389107765) (lf 7379481348182792060968) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 139654889193596) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 8560262102494514708488) (lf 3195149) (lf 3195149))) (node (node (lf 127005338443943) (lf 15033720928) (lf 9076897092324469669996) (lf 127005338443943)) (node (lf 57729259986953) (lf 9371765739143089799212) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 85222083657748) (lf 15906726091) (lf 15906726091)) (node (lf 3457357) (lf 8560027918612425900046) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p36449 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e4c5bf92f5076a0d8c15443d9a1b600ec2e483cd0be6168c879843907b21fac434878121960994055809126af03ec7fd52c78fd221cc03393568f634b1c3d8536f86aa0aa299dd33b21e94db618986de8abb15742ab830f03ed0c86245832121b54dae99c933125b54da62128454a5b706d496d53678bf6186a9b2c57b0afa00aa998d3310ff14d8e2a98418a6c316fc96a535f8a5a13d29aac3cb07b54d462dd92d4a67f4d449aa933e8643167487b431b86360c841b7535d8aae4b0a99fd0e50aae4cfa9a8d35526a14d6e0de820ea6b31b7c432c85d10e221929abc7f525ad4d5611990caa6a706d402c92db8b824b6a9a8d0e500b60f3499e807d0eea21cc3f49340a69f0f2c01a83daa69b1e443cd534b84b60dba9a4c03526454d1e0da85c1062e07da9a2c1b50b8607da9a1c5bf25854d061ed90daa67f4b0c99ec03521b54cee34b90faa6730f342df849d07cd4cde23a84baa66b154c267531b90e64c6a999c15d20f14cc641287b6a65f139422052eda5da1f9a972c5cb0e4e4b94996c57f0ce54cae2ec9329a5aa4c9e95b883ea64b0a4c0fa5323879616741ed53218ef61f643fd92d4a63f059c87744b98e4e43ea0c3c1870c850f8e1e683e2896f12dc27184b8a63b11d425a531b8fd20f6a983c317260d4c662df84a507cd066e0cd92f2a62f20943bc432d80da0232195c32b06b60cb298ac5a50be54c1e0da9306a62706d414881f52623033c987c7b5261b21a43c4530b802600440a653098022053a983c5b700c607da185c1d7024a0c1e1858353060d4c160b686fb0a3a0eac390920d03254c0e29684b0a60314cc32f872ca4bb0ef492e4c9da60232741c18be2a6030de41b9837517dd055626f84d907721cc20a8c1550036054219cc33925f94bfe1cf851f25314bf619f8c9a8c8f10942284643820e049a2b7c6470ade190a43dc87b0f7f216c3df52fb8b6a176297cc7f325ad4bde35786cea5eb0ed419252f3820e053a978c56d0ade19ca90cc2a10df64862423c7d9108d4bbe17d8126a5db21c43f992d4839b06cc01c826703994bae0918304a5d317f432246f58dfe1bf43a646f38de615e437a4677a2be458433b915c90ef0d3c43b8874a5cf06f4108c5cf0421222e1d792688faf222c1a787e50fad4b962e587270de14b8e37886ef064612ca970c4770d65217e439885ea5bf06fc12a802aa5bb1c9c33952c380b64b0a96dc31103ed4b6600e858aa5af170c96ac3cd07c94b4e1e6806707cd1eae3d5886390a6218a968c2db06dd4b3e0de85cd0b154b363f18772a59714a422847a780fa1e9c43987748f9b21a43e652c98fc620fa404c82510114b1e43887c8a58b4adc40152c3879a0f9403e87f310e21dca960c41107ee366295fc2530551384e1778e12a57b17142f7487791061f423b1c8770ec64aee4148540a5730f2c1ec43e1879a0f8295bc8710fe54ad627084f308854ace1888b92a56306cc0e647078df21c1a957c3cb0b26100c1ec52ada4b21ea2955c593080e1762954c6cb0e2d4a9e29b83bf0e654a6694c8540a54b143422152a38dfe14bc3758730a54305b41d18133032549fe1ce927ea53f1b1c360858aa53b0e0c30c870aa537150c94cc3c3105e20c43f0485789fe183c42b529787661cca94ac4ab25271d943ce47198a261c62948c6fd0e2e1c6435785a90b151d6600787590ead4a3e2a1872310df2204413478d90de1e32946c3bd0e694a2e2d3823d0be14a262ca81cca50f16942f748178012000440b528585c60dba941c50d08894a0616d8326a4ff0de41e147358dfe1cd26fac50d09e9214643888509be737d46f984f4a4fb1ebc42047ef904a1fba3d7c8730f4d1d863b087ae813b05d404e48178b26176492283da8f33205c3cc527b8a0e49e62128442a4ef07540155265a4ca1e6293ac649055d1dc63cc8771104e150a939c5ab0c8149c637f82110b9a173c39a526f8b9e083a936c1bd04210436086814ca4d7041c0a6526984a60aba933c0f5055d499644188268237048408d802aa4c715fc36752618a1a124292fd24d0a85497637f85330ce21cca92dc7eb24b321a43c052578e76355a426c86910994956284839324a71bf438c525190e61fa2408c8831021493e3c888288f7b21e43de524da42620a240bc88310e9205641888168ecb1d9440a524b8fde20943d652498a26111a923c3892465206e3f4887310351cbe37f872ea48b1fa44398840a48717f431f524184a60aaa91fc5c70bd917de24284f48beb17d42b685f6a47b1dac43e4859813e182491947698ed22162912c381244948ee4408874a47311e40155237865e0d8c1595235837e07041b7523384a60a0a918c6fd072e18ec38d521b8df2486a917c7dd0f2321e43c8522d83a60e3c13e522b87a60f5427a522982261ad424952278c2209ba912c5030c221c2a911c2db2443094c1c7836ea43f05ac281817ea43b484c3ee521b8a061c2241ac7a50fc721c43d8476d8eda1f8a3aac755106a15aa90cc723110e1f1642d87c48f87220c3e15217820e00aa90ac4750925215e346870b10ae484e43c8876a4231f6c907c8830f31483644487a190621e82440c8831101482e04f8282a4130e3c13f52078786481644088830fb51dae3b58794a40705ac27e837702fd151e0b6851f073e064a2a2c54709a21512900c42b089d) (ReplayFast.packedGroup 6 0x7e20f8c1b503e10f9e1e683e683eb06d40fa41f3836a07ca392c6fb0e491c8637d87208e3f1bec38f47e58df24892384c6f90e110fa61e683e88e171be438547238df61c8a3d1c7e50f451e5e3f287968f9f20c43e74801906220ba3ecc83110011d7e3ec875e8ef71f643bd475d904a1d723fcc8250ff11e0e41287828087216c02147ff90b61ffa3b7c8790edd1d6e43c875a8ffb21e43fe47d391061f4a034c88300d1203e429886a900f21a4403447390e611ca3bfc8730efd1d9e438876685b321c416c475390e21d4a2b5c83d0ad5203641d856a8fab20e42b544d79046135a3e9c81d09ad1f3e41084d68edf207c26b4473901e11ca3b3c80d08e50d3e3ea834e8eb71f4c1a742d98f9e0b62034c76f00d1010e3b38042801f1d6c00747538ea6003a3aec75d001d1d7e3af800e8aff15fc31f529780c24d42947c06726894a2e38092e0839b166c0e6526f8dfe4c02918c06725ad1c6637e8718a4471bfc94b521b8b924a2a088c17302211ace38086b284bb06fc12e472d8dfe1cb2398c6ff0e611cce37f8732841b06f4106420b837a082a0c5c16f031507a60dd81e883cf06ec0f341e38376078a0f2c1bb03c908260de82088c0f1c0c30347178dfa1c5a38ac6fd0e291c4e37e871285cf0704173419f82e2067a38dc6fd0e3543e61c2921aa1eb01d493746a78a661a9a877c3b92545439637f92a6a1b7144c91850cb80c2019c7f9484786c60d74193420f908e4394107806126ad42ee015857b041941e623a84b0830f0bf40c342fb8f0a1f9a06cc0d900550a1e17d836e85030a041aa8286a09f137422a47e98122034a3cac5fd0c790c861da9222841f083c8728795041e0c8411287e921ca16d499543218642083c872879587e2436a1edc795069e20c43ea4321a1760f6c19043e581f6114a190d04f21ca0c84877816120f2041c87c87f9104a2114865928f041d0c86865904f0642083c1f290e487b7432c3f4820f046a0f6a3f4d0f5041d0f6e10790e5079a4bec42088730fd2436c01f83da8f731f643dc45f9846a17e2947c5b5046a4a3a87cc84700de083c1fd85b5079a0f9c99c849b21f20c8c0a943e58b6a0f3411a83e4a677109422250f38b9643ca992c5fd240149be0de832324dd4c7e99385d6a63713ac25d52ab884a113a947d2ab21b53fee1e68ffaa1f74cb437750f78796164c98d41f7836a07da1f2c3e525f543d62c990da908f211c86550f38e4e1bba108c075037a0c8c10850f18b6a4b527fdc49f07cd3cee0da93248fe7164c2d8867f0bad0f9641f88710fe60f92423d0e5041e3cec1ff8847046e174420d8baa90ab17fc27a4847841e17441264779908a20943bc807c906f491497d47578ef6211c2eb46a78ce24a322fcc6850bad120e24184f48973143424944998a3a4a3a107d0e509321d5c79d806f2176170c036907900a60f3487890cb043a4dac3dc87d90ff6083c2e39340841f432c86d84990eae3cec03790bb00da41e487285c300a60f3410e936b0f721f643fd93410932014c87287571e7601b483c806f217608749b587b90fb221543fd806b1ff60a442e190f1041e168c87985f921ea12e42b883cd26e21bba2fcc5fb0cf61942107c4990eae3cec02990e500da41e403790bb043a4dac3dc87d910aa1ecc439883700d63fec14885c3036a007400f83cd041e0fac87885ed0bf21a9c35790f70b3a15ac87d86970d324c7a2fcc6750b1617e4328933a909721cc42547578eae43929c4c42509e9115e11f808c88a7114c2728456a70f06340a7478590e21e129c2c2650b3210e49b347b18f620b2a24cc49921c94e0e023808ca703194499ec7b90fb221523c4c197029d126624c87571e7642ec865821d0b86019c0da93811ff60a440fa87b510d21e24069809126794e063ab80fb1e754dc624d83e8a68343e425283e89f5714cc91547578eae083a24cc20f07d643c424c93410b4a168c86d90f721e60fcc79d823f065a011c022904f060e3eac1798439089232b224cd07921e2083c1f5815d1e7608fc24c5341a1e2172410783eb268217ca3e8c8830fa20d3a9a0c23f1e761d5e1f990da88931434224420f841e1d5c878533d81fa3eaa98fd0f50bf643ca97cc5290aa91e0635786ee8eaf4be403690790eae01bc036841500fe42ec83c830f0f014be68728f3b25f24c7a999c49f26e11e2e3ec878aa5f3014c999807521764cf41e68163209e4be443887e726814dfe2d185fd0d2619029a0c32126814df62ab92d4a6e30f3411185c326e24dae187934489b74c3c0694499811a011c0ac904e892b125426d8498a67f02449be531380ce4daa3abc16121dd0f661c4827c841f4cfc79d90f121ca4c4c1ec841521de058483c80fd1f5603ec8658ffb0eae024403081bd0b92083c1068323051243e49bed37926710f660468047008a413c7d5815920f203ec8658ffb07b21d5e85d821d0ead0f662e483d90b1a17ca989c23f21764c4c8655371a6620f9a989c213262641e407e93711f554c4e2e18067079a0c3c9a287b901fa03ec3ec8fab1ff61fec0489313026a0f9a9bdd2d526f3034c9bbd30d0fed4dd62e385eea6e713ac27284b0a6e34d5c3abc5c300ce06d41e68291012207d498987b30f72063443987d90eae1fec1f3849b25e6053c8278101006e003a3c0d0bb01f6432c7fd821d0522)) (q (ReplayFast.packedGroup 6 0x128e0bc84a320e205849d990bc8947128c03083cd02f2208c0da85c324621fd43fd87b9272203f49c68133025607e414880cb1f4a1d6401d90c6a72348c43fb930d00c241cc14880d3012249c607e8f9a894705e483b882309464e449d144a384264ec493893ab02c2128c9d9d33521894ec683b90b921920a4402e8213061e07c43da930d01a6024466dc0fd1f512cf65918b3d0266336a591c137026a2c8a9d7c1f726620f9a9d1d3a327262e9409a8ad2a7472e9409b8b92a72714d49c7c3b7033d441e14881f4a0a305640b090509047208c9c7820ea0ff05647f44823a55205e4107882300de21cc11f938327464cd49c98159209921ce439820e89b7170c14884da9047083c954907f07da42dc95493351046435a007c00f01a5208e10e8822a0ff4cd48764823a66a05e483f805d21da170c41187b70ff20fa486b8135220d4eb6048932785224a22938c06120e249c4839507ba0f641cc2da868925aa4c9c2ed53ab861e44129d4c6970bd94e9e2e38780a74b155c95c53a3a0ee0fb483a400fa61a003a9d0c491273f13ac221539d8076391c2da92eca72b3e6c83d907720ea16d4030803b25da391a2eec8070fd5176e2ee85570bb54dc643c8466a46f14dc0cf504988520272804ce431c8a13d214ac3b5246d05e6107806d052a004c0168045008e05e49ca814f031a4dc482493991fd205947fe93352011432e8658ff3220a48c42e187f70ff6201c3dc8467057a07e29ccc061271a4e6487a85c9041a0a2406b8787261a49443fb92d50aae16fc8708fb1273710d495c539980c23e8c85b9385012203449cbc787261a49443fb937da6fa4ae2824d371052a004c036814f031a054c9ca8179008a00b41078ff91f524364048843520921724106828907ae1f9c3c280d4a0930c349c88ff91f52432482490b8a72b083c4419335041e43b49c9c3ed21c54e4685c821d21914126048805f052241229c7cff907da3fda0bcc20f052a0114439802d02f23ffc7c68ff7086a391c725c7eb100e119c3448ff482f34dc403682950026054c186814f031a083c0228873008e00b4229885b0a6a069c3238e4b21ea173410682890cc64e2c951806102f2035c2da930d0fee4b529c5cba71746117c5d44e4b9c964e2c030938d1f4642dc85f80911c8e0bec068538d80c248c43fb930d01a2035c04882911f494e2e87490b904424322725ce4b174644149c2cfa3086a42da9b8c08505294b5e922929ca5934b2494e487390e64b5a9a8d29d0b2600fc9a0c841263349449aa530fa41e064a971c42d08a94b8602f82910b6e07d2404c46b1012211294ec5930bad489e2da868925aa4b14235510780be0a440fa930f01ad440e34486812205441691890c3a6624a3a824c0cf261e07c2725cff91f52024485c90c90522017c97180d3020e4c340a987b5061a07c2723c435255d22c619a8c8c90e70fdc1f690de852b01b4046806d220e0a5411f80fd11624c6422985c52602216c109820f25c6133c86585390a92069c2288151029e0f4c215830d004e21cc33a85e708d6162c40184970fc64adc357928f25aa16fc86148b1a602216c458810725e6066c0b881990342114432183d309e210b4015923505fa123a458c21325c641240b284a3a1963ff4866929d21790f86030929c86e3489c918429580da09140de92e107c201b41078213220e03f4229824510b64d449a0937102f30f3409490cf1ffe391c72591051f5e414c03085bf012200dc96a87f70ff64c3406980d1051a0a540c6814f02021d7c0dc89c30946064c3cd875b06e205e40c588b0a6e34dac344933521ad4dae2da85db107e210c95b880725aa119c0308f8d26af10d47fb5351a1d2413443c8fa9006e4d14233880524a24abc86c5345886a4362999c0370eb10f86883821300da09140de92e108a6083c99983e126830c8c10886710de50f869a083e121fa059482943e18b6a1a242ed883f256e4b541f080611ffa12748035341a19a05948255333a1ce0594826510780da4aa48839319a5e6069c267510780da441c11f820f2552084c07e92e307da133c2a990e2a603138c2758450a5df0ed419352e3a1923fe485c904d1f5206d4148805f006e02440698787261a1ed40f881f5061a15840a981010eb14b86083819b08a20f4c216802aa20f4aa410792e107ee133c2a99106a5c3083c96bd0e908064362954c883041d4a9e34985eca547432411a90e8815b02b40155049a196412c7f49049253b48c42e18291244d4a26069930f03e949c691885c305220874913c7fb0f7207d2912d225219e087485f5225844a08d485a50fb8b9a0832441c88321ce0fb486e488388020fd486c485b89b2216a26dc4db03f121e6864868921d121ce2f684cf0b4a141424b48718a52191a435c30d02a121a62fd938090b7137422848578b9e4b8a429c6f910ad17e62c785f8907b172c87d483b80ce4cca41cc1bd24e120c61c19226905f19ec9c2455d80c61572412c3cd2631208e033936a86730f0419c410982124bba410c1b32511207e37c929c903b1bf4954417f82d605fa0c7c16d031d06560b681948e1b1be438641cb8366072a0e8c1b303a107260d981c8839f06cc0e7418182d606020c1c16b030505ee0b5817a82fb05ac0be43d787960f5a1eec3cb07b9064e0b68192832305b40c841f9836a) (q (ReplayFast.packedGroup 6 0xf847f4c0fb20753ec63d788410bad3ebe23a935e9f4f469402085a123ea45dc07d80fd2076478c7f2840104c210d4048925a9f471fc43b081ce9f371a248f14f958b8a4ea27c6c5c90b4e392e9ad820d03ce0c840f24de186ba0a0a59ec52d26d1270e3d781ce90d701049aa48378b6e4132407c5b7044e07d2404c5c300ce0a4c1b847ed8b2620dc72347e9a4f2109426c844e854f0a9c388c5cd24d917de08380d925e5120e15390fa85f74b5c723419b876e0ca20c3c489090505e60328ffa81af06340d840d581aa035c7f6817902c23ff20bcc0d502f23fdc20a8fff041e0fac0cd40d781aa3fe46f08ddf10d601bc0bc83eb041e414c87a80fd200e3e342df82fb1ffa127438885c9041a4d6c7fb830d076a0c6401d80870fd240140b28fe901ae061c2fb47e98d524c8c36f880f0fd91c4606a886b20a643d48038ff9041e05e417d8ffd093a3fd47ff8235177d0bee1f584151ffe3fdc0cdc0fd1f1a10d47258e4681ab21ac404823f00de03f42e4820d051205e420a83eb041e1c4403080d503360bec7d68091086a00ec4e142fb80de08fc2e4820d051203f40cd8f9b00c2024401d80d3167a4c3424f87f707c5066e0308fa30fd24ddc1f140d58e220184107886b101208fc03780fd0b9208341448179082a0fac87a80d51f5a440404885bf26f50356030819b05f64bcc0c680d527324c3401d87f726723ec217dc2fb02ca3e5217dc06105f5066e0308fa7267e438206bc06f037a011c083819b25e605c40d082af0c860d541b58259060600ac1e980d68e2321ac404817921b208fc03780fd1f5200ec107843501221724106828907d6114c15190c9273a43ac34985fd0e2241dc02e90be8e23168c11f806f01fa3ea486c8e451c861724106935b076a0fac107831906de00ec21a83d70fd643b492c87110156097c31f4fa3a1ba127c83a480990120184107817907d63e8c86f90cb254603f47d74ff384ee18047f950cb841e05e41f5886b00de20247d190cf21be018488185cd21954bb61d683c8a54700ec21a9270a52f15043b78828a4e3119c402880324a24adc9be50cb811603f41068faf05120bee048803b05f542fe04882fb886a0bea7d1c0610b6a4b5495b883f1f46432a85ec061252e0a5c9bc4fa38d123e8a85cc6890cfa434a66dc2db06012ef62e7820c901305e41f5820f101212f486c8cdb01fa3ea472384350fd6201c9b8487985c64a2a404c17907d6083c87490e710f24a8c2ed884321da201c233808b01fa20247d4843721d61a5422948098bb62ef44044f9b82c23e6a3f4d0751f4e01743f445f785460dba246c25b0b15035e24685f681ab035c00380d4a16f13a42798450a0e30a5c32850558b6a164c995504b8aee18f2801c535033d40063028ff3812a09727d1c2350bb5336e874841521cd21ae4358ff3041e05e48298ff91fea0fac7d18ff724621fdc4038467086a336a7d1c6890d0e1a047ff9001272a400a66dc0fd1f1921ae0bc83eb041e336c030886b216a412c85e8415217e16d47d192d4a097083c43590b519b601840bc83eb209641c424f83e31f471fd43fb877f261a201c07e90b71f464e14048803b08ce02ac15c80d2a0970fac03680fd1f46018485b9385007641541eb856325d921ae66d806102f20fac91887fb0f72170c825829103f21fdc98680d70266336c030817907d648c43fd87b90b86412c14887f7261a034c048886b24e141ce07e8fa4a097336c0bc83eb209641cc86380fd24621fd40da8061079a4e347d28091007604ac3ac504ba4621fd40da8061079a01b407e938d1f4a063404892f3029e412c080933290d721ac06b4cdb99b642e29cec599012200ec132925b8156496c95c5327897e358a5dec4bf1779336e107817921b243241f58cdb0522017c048803b086a034c3c3878524a21dfc40192b90156119c2ab82c3264d4e5e29c81b090d7063443581f8a72b17142d186930bdd4e4621992aea70f1774233536b8b4a4dd29abc50d266b1094220531f87720dba964c5090e2543f642d92f8a0ff1e4490150558796024482a507b8fa61e3a82ac43520aa1f9c1eb50558f0a1d4c0688101270d414e0458178a0a31414248504da5c21a249644907a5aa19f498f48238a0e1102251c425254905e610781791046128c03789071fda4134046804720fd4136109823f1ffe3fd434485db1082494407e8f8d1c8e3fda483c20f02f2208c251806f120e08fc046802d008a17241068289167a011c828933520990bee06982fb07ad41360ac9054967b41dc83a8f9b00c2024421a89c3a72e034a483c4a300de208c0bc820f167a017483d808d005a011402389072746270c11a815920a5270e86790c7273a3e92483c05d21d243647d4904d0796391c21a809102061f9c3f587850ea649644e18907015604d406782b5219141ee10781791046128c59e805d042641ec86580fd21fa133c0d38d37026a2d0287ec16121fa1a249b55345823a0442865d0cf0b6a03f496a8fa50fea494472390c68bb316442ec507ba1d221e483d4e478076391a83dc21301fa3ea49a28467100e210c2ed4d038d5e43ca59ec06f167a02340229394967b41dc030821320f5128e2518ff51ff23fcc0bc8fed1046083c91887f7100e4e449d180fd1f1a4d5c8658467061a04dc1638b3d034a340a9c8c2132755) (ReplayFast.packedGroup 6 0x82a90bc8810e4547fe1708479022147f63a1913ca3f316ac0f351f5870a140c304870aa3c7074c18151c788ea12ca8d2c6b5060945de039802aa27b18c4929510990fa200429e510381ce222a880c6110fca21ec13550df87561c84859d20d0329421608b817ea0ef0d8c13f506f86ba09fa21fc4d5087d414e24084f4a0771b743904fe585da09c240ac81511111f663ec887c9f1309f4793c2570c793c3e09486d10651078e0fd82a880c7169c0f1405780ae018c03380651e4d018e02b8f4300c63caa02bc05700b2016c8424f0d8b423e6a0cbc5a7009207920c4c2291f3505e62d2855c821701c490b40a982f23e2499f80a9238e05e47c491e307f2414c86f807c815347f405491c702f23e248f183f908961134829903b032e437c7878f0d0eea1dcc92887af256e48c496a913d0aae06f4039823d22ee44247cd80332562073c7f2825f05de024c837804b234a4ae421780c7031248ac27a810b005541d62e181f48f4f1e9c7cd505382f24de47c4503b82f23e249bc91c702f23e2499f81791f1247e41ff85b5264240ea153c073054d40ee86f937090d700cc3d3939a8abb171434b85ee832f05e47c4819720a6471a0cbd1c702f23e240cb906f006247f40548483227a170c86f92c2832f47f42ae80a9090644f443581070b8605e47c4805921be02a40cb878924d63fee24d830d275d21ae8fe80a9090644f485990df27551576054807120ed120e0398482815344042ae907502f23e2481d8055234a00d403e87750efe440c0bb81851fca0244054843523c5157683a81791f1240ec02a91a5006a01f43ba92512206157402793388abb41d40bc8f89207601548d2803500fa1dd492891030aba21ac884935505fe16748ff455da0ea05e47c4903b00aa469401a807d0ee61f8c3ba925122063fec89e8643216615749aa51019ff644f40bc82231f11072617781c89ff705e47c491770466440488480332076015499587750f5e167c8ff816702c63fec8fa486b8b4221aa880c1791f124ddc8fc8f0f1e1a08f483b90bf009e44029ccc04f0b5a0bfc0f35377a6ee05e47c4903b00aa45dc11b939923494e6e2ca8f9aa73300d49cac593263301f498c8774a71b198c10653858f9a0b2a3abc5b507fe00cc2ca8756a6fb09741b7537b8c0a097283bd07721653ec62ca85b10cfe3ec47cd537980b6471a3abc75700f94dde0bc8f890822478a9b8c17900fa3e229afc04b030a190c1748fa39f464d5299fc0352349241e2d88906a67344242d09354a3fb05e47c491c720a646948fe91c70b7605e47c490df006a4b0a7c6c23d1f193cee2de8f3a8b3f0bc42cf53338b4a17b2995c1791f1201f483ad075238d4c8e2d092b88b3f167c0e753158b424e6a96bc5bb005e4b0a93ec2db0219109e2138606a4b70b6c1945103a0de05e40b18f88a203058c83750e18b764b0a86fc1791f1208cc8bb50d9a4a20f5a865c7f925a942fe03a8f8ca0ef05e40ae8f88a0eb05e47c4905387f2478a826c68907ee175a803c7530efa02aa802c49b099d3fe695c92450bad1fb602f93ac82f31fb489e81790b86471a0bcc1791ff13e6e01c8261256105e60bc91090b4246920bccf9b23f245dc3f6913d043a05e41208ff521660cac1878b969ff33e6c8fc91770fda44f410e900521660cac18781f70f661ebc7fc910904822e5a7fcd1a50fda44f48bb821d1ff205e2802cf9b23f245dc3f6913d043a05e48e3806701f640ec88387b30f5e46947fa91091ff33fe4020906f039e0bc424591fe9ff300fc17781ce9feb10540248241065907de031830f03ed3e6e8e391a50fda44f403385b722ee08742c983f126551fb68bb8ff923f208d47cd91c7234a164c3f64f9b82f23fd411d91091f360bc417791ff1ff7122c8374f9b9ff247e47fa823b221245dc11a8f9b23493fd67fa806f270641bc7fd82f305de47fc88480491ffb16b40f34ffb80de45dc7fc91f9046a023402491a51f3644227fccff500de05e48bb8f0f1e1a105411f8ffb0b924e0c884931520de08a48ff82f517213fd60bc8ff91fea47e420a823f0b924c527fad1a505d201bc8bb82350b263e6c884804904763fd27cdc59322ee01040e787af1f3621042ed840323c53fe6174806f22ee47fc7fc9109060e08a42cf8ffd047e47e47cd91e3234a010420181cf24fa176a4e1c9c310813ff60bc9383082a471c3f691f89ff347fc03791771e1e3c34024823b1ff647e411a85911feb471c04687ed8b6a0fac97d91e3234a20fc3f692b71fca03dc81d806125a93fb616d83b506513fa6024808c9f4f0e3c91943e1817e11220bccfa7221247d48e38ff923f20fec07e8179042608ec89e8fe907c245da0bccff51f4e44240248fe502f2079c1c78ffc82f347d48e38ff923f20fec2da8fed1f4e442402485ad234a47fc01d93230fce4adc0bc832d21653ff67fa923323ea471c7fc91f907f63fb47d39109009245dc7ff913d1ffa3fa27ffc06f01193ff6110829116fd3fe68e391f51ff20fd48f14ff99fd23e9c88482410b4e3fb48e380fd1ff13fee120804900de3e327fcd1771fca024485e91fd0b8a17ca7fad1c71f4e442402491f522ee03ec07e903b23c63f9403083f51fea47e41208ff78b4e07927fac689254646927f6d1c7011602041f58fa7221201248bb8f0f1e1a105c7c6913d043a)))) (q (q (ReplayFast.packedGroup 6 0x370c74784390b322114016835706d20a0c7078d8f1c7610e42cc822f039a1eb43f792b9080a3a12707ce3b02de296401680471bfe045c0e893410f5937f606490b68abb15744228dfd1b4a01241ab836905063ac46eb8e71008e383c77584e109e6111c21a8e429c1308dca134dfd8aba2114758802d1bae3824727804f1bf938261158f0d0f5a1fbc70493151dd538262028eea9bfb058c7074df989de13846efc0470921303604880aa8abb0d5c1b48283108a3b3c2ae8ddf005a13cc2708df9088a366c6c98265086e1a1c2cc8c0d07d62dda606cc0d07da365a6fccddf09e613842238df9008e3804132941d1c8537e627084f3088e011c02482650872390c6fc8e090d0e30540428b71042a37f42e6938c9c8705bc52c804700920d5c1b283012845377e27984e11b0201242238e71283a305a5bbd387257115762ae8dcb0aba21141198b7707f2373a5bbc02d00b601f43ba9251005a371c2cc941d257115767218ddf1c8613cc27084450aba0d5c1b482831d86099403c8b7708223b2a721c4f309c211142ae826500f20d5c1b48283283a390c1fc8b769c8701e477383ff16ef106c606455d908a00b42ae859b04562ddc02d87a707e60fe47514ddf886e3b0a5bbc22b0b363e6c3d687ef005a509474f455d84ca21141ab8369050613cc2708ddf0aba2ddc0278447182e10e4a0d4b7780f2090a2aecddf04ca01e4767835706d20a0c2ae8e371cae1a5c5bb8687041d1576767835706d20a0c27984e10b4e111c13282330ab9377e1328ecf108a0d5c1b4828309e613841198e431bbe169c223855d96e2157421c8ebe9bbf120c6ef4e43908a08f4119942b0eee201c1078e430d0e10dc1fc84669bbf377c048823304ca00b4a1587750efe02ac21c8e3ea73b10e49ce484f909e1fbc95c54318f5e1f2aa17c1631c0950b628f93f4a85700b427984e909c213bca15807d00b64022a15ce3f07e6390aa12c43907b9508e08b8be6a83f1724106541b82c638029a0c7ef07b93b3e27984e9089d39c6738941b1bad39c613082651c9d37ce6f98297052239d26f9c4f309d213842778de3052637ca422c35706d20a0c27984e1108a3a3c6e18ecf088a38ec1338e71086e3a12767cdc31d1e0d5c1b4828309e605cc2708175037636ec01584471cfa084c21c859900763a0476789c12572022c3f88d8f0ef6507a767c3f107e63a2c1208d8e9b7705cc0ba8ece908b21141ab836905064d0427984e1088a508c10994251b7e08541108dbb1fee374aa14c215041d508ea11942584ca5092a11cdcf0d0e508c6dd8263284b507473854239b96373c0b98175037600ac6e3941d07da24444ee89c12843022c2f5841a9dff4b3403e4ecf83ca06ec2b9802a9ce305cc0ba892d126200aa71bce37042a08ac6c54e379c6e087c6c3484582e605d4422802b1d620d5c1b482830376393c6eb826109e613842239421125921161ab836905064d046eb84f309c2111c75888452846393a422ce711d9e170c758803b0ae6079410988451dfe09046d290cb87e64b0a422c2131ce23b3c03385c31d620fc42c990cb0b8621148268eeaa68313cc0b984e102ea06f40158573088e4d046eb8eb11d9e00eca128e4f03ca084c11d823d1b4a3bfc20594278b6a4b0aa12ceb1284709844989421886a3baaa0fc05b00f94d0627084f3088e4d0427084f3088e098c498941da83a371c2198dcea68315cc9a082651262507621c84371d454d066e38dcb1b7616640f28213047608f46c08dd3006a102c34285b52682175aa0dc2631b75506609a8190903b143c1c9881c8c57029c0c0461f8c3e18ac2c5541787aa12caa0ac5a9091d504e38194118c0613d2a07c1bf037a0aa2a06c4fd2109502e0a081470055502628e86fb02d613f43b7540788ea132424853e585fe4f92a02c259055d500e1e98440a80318a430e858aa7ff1b0c364858aa7fb146c28e8d1ea7f7493c2a153f98186062a9fbc4eb09ca12d29fac19504e749942a0426d84e60d0c13653f39102483c1d593cf032a19240648458a63714b498d8458a7e311d429684c9260612cc368812926090ec61d883bf0e9d3dde8c88f7707e646ba9f7c40508063e1a9f6d1991ec610448d153eb83f60ab29f4c0e108a54dde37c9376a7cf0e6438b53c18a2e4f029f2c5ad03d10ac633882ad85620d74156510981ce198c157481f89f2442440f53e38c5e11029f0c1fb06554f5e39e866127ad4dde9bb870aa7bf328c1988cdca7bb0ed40fd93db908e0aaa9ecc5a703d14f5e1de8732a79714249e5447d838609aa105c5cf0415044623e8110a7ab0e3492953d380e608229e8c64b279f0eac2928722a79b16ac0f251a5822646929e5c74724a54cb62bc932ca79313fc3855275819249d29e3c53324451f1e3d087c6a78b0d541a8835303f60aac393832683071f043b58182a787094415c826ea7830e6492953bf89fe207a9dec66301ce11529ddc42d01ba02729dcc20525e94ede37186e90c4318b4310858aa76b0e843904815902a12aa9d9c1d305ba0c028fec39723f94ea605b93a8a763094c0738671077a0aba9d7c1d306014eb62e485eca757192c39153a9815e00aa9d1c1d304854de616d8304a6ef1f3c43e53718da204a4195533f84020c9299cd21d0e154cae24984eb08891f663ec843aa3fb14248fe53218b9a) (ReplayFast.packedGroup 6 0x38ea10cce371cb638ec10c8d8e9bfb17242f74df189161c5a6ebc5ab04f607926d0c17302ea36826e3c17302ea16042c1802a9b4b03f4044484589e613a4228884501f2375a422ce091b4a37f46f8809f108a01c46e34e099bfa37c404f8e089cbf03242284e53853616f49444139836a1e143f181f503e2033c2b081390ea538a629281949c1301ac42245dd8bba4ae26ddc04f1b7517562ea92451c8d381628183850e15373e1fb92269b8f05747144d85811237f40708d848f630a4c3d88f3a9b67168c2f8483b87fa20ea6d6c5c307d1360602085a11b023c326d0c5730aea00aa6c9c5b70fd9360692592b899434e143d44007886a001a044c089148713cc274877f81f611423bcc2f116d902265218d9b1d86016c93180891b9e1de46d084f309d2113c2288ca11b16399c241877f04264c541074ca181121de46d0884507d621aa521c84501121de46d085a309e60da41ab84e9148610bc6c09263089e1144349937f04fa32843bf8d93086a3a7c6c58e5e9b27372c6df8d8b8b8638226c0ca431b0210d46c94a43908a02243bc8da10b4613cc27484e1148636046cb8dc71b0e110c6c9803b07da3b3c2fe86930c7a11446d9870f1b5a167495c87e7256e48c46c5877f847a120a003c3ed0076119c9518805000e1dfc0554dc789e613a4227835706d2070c13e8089108a1de47588da090d7168c4354a43908a02243bc8da10b46290c1f583f91b8e3b4c435c69310d5371e27984e90c92113a521c0891486372c119805b24c6371c5c6c07d0eea49449ae92b8948702243bc8da1108a13cc1b4835709c200bc52181c304563a2413e84431d3e4dfc96b8eb4948702243bc8da1108a13cc1b4835709d213842778a4304fa402411992d71ca5290e86c802f01121de46d084f309c2110c9c38e9f1486084c11e8e6300b24a9a521c17502e606ec0b7823316e2290c488802b009e076c702811717194e1e017808900b64e343fd877b270d4e3602d802f01121de46d0823300fa1dd49289395047a4e329cac0ff09e613a491892d50aae113c95c84831cbd4e3691892d5274a397a9b2c68108cd436604488450ef243646d04e539d62394a86cc25f09e613a4270844326fe113a6d0cdd31b423b9c765802f07f2016c9b28ead21b21dd49c3c23300f94d9621a8eaca62b4d743d34e89880a4c547445341847a17ba86fc52521bd4b3603e92cd1e754c5692593149bc736fc73a8e631dd6378a931c02f006a371a85ed2630c7d3ec695680aa9d1308ac7864e0984664b0a650c3eb19420fcc4358eca99430fac756886b8b8a17b23bcc779194221ac3bc4da990d632866cd84031b2521ae20883ff1d851de60448da9046e1de46e786891d111de60448da9046e00bc43587790d123b0c751805b272921ae0448da91c1208dc2e884f309d21384277900910d63ec402c80551da6398c6f4824d09051d5e74f87571c7d1de601782370ba213cc270844308361de4551d4271d3d1de60178aa31d8616d402d8778954706ec0b9816f02ea10d417d89c117462a8c2da802b03ae013c65081171c093a266e585b500b6371c01a87798ef24a72704c02f1c111d5e02d87569b533a246d485b1011219fc6c98d811b3608d417d4eeb812242f2744c8451b661a546c98d810ba2022427984e11b36110c3448435083634c2721c22d273537fe34a863e9b87016c1f3490d8bfa4b3a044c90d1d16390c04482391b1e01241188e3a8113243474580891cfa100c7424089921a3a2c72190cb005a370c279816f09c23a2402480471cfa38ec6ff8e850886391c21a87f10ec2073c08b8a4301122a8a744c90d1d16390c865802d1b1e3a24775807ca197164c73e4eeb8eea49440168e8fa6aa39f2744c05b1d01390e4868e8b108a0da40b9835702ea390c01581bb037a15d42c1827d1c76396c2db821b1d0a370c27984e11cfa110c20182fb0cea1902721ce851b8613cc2708e7d088610d44f14df99c8e1fac40384350806119a486cdc3108a13cc0b984e102ea168c6fc8e43121a00ac73e8e811d0a110c21a83ed13823a3c74484151b1e016c07f80c91dd617ac8654eeb9b8639f421a85810b460da41ab864104fa3a6c744817111ce05bc45c8e7d1d020fb42a985ef13b6084c11e851f09fa4fd472d83a322093a3e2c085a309c213bc25e8e9b0d3218f4387848e921b06ec1ab836904fa160c6fc8e43108a168c4868e8f0bd64ad43204e8f8b463a3a486cdc3037638ec0de8e5b06ae0da413e821709e605bc27089011122029c221890c9c8705cc0ba93649bf337e410988451dd6168c72185eea1974a8c33a85ee9dd713cc27485c5089d39c62bb86449bf339c46fc8d8f02ce3a226fccdf91ce339f40168dc31ce216bc74090cb1b1e105474292b5086a0fb40428ba29ce339f44228dc306d20d5c7388047009e363c13e8eb11dd63a4a758c5a309e6138434985fd08861902738ce7d005a21146e18eb11ce20fac20a8e811d0a363c02d8435254f01f486c87749d6339f46e18e931d6201246c78eeb9d0a101496b8e809d6321142d18051082a17b472188449d1f390c2f64e718b464a9a72bc7b70ff20fa2721c6991d35383e2e485f2908b157473e855d1b863a3c4228e0f04ce390c71d4e4f8b5a125a707c55d108a383c721c049009e363c0b18dfe9c1f138427984470aba)) (q (ReplayFast.packedGroup 6 0x4aae29992aaa83b0cd4679541ba45e0f0aa0cc39f1cce48441e152eb87224baa9f3c38f06c60bdc13e53e5842220e40398dbea7970a9c41c8075033d4f261b1835506d212329dbc36306aa0c0a074c0e900554eae6738135164d4e9616f86b2a7370c0c182804f03c94e563b487de982718446095393877a03d4934538d8856181a9c3c2dd00554e161c79221246a0b7c2c552638a1a498c24753658d6a0c2295ac6e925694d762868440a69313ac2275347877a1bfc37486e3091b48d4246836ea687197c29983b9276e1cd2123c1d3048d4ca616f836ea647489c18447a9909a1ea298bc36f246a095c2c5531587a6113a983c07510714b860358dbea5b3025c12e52d78a6e0efc39a52cd8246062a961c66d0b154ad6371858aa54f3e3414052a3a1f2044c35a8494818b03142245295876e0dba944c13b0a46064a931c4eb0881497e1c78123018a062a925c60f279149160ec824ca46f07642c5522786c60a128f1c60106dd469632a865b0b15066e16d819aa2ef074c12651078a5a11523d3c38f03ba094c13f46578cae19742c5422b84561e9a880c385220143de1f692a289b7019c26d44998df61262483c3f7120d394e02f8e52a09b16d482650bf847a42fa17dc40305f520de2018836a0ab0fc482a50d987524eaa865c523283142161be908483930e3c8f1403d807a07223c4c0710f1141de02f91068ecf0f443b3447387a211ca16cc1b905b141d61c0862a9d6b149475a4ea9874a3aa281dc52926d138261c28e08a013141c99d4f0380824c8a773c06720e93b8e20493489db301b49794ed384424b82412c06510493a6e29a8e9a9d9f0e349e54ecb8a2e4f9a0cbc241032d3b1e1d5920f1102149475a81930da204a425a4ec389f2117c2a1462b8a0218aa090c12103153ae6292887510fe483c440876d032a4f3c14b927e9d6b0eac3904eb1870a140c3c8921302fe469487c4ead83f64bd2754c52120753a6e1dd80f5033d3a5e28e85409d270b747164e8f8e7e488a745c0e508a53a263a8925c9d0b04cc2a34e818a3613f42a04e7d82924e4a73ac5070aa939b694a81929ccf148c09a81929cc7147c37d85430932209c324920f111603240ca4e5b8a823926437872083c70ed40f14e3f8a6e0efc3984e3b8cbe4392716c2ab055e024c8bb4e1f871e41dc1814e19871e074c83b91e29c13140c0c04df383021e5c43f870a9bc7131c2aa4dd380e64b9a6e5c771032936fe1df92369b0b16a44864b8d8a1a10947d74aa38b8e17ca02ac17302ea0152483c067120d290e9288e3690d721ac7638ec308023a7a435c86b1d520fd4751486b87de0fb47714821817e18f2017ca43005e38046c2437180ce0dc23bbc4c921e51d5e07e8242806301042d092b0805f2114018802f07d621aa017ce011b0e20843ab80891d861ddc029801d003e211401885a31b9600bc03e87730fc642dc0398e631e763b4c2fe86930b8a18f4551858a8eef10bc04480530eae20840188d87108a372c017807d0ee61ddc3f188071b7e171485b807300e2398c70f8edd171a4d1c76c4dbfa6ca3b4a3abc7571c02498a3abce010ead36a600f92d88eaf211401885a30112007c00e87570bfa1a4c2e2858b1b522a8e55185fd06ae138471d8727252136a642280310eae168c2fe8693256a18f23abc05b1b0e01f43b987e3011220843ab8da900ea4b0c2dd8e2c90d721ac7674da99bc637cc83a4757811201cc6c58756954713cc2748aa30ce520860188d87108a3a044108dbf1c123a4c70080891b52374a704cdbf1d0220846c390e09c0313cc2748de981f211426e9d3431d2d36a62e28e9b171b13cc2748e19154703cc228482187f23a12407c0f901111dd607382a88eaf438473a43718b860dc2018c079006236a40188ead080a3b9a02ac1bb009a00aa018c031101e3ab401a8d87108a05bc0ba8ecb00b60154724827b009a031c2178b8c80ab3ab42d0805b006a361c98c4031901e361c4228ecf1c120154000802d006a00c474f85b51d461a243ab8e0104f64f9475c84efa652176202ac0551ba63b0a02ace3f1b0e13bc3ba807d00b6015407c8de889df361c42284f302de13a427084ef02ea49443d78aa3255e10bc063825f04f620846e990089547361c5514e3f908a17f405b80b9009a012c6c38e3f0eea01f402d942e9c7f361c42287af21ee38043ab8e3f0cea16540e7864105ea16a475c4e099b0e3a0402d8dbf00fa1dd492890cb1d1d374e6c394269b7f00d473e480f9b0e022485b80731cb638244078dbf1cc64b5c73a480f9b0e022485b80731cb638246e992630b6e02240298d8700fa1dcc3f1880f1cce0a4c9618e809ccf02240388e2d82ba38b26e9c08900a63a2c6e98e6d1e0600bc9664e5b811242dc0398e091cb63a2c7658dd31cda00bc6c54e5b9c1202240298d871cb61edc98b926300f9396e6c38e091cb616d493192c29cb7361c85b8e5b108a022403880731cc6387c9838ed90b96386476e4e5b81be022271dc4e906be0d9427786b30e1e1cc271bc593257138662fe87270d2a19ca704ce0907fe0fe47734e099d9610447614dd7a4be1c2a6c3c8450426361c6c78a431b0a375c119815d1c31375e52182131b0e363c6c2808900ea375a6f1cde31cb5375e11182331cb5363e0268dd69b0f290c7048d8f0452361a704c22f0466) (q (ReplayFast.packedGroup 6 0x3eba3adc25106f61d6a6a5d2132495308e1da81fb07561494756944b064d304e6098d4f184e184c6b84c139846183c6094c239a96308aab1c39706dd526e2f3949aaac316ac31e555f877214ccaab86650e69557631286372569556e3c89084aab3182414055578a66162c95a866b0e6954e61d783892a7155561718326aaa707ec1da9480a09f1364827555183f60ed4920447f88fe1acaa07c3bb01ea503aaa7d20f110249d21b2c365251555361c486310e8a143c929521f86fa487c6b8554b837606f4122521f822e487aa31c33b1a4150be1dc9462a7871cdc71d462ba78650bc315429583f60a52a7cc1fb03c60ab41b194f8a7b70ed40fd954b0f42222475a93cf0da219249ed554b875614947148193019204a4a94c1e306c63ab29f5c66327d5535e1c29528854b027ca6b4097854a025aaa4c6490da21c7aaa3c33319e542f62d490bcaa7b16aca9e5545840a0aa2aa1c2e106dd550613f804d2a7f169c0f3553d8092079aa9dd20f11023c3c1b19274aa73094c42c88850f3649d2a9bc5a5092915e62d285ef0af21b3aa9ac5a7050154ce33c870a853b0e9c14e5531867a32f2a97c503210954b623a952c90b30e1428187912426216293ac3ab24e954b636884b4a5130e8c94448599c122164385552b8f2205faa94c7912426487c17990f8aa4f0ebc1e455258b4a1b3aa91c87d0ed64212386c503070a1c347045521850609fc0268ffcaa3f01340258300aa3b35dc36e8d5e8d7f51c435dd34d20e9156635f85590d754b0e33392c2aa370e4ca6e871aaa330e4c00b93ff2a2f0c140278302aa2b1cec92e55138a4a0eac0c9551187261b2ca87c50f0e3538a61d58e28a83b5074690550d8cc64da26a5c6191a95542e212867108a954262d385a5060d51ae296946aaa0f04dc0998b4eaa0b192406482ac83c3078418354f98e4e53e2a81c1bf037a0aaa9dcc205277201c4156550188563ebaa7fc52f0e6942ce9e783ab0a4a42caa7ec30129ca0792a7dc1ff05594d2e381934aa9f30a8c19346698cd219bc2c554f7820e0c12a7ac50d091d53ce2d185ef29e315dc31f4315910252b437d83a302da483c4408e29062a03243e8824f055d53be0a2813f005553b603a82a8862b0e942928eb5062a064a994c701265153ae025804d060d4dee15782a90b9a4d6a04bc09726f54fe628a839127f153a62f586a2a8a711d424b411f8722047ca295205a40a539e1ba83c2853b483c3e1818f053a04a40f5832493b71b2c97549d993b2276c0154f0f8a4a0eac90788811e1d539618085ad0609538e36884baa9c30edc193533f876e4cfa94ac2db2529537e90790ca84d70c0c1b781c3049e09aa91bc12325d60c1c16f9236a9bb0c0c2d5939aa9b71d1440e54d9a85e09baa6bc609089153561d083c2a9a7047418254d18a62067a90ed21d07853c0e2198f02a99f0ea432582a0a99b14d49b454cb8dd6496aa64c76b1111531e1d9873f079109a6a178268a98b08c4888470d8f2e1c32a60c3a707522d7a9bec3b329810266278809908564df21edc25107b5530e27684df0921530639f943ca97f14dc91554978b8a525a736c5231cd952ce33294b285f30d8c17c827ea8bf517c69054bd871e0bfc13d818aa0df41bc1e45485871e076ca4254bb8e762072a5cc33719e552de2e68672a96b14cc39987310cca4ad2a59c66b27fd52c61c786c90c6e1c52a57c52507560b6c19394a528971b44094944a9e8308747a054ad8c924f3aa55c385243d52a6310938da71a162aa24c3ab0a4a51249e754a787e23d92a40c3ab2901529616d8324a5c301b49705365870a4d92a45c09f291537ce1c285031be550cea198e088e1b21fc38654a391023aa2a50c0d92005527e34b8452a93b1e6c0c9549b8bc2162aa4cd2bd0bde525e2e38734a92b14b42275493860252461b1827ca8b314b4a2c548f8c92114aa46c5c70de104ee29183ab1d5204eca24548b8ed63822a44d46900da054aa43c5cb265a1bc2a42c04504f9520e3688724a903094c154924101921924a3cd4791c5151fe0ee8e1ea8fb01bc9ad547ba41a4362973c24d048a01bc973471180de1c429afc04126bd51e690693cea67f051499f5385877a4e12290c52121b1497e28a925ea8ef0eec91047a78c5a1e9aa15c38f03a60b6ca1552cd8a224b32a3ac52d07721baca305473877250f2a38c525254151be27f84370e1551b603a931aa8d74c042595365a43e43e40899364a657143499553cb8a6e0efc9e5546985ba041c180546786c60c22a32c3790e11518e3758734a8c3197c39a545f867e2f12a2ec6490e49489e1c792270601516e0e98280a70b19b43339384a8b34d242595457885619943035455a4564a42a29c1d706015146304870f04d64f960e18302a7974f949e592d6a89f1c3c183543d8cbe50f2a26c53326d11c6631787189d270d6c1b18e92a5571984955544b9d6a512690681929e1f3ad47878192a88f0e7ca0d544583824e1aa21c207248149d69e792751c514e4e3389392a8831c0c12b836ea87f192434f543d8a661cca078c6b50391036607880d8a877074c30486b51c3d50e6281870aa86f0b443e8543582e60b7491040ef8a060e14a19817e81d303bc07453f9823e4fe2a19d23d21f150be3df8792a857048c18054278a2248aaa12c0750419508e08c811f0055) (ReplayFast.packedGroup 6 0x39c49cd54ddab024e3422980dd01c2565c29c94dcab5f03e496681b0a9bb1a643a683930e1e5374ac7841b099e14b423a9315092e0494a225581a71a1824017869908a603740708539070e1d14ac053f5835629365268b8995c22e2456e83ab27e9560620d95812be2133aac0d5f32b1e57bc20d84cf0a5a11d45c692012b72191401586cd2a13049424b538dab2e14e4af5869f08a603740708539271a17843b885eb0bce133c296847527374c54ac792010b161b1424b830b2b5d4e3622980f90d3e114c0708445011257cc1c383c5246a06ac3a295b32b1e039c070941f01ba039406484bd2b2e14e4af79627271a16141e993151f5e14643c486ef0a82496c41494df242656029c6d5ef2b6612f401581252a124e342f9939b09921ad49d38b5725021504a6f882915ea1e4490995db21f241d45a556278bbe171c26792810a5a053499b562587020602a75c6cd29d5588ea64920295c3147428f8ae0ac432b742a0886f279d52be1a883289247007c1068f47124638244494a4f949e52bc5104a57a77e295ab0fc63307c1587600c8011018d42ee0de90baac3741d45f95619a93e18c434f5617951604ec51753498a5a171c9a44f4184663d025abc51d0a3e146c5ab5615a28a3d3c1f9914eac2748f49df5611873e399ab07c35d108e496cb06c07525e5582e3c88e09013e0e3c14183631d61482e7588e0906c6482ab04c7710be512ce29684b2ac0f49942a1538d83824e32b02d3292349580e2618d40a71b0d8c16f938cabc345241f99152a953162c12b94a89eff577c7ad95e11efd58067a98f4b07e23d32249c4eb09ba124aaffc3930e3539267248542a42f485c41355fd8a3a4ed2afdc42d08a10d6e1ad8351060557e628e83a12535578e0dd95e2abef145c38d55f587421262553caa718c6560c5a055f389ce13c42274aa789f613f455355f18a5a4c52af7c01305ba0474a7e52cd87224b32af6c1bb037e09f2af5d5110e994d1623c9344a5170b7c945529582e24a52af4c6312a2144461ea85850af61bc42584f479e8e4442af3d58b225a087c7ba55e586ee0602aefd5df23360fcc8dc55e3837e09faaf0c3f11ecd577e1ff840b230553561bc94d4abbb16ac32255db955a4efc56255d9a77e29ca222c4252b1e1112adfd3d3177a496aacfd59f22bd4d269a484ba9fb7098c1308fda9f0705748474f81896e3e047978f831ece1294adf55d79e9e088c88655d582ba429aae9c5a50b4e0c0aae8c1290965573e90894e697132e24ac18ae085f30e3c17c55cd87264ffc38d558f89b2563a72dc51d1cb53d1e11a8233043a3d1aae5c513088157261c89445060a0c0c0dd9422ab8f145422054df8a3e50b42a083ab0746209ca6f8cee8423084425855a9874e568a124c1bb037a0922a98c38f2a611dc60dd95a88323147c3b88190ab8b075c02855c3aa3e031aae0c65f08a5565e32f959708a556fe5778b550c322d0aadec0b9005556ee16d83b906494d1616e9344949b13ec27e8a4cab7315d42c186449ce315b473842738a3e09cc0c855b7873e0f0aadac6cd060556ce27d84fd09f22aba945c6c5251556c625f84c31a6d0bfe24882ff091d56be08e802aa0a71b141824487890e414aa69c6c529a54c5e1c79316ab5b34446049075153956ae07281b0ab5306f412155a78f2241d2ad2c3a718a94e1e1c7827503b64e1aaaac3b90dc65552acbc0e50a72565c39f81b094bf0ddc1ba837914bd49969328192ab47147c1398192a63f1bfc16d931eab43130c5d55111ab42444411c8f3eab43088c1128f52ab3f3eec21c9144ab3b01c403994a4ab3713ec27c8b4aab2f197cacb8452ab3313eca325597872203e4966559589f613e46895593a41e4a82ac8d235270f4e1c1b75139852e0a4489c516b853645aa062c6330189563e26e844ea43b0de490e9464ab1b0e9c1d18c46ab17456c7a88405228d56267de82672199561e28f839f1b9556169328194903f147c40f5583874e50b2ac0c8e711a64efc47c557f8cbe14cc0359315005555f628f839f27e9129e28d84a6aaeb12fc68d553183a651a293ac881241e094c1da9274a43f41d491794e68c57029c309862a9abb0e9c7334cf180ea12ca63bc38d079104860909530957b143c94f87168cdf081c33782ac8243048492e81a5035632f41d983c907120e3455e954721de31e4aba8d75074e487c55f4abd957a2d6463b8333074e35746785439870a1e449098e092872027caac521f8a0642143c7920f1cce357a6aed0ef25da35741c68e67269a487aabcc7991ccd55de86c923b249542f60d58ac0824304846b9d5471979048697683ad06a60d541c6838b071206946b98775217a330453f8b17197e04845f450bd9ae655d485e95772af2309285ecc791aea30943088251217a0bc48808abe8eeb07ec3ba557ba4761c2aabcc2b918fa29b4090cf0f024155de63d82b9184d55d65198af12aea2d726b9cd73157a2d6465d921f1e1e1e3aabac5032a461f92ab9c16f2ae554c6a988bc4aa0f0e2c1e453abaa0e4eaaab9c51728a9490e2d19242aae307ec42381e2aadf14bc399556d86a21c5aab5c16b02da28ca090c8750fc90306288839501820482ab4c075021954ee1da953aa17b45f485e9178aacf0a6c88a5463a8c632f2763c52d1d8d55960b78b8ca8970de43854d718a22))))) (q (q (q (ReplayFast.packedGroup 6 0x53dc7108e30a9ef0c3c4cc498f89ce13b425d836706c20c9437f898f138a274c36e8e79061e38c26cfd4f71b3e3b241f98eaaa9ef53dc6ca83fd1d4153de1f784091b3153ae38086ff2919537e2458e02a9bb0cd469254d3985631fc15b8d24a6270c441498c4e9c4b38941fb84031d41389676283f11d491dfe27884e70efd388671293131c4117e62fc85d91e1516de2da85b71cc917767668eaf07e6368a2c8c5930b223aea236c4330b321774236547f8b86085483b8835006150c613192b09f5b098c7d6541ba8620b3aa06c45f0c1e08329fac065094a0fa29cfc3ed0866166496a800125710d0e9cf849685430e7415f83c306860a829cdc64b09314e1e1cf851f25354e1637f93849beb10946fa537780da4e0a3c1c0fd1fbd062601c8261181a1ed43c185570f5a06223dad077181a49643da533da6ee4e6a838c297043a16f40fa933d20e14dde9bb83f5270d4fce05e8448a73746348de8401270d4b4e10b9114909f170c969482f887200ec427882ea71b10041fa918ca70f46641f791b6a6ef46841f691d68ab3010417885590b3d4d26a0d9202a6771414247486f8a3e150c4378eb4a4fb13ac26e848e86b70e1c1ad83c8a4e303f42244e498a3a39228f6c20f05e247b2837c38920dd1eae275935c8ab31eac2ac524582660e8cad152158a0a131c90a52398a0614f492690f8a42f20a4152c791242638241528e0490ab505431e870310a9478ea55934d032545ae842934d1ccd44e616294e69d270b7c3348e92a1770de416286112672539a7c0c68d0ed220b27a0c38d0e8a1c6275cc66b0a66113a213c623084d398e31a86c70e3538b639d90ee8faf1bec12887d721b1375e1d48e5a9b9f578420583ff22852e260308dce906f088441b447f86fa5032172c2e508fd2cbe1b4802f0c120d5c1414ae18066083a527c3ab1cc52936a818e2c8273017409c492386f24dda32ac52d08a117de29293f285ff0fb493842a780e217da106c4fb1bad02e61d28c46813308b410a912e80ef01dc0eb80772bd2565c29c874d00ee026434b9177071e1a54af1865b0cc61924acb8539034a0a9c05f95b3041a03841e282ff1e8e293457080b9149e1504940882710521b44440960b0e3e2f4217fc69722ee196c3318695284a4c8442d930124b61954a358d0305fe387a32ac6550cb6248c6d481dd0d9a387a491c6e5088b106c267420d834a45dc1068f47149a19248bb820d1e8e2b8405f95b3015e02dc04f838f078a1504414879112464ea4a2280b9250252945c481430ddd0a9e0d2917701fe03242418f47054d026603b809903af02ec966409980ee026429c87452c3203e40eb40998132565c7c041d7ab5603fa04cc07708a6026434c81d701f2516a0ebc45301f201dc04c8699088a56cc1c7828306c60f14140845301c2039ca0f80dd01920694acb81d7165e0f4c0148419292a12f40a794a529be23da597c0990bbe01dc0ed838f0d32578c04b845301ba03840158b2f29512e2694094a50d5e53da597c38f29a5075eac795b303b6507c1c795e3012e17cc2e3832703ae12f47a041d7812e17cc5c481d704e6537c094934883af28dc0eb8337165d075e28e85411052582c5b3409988a603e403b869f0c1200bc8bb80dd01c2039c064838f2bda0f1404c81d700ee3d1c8bb9597034a0a9e52693f483af0e3c10690bb2b7e57cc2bd938728d1026603b838f03b609f41b181250601025e2d2947e80ef026434a951101321a5cacb853900ee092c92281d71d72025c072853903620a9c16d844d01c2039406486550cc61a5c34a86492b2e0e1c1d680f901120dbc99484ed09be4b3c99d95b3083644e425e95b110af215c2585139a272259cac188fea2732e641d583a911a9075eacb853903ae3ae60d5874c84930e7475c41d7813203fc03b8697049a075c92282492b2e14e43a6866320021a541c383c52272031c42d8647280613a4b025139804a05d4b0240778a72565c03b874c9733147490b8540949b12f420f95a080ef01dc04c8697083501de0d581a50132198c34b959700ee03242418f472b42293205ccae115ba58842a08b992b26209a03bc0990cc603fc80083c5034a0e1c34a885b227202c405c86472806139c274852d06de564416d932102a201da89cc0990cc603fc800809f078a06ac0d283870cb61a5cacb85392b6658741068f472b422b842a088290f22248c89c930110b6027c248811302fa292a89cc4cf0a5a114427984f1085a4ca4ac8923529d646927c0c5390e992a9e05e92cc8133114c07280990a7256ba04cc0990d32114c07080e7034a1d141c3938d2b2e03e40d583c50fd257cc20f80c92b662a9c1258f472b422e22553ce710c1200bc106926d248a0b6c8f1864485bb12fc60e409988a6563c04c80f9267502669c6841908a603e422980e101ce06941c3938d01120f1416e852d28b2113c93e809885bb1d14af983c5070e114c0708089246a563c34f80dd01ce06949c6959705ba1784553824303ae3d0617f83d524712a9e11e926d05b60dbc1818301274e583a16ec0c9070e507c5538789020e004c16e94fc954f56c40d595b3294a4fd43798aa729be579cac58f81080a3d02887d13922d6443a9c6c53908a64e34a6e939b01ca56ba9cdc699248a182401780dd01c21d1412495f30836133c2968475171a) (ReplayFast.packedGroup 6 0x367c77480a98b6a4d42003c5f90226530c2fc81130b660dc426f84ed092e16b440b84e709e2113c0dd84e70e0213c4381805706e216b405484510906015c1b086ff06ce001c5df8bcf0da21b741938b9681531324263890917462e9c2c5845f1752196c22740078b5a0dc402b87030dfa02a46c7863d0c8a19d412f8809000e3772404c7010dfe4e9c73586ef1d1a39bc2e5880881531bfc78093a70151205e38186fd0b6a4d4433a86890c7a3a422fcc5b300ae17e440b8435176d205e2fc8057172a4e6427684df091e16cc6dc805716460dc44288d8f1baa16d440b8cee90a33c042da88509647015c9cc8dd11646360c6d88d8f0b3a3c2a591c5a706e2015c27383610dfe0d9c27684151fea2ebc9c18aa3097601ac1948ba5033e2e4c59186dd1c6136c61b880571b06363c6d88da69ba3015c6dcc433176d17e602b8b95273216cc1b88ef10b3a3a1c2fc8d9d1b63016c01a93188bf336c402b9399009e0dc41b583590bf23ba47fb80fd050517e67768ef10b3a16d42fc884124a236e407e8dd09b7300ec7174db180ae1c0c37e8d8f0b5618f46e88e871b623bbc34a8ef69b630dc477580fb1bd9367e34c8ef69b07169c1b887030dfa360c6ec80350c7a1a4c8708dda99df41546ea4b959c162e542d98057176d2e5602b8433086a38446c78db890a3205c82a465190a219425bfd2b70e061c04484858b0b9e48c47304b778da2139c1b0836709da389c25d8329094a0c4c5ca486184464d4a41dce7b043e3a722edc29316fd0dc61b885db10760fe41f98ea4907736741f68d948bb70dc46cc8d9f1d4116ce02b85b31b1e13c426f84408b6713c426f84428b634b046ce83ff1d890dc61b8806b0aaf139c278845089df3b3475783ed1dd10dc61f580571fd106a60d483711d920fb4772437188020fbc76241a99d423a941fa8eaa80171af442e88610eaa496400580aa80af0dc40d48057047a1dfc6cc8cef1d990dc61b881a91d890dc627781a906e2059c0b18ec90916381a277c5570c1213bc1b881a900ae08f41098ecd1d0617e442092511d4200d49c845578aae13bc1b882130b6216ac7598e911c2e17e22d8c55709de0dc40d482130e061bf47418ed71d421a242ec803505f621046e69251255e10bc6d88ed089df06a402b823d1d9a084c02b823d03520dc42d7877f037613bc41d8ea10e061c042d985b10bb616ac2c5841b1daa271c34a8ee08bb702a478585db10824944771815d1df239dc715483b8352155c3448e828aaf06a402b823d1d9913be27786870d063a32277cea10aae00d42198b7686e306a43bf8d9883531dfc0d48d951b3a015c11e877f0352368c2c983710b6a36441098689209a0bec420883f1b06494495b939f09de16ac6d344ef8b6a1c0c37e90f1273e00046d38e3704f639e21b8c057047a1dfc41d81a980ae08f427781a900ae08f4277805b1d5e00d474c8057047a0dc274cc05b0ee64adc74c93611e0d3a6602d8e6b09360f8a73cc42f0c8913be02d821320aa13ba73bc4ad1cd513be2778ebb02ce058ca6f8eaa8def1c0437f85cf06461bda277c21307fe16d402d84ee9cd71c0437f85cf0ddd385e42092511df536c613d8644901320247824dab8cf61ec23c4c4ad0f11266638086ff0dde1bc424d830d1b610dc63bf82130bba01f20d4c3f91dd1015e02b877f0495015e6d5805706b2139c1b0836709da0dc42f085c70bc617141938999035212c471083c91b87337419a8d08835306a437f8cdd1a8234dc36e8f1683531bf437f87490e9606a40a8499986ce0d8419389991c2e3b6a4ccc3fd07f23bdc7108ee486e306ec2d38dab00ae1dfc38187010b160dc475080351332367e2028ec49333084c38086ff13321bbc2568e769333399402c8edb1dfe4d4a1b8cd9f07e6370c1b8836706c20c9ca7b89990bd627324ccc6ff1332286c27384ed0dba39ac4fa499986ce0d844cc4e6b8962388473d437184263a6473c89cd0bd60dc44048f129b87367c1f982130e021bfc37786f1093612b41868e6b1b63430c4274d9f84261c0437f8e610b8636c475e86ef0de2126c256830d1b3e4a3c9988dc29b6339841b083670da20c444ccc327133136ae9a780570efe368c6d58ffb1b2936ae6c68d9106d60d841b385c70b8a0c9c6d882ab262636aa7fdcd991b1a1c0437f95031b623fec6cf9581895a1bba7fdc5c300ce084c38086ff0dde3fec37855039b3236341098311220a36641f68d9ca69f1dfc2e8824a9df7164c205934e8deb154c37a4e6b82ce39aa73bc1671d910dc638186ff0ce60a241b84e2f88724ae270dc15d1c4d33be2058ea0931f4adc878483b9b460fdc6ce405786ce0d84192877f0426139c276824b29d6263c2d785e10b8a12ec02b8db11cf238c476d883b1df6388478b405780ae0d841b3832519de385e1b5836105563a0c73293131da933be1b5836105561bfc70d8e171cee0c4c2528c4f19de192c6744e1ba5b60c443db87f927ea38bc62782931c35264e76083f31b69263e0dd836706c20c943bf824b0b4e53ac38187010b16092c4c9836706c20c94a81898f2b0253dc6d88edb07e63af2ac0cd8d1cca0fcc730550386ce0d8419285eb1c4239ec78b94f786222662710c6fd0dfe154c3a4499386ce0d84192821309ce13b425d8e211c2e39947358e79093a0c4c4c94e219b3e)) (q (ReplayFast.packedGroup 6 0x197c5044807900e22141e983d526065524a4a48099052201e3c89213254652aa3f9c435086637ca3e6d23d1c091e1632f844e8daf0f5428286d709221dde35a86f5822603ba36bc3d526751b5637f852b2455186e1ea8791242652ac87c860b82261ad424b45f981ca11422ecc09f1be5175e1e983d50a1a123c9ae84430d6a182404f870c8bab103c1fe91808b6f45b4252908e8b6703f47eb820f04c2456a2c8c5fd0c020aba2afc56d0aee19020f9c311052607ca2abc3eb0b4648fa233c77112090dc66e7960085f70e0c30884fb0e150b3e1308039086e07349568c0c846f10d46c0422584ca36aa10fc3ed258e3c0a02cc26304524ac202bc235044900fe0bb81b0800f016410f8daa8007001c03c803f0b66000c1b880571d420b3c766841b05f63b446c78dcd1d0610d411b8ba285f7000c75082cf1d9a00fc0038079083616cc1b88057086608e45d142cf800e000c7508035007e16cc1b880570376169c1678ed10b3210cc95c87eb109a0bec12f85571daa119c33a92bc8aaf19e49b342fb80063a8401f82cf1da210cc003803506e2166495c87e70fc6169c02b87030e0206ec7fb80170b16171c2e48edb10c23992003c03f0b66000c0dd80070b4e3a8417d82cf1da210ccaf984678e061c042e2858b13ba1a5c77042cf800616cc16786991dc10bee0018e83007e16cc33a8687059e3b42003c0031b3200fc0018ea11d9a001c768837100ae3a0c17d8dcd08ce399441b80f71bd5119eaf980570b1d0bee3418593105e4e7417d8ed5090637aa003c0031d4200fc2d9837100ae363c16780071b9a3a0c33a825f007610d472387eb24a249644208c0d1bd60bec2418ed5046a1fca17dce650b6e088417d42b5a706125a113c679086e09949b3403f80063b12003c7030dfa5772001c007000600fc77482351d0d00feaf98003007e1a5c77b403f8e06171427884e70dfe119a001c03f000e16cc1b880570e0613c438084e70dfe06ecaf982270b4e17142c580171fee0ad400184678ce60bfe073845080070dac1ac86750d2e0a0c17f84331d3a000c6fb8483107603dc6da42ff9d22155c2418e73043e03dc6d342b58e061bf4349863c844f00fc02b8227086610d415a8f011b1e375215ad5f3007e089c21a85d8844f57cc01f80070b660dc402b82b5059e089c78085571d1a1a1c698841b01ee17546ea42278b660ad416795f3007e0dc402b85570906089c72387e70fd64adc403923108ce1a0c73942b5abe6015c2c882b51b1e37542eb82271b6d0ad62c886752be600fc003837100ae17e47808e8d1baa000c6f784831cde087c07b8da280071664030846705fe201440180031096494495b8785273e034c2af82b50c3517e6af985910bb313c42738451044f001c02b84830bb2089c72e823701ee3632113c007044e088407b8d908bb337141108dc08baf13c42738e5e8b2357cc01f80070bae19d42c880571d1a37942418225844a39722ebc03f0cea57cc003837100ae17562c885d51bde120c10e8e6e8bab16d42c985d48b23018487b458f89e2139c36b42cf8e061bf4ab0403f8b661c0c37e803f1d5e169c2ec95f30aae182401f8eaf0b4e015c381836b0e020d640dd85c50b16005c0f2828300ae120c73080071cfe087c07b8d94807f001c11a8e7e800f0dc402b80071d4a163c7019399007e3abc2da8591059e37246c78eb30d06175c41f92b70bf203e46f345f980c243c2167c0071cfe027c01f8057000e163c7019399009e0dc4167825f04ca4f34759403f800e16cc38186fd0b4e00fc2ecceb30bf218f2167cebb1d4a0dac1ac8eaf0b6a1a242ec88430f9a0b3c1e08ec10c162ea4af98b6f0d2a0a0a305c6f5082d163e00385b30e061bf42c78eb30b5618f4af986951d81163e08980071d4a16cc1b880570e061c0437e86ff0376182401f8eaf0b6a163c34185d7107e182c4848ba90d3e1ddc5bf92cf1d7a1b54730477789be13b4727460b800e00fc1b884170c1615b43bb8ebd1012266473048099cee056470e4777800e00fc757858f0b6a0dc475286830bae20fc2d9805709e2139c37e86ff0daa57cc73086d789061142305c03f000e3abc2c785b506e23a9434185d7107e16cc02b87030e021bf437f860b1d7a57cc36a8e61123e4b3a36ad2b70fc60f340da928f109e1b5c36e875517a218345dd460b800e00fc757858f1d4a1c0c38081bb0c16162c2e785cb1cc2241c75b460b807e105c0038eaf1d4a1a0c30480570e02246435287770d3d00fe1b880570376169c01f87030e0224242c585c52be500fe2d380071d4a015c3818701037600fc3438e7e8bf33b04054c6972be500fe5e585df123e162a003c5b300ae001c6dc80a90b4e001c2cc85f9007e044c1b8805729864d543f392b702c636740248415065a2a8c71188251de502a62fc811309be13b472780070b3217e401f85b3079a0dc402b87030e021bf437f81bb015220247748433177224444858bbb25722ed4305858b0fce19e42d787e31e0a1d5496785cb1cde3c1c36a928e901302a400385b300ae20242198683176920262da80070bf20dc4743868526a102a62fc83710cea02a433a80070b3217e401f85b306e2015c38081bb1dd210cc5d189112572106c3f58049109a079412f9367234a3c12003c5f90b660dc438186fd000e3bb42d5863d0cea) (q (ReplayFast.packedGroup 6 0xfec7ae45bd870e531a0c4c1890b79170607395708b7b16f47ad8f6707da3dd22dec5bd07f210148c145bda31e0fcc8d645998a3e0e8cb03443d85f62262113c529262907de21e8007035307dc1e983d5035216242a985490a9e0fb476e8ee109e906a60d4886b100e4cf20fbc3d307aa07c499e85510a9606a443584f483e3154c2a4854f1d823afc915407b906a167a01ec06705264e0479d4007887a0fac2bd857300f6001c01e8059080210348c285ed00f6001c01e843d00b210040c4840d230a450c11f9117097a4cf433a86970d3246248c385fb03e2073607d901680b3062425e933d2302101c8d78241047e083c892914f008216840e691b3052616f40fb86750d3246c42fd80590ca21e920fbd181080e46bc0f9c3eb0af615cc2f641cda302101c8d784bd267a0fac2b98f94807b10f40c484bd267a084c1f5857307ea0fbc1fd9191048208fc1079119228a019c01e8f95232900f638285810ae63cec3d987af039a38148c9887d0d321dac31f94ab04be00f20e6c2631b5506262ea890a800f01ec109843d07d61c142bd8573000e073420287f307da100c32a81891ee63da42f68f950cea1a647b68f4d1ed616640f98f390082098c95887a926cd07ce2cc85fb080a100c1f68f691b32365c1098029003e005c7c68f430b7a07c478e822710921f8c0fb81f31e561e247b84227844e03e478d41f180be41c20c4c40307da084c2c0857301fa03ec4888189048208ec8138fd1238a44a40488e53007647040f8825f04ca37fc8df41f18522017c2bd85850f6a30342e0877d23861f8c39381f1061a1bc20c4c3ed0806244407d80fd042621a402085a1031208fc425418987da100c43489110312220a488d1591222454a441d12b122244a2434d0e9122243b20c4c3ed0311212e8138fd1012209847d88f9a831303ec07e8213048a244481481891fa91956003843d039a100c1f687f3080a01ec1098f672372090411f8883224e45442cec0fd01f63f3c0c49024839b001c03d81cd1405089620594a6839b084c21e854510521e44909884b2956382487c8e05006e027c2ce860908920f743f88761039a083ca97897303a624c4132914f2c2a0fc4120915c800f001c8cc9181087a0fac2bd8573044a03f407c8f5907fe24548c84225800e3a8c7529199230201ec109843d07d615ec2b9801f002e3f0c32a8f5900b60ffc8c885ed1f2a1a648ca91452326089413291191f1a0a0449e4655800e03ec501854510521e4490990f90d6a52ac08983d510b6125a003c43d10d2460c0039185082219547ab400790d210f48c689111eae15cc1f5857b0bda1a647ca9189000e03e448f4007a30e450c74f8ea1003e005c7e08449086e09940038931254e445a48fc869231a15cc21e83eb0af62456a4f85ec90d301ec109843d07f20fdc4348f63234603f411f80fb1f96448c8a690210b861fb2434c43d00f621a41fb83f9122a3d7432ac0fb087a0fac1e98655099d245621e83f907d6140c2bd85730bda3e5434c8911122a246607c8452922b3d7c014801f002e00942248f19086e276407f85f901ce0324473958312a924462b983eb0af617b4483c0fb293d21a61fb83f904260fac2bd8573267a3d6c8cd823f2236451c03385c30bda3e5433a8699233e467414988691e7501ee21e83eb003e005c046843d00f6241a485c9091eae0fd47ac490988020fbc7b2490787d615ec2b989091eb23d941f8890692130fac2bd857312120fb420185f31ed124261f5857b0ae63d5c1fb85f31eb901ee21e83eb0af615cc485807b105217542a2840507f210442f991848bab10242ea407b887a1e4490989091c12381404f8609089201ec488490b887a01ec48a4909887a0fac2bd8573105e212c8c083ff120f17cc7bb490583a6519c91647cd8f9a52aa475c2db071e4eba430d61320e9213e909884f1c0921464148544909b0afc93f48378a061f6470245898aa615242a78ef51dee48aa21ec43d139a20dc2c44843870e1b5e16d8eb08baf03ec20c4589887a1b5c501443d8b1210f44f188430a8a12f42eb4843887a485c4f1443d887a210c414884b8f22484c70484391c09210e2c489cd0a0615ec2b985450a8612f428c851f0a361474421884b1077106441d841690970f4c3c24843909627ea26ac0c9219510f62c488430a060f4c501884d1c121e4c3c887970ffe20a443f85431c0a1354304843d26ba278a426c3d3013e213495289e2909b16244218a03139a140c2b98017014e213449e8a09284217e447b851f0a8620a490994391c0a079c427c6092c1521361c28503281a492c30784d50fb1210e8cc8ea51d46201a30dc553233116264e685890c3620da2fcc3d30a6a17e241bc4cd1405186e2c484bd0a06186c4178829106d186e2c485030c3620a4421461b8a0616244218827241e1e44704809f2426381430484490b12132430d89d710b6032407290cb11cd210e25e8837899220dc2a045898dae1624501480982ca52aa403c54b0aa248aa2c4c5891012201a2c4c4190a32147c28e88371086212c2c48029002e0f4c012957f08a1212ea0b9111029223fa421c417083215ec2b9883b811617ba41bc51b0a3e14641e985f911d5201e40385030a82205e25f89f4900f201c40b482f870a20963c8921328de382240bc5d713c6117c1e994951436) (ReplayFast.packedGroup 6 0x1a2a347c53300511a2e2c085730c824f54322457b82de36c401442a1805236dc2fc80290ce200a44038a03112620ec25e86490af615cc1e9853308a2032415085ed01f6373445a895111c613f4ac142a1940614cc15084bd0a8a14cc1e984510d1603ec20d468b905a1da4413920f01921744345860907c21a3c4738d310e7603e4454468f8766147c0ca83a70f863842150c3d308a2032450184bd0a8a209c416920f0ed20a8407d841b0ba21a3c701851f032a0e7c4a642a1819215ec2b985ed1c160a844d048a5813e492236ac5090da9224e4038a03005220ec25e85330ce2257446184fd07a611442fc80c91b9e23c2403c029107614ac1e98451003e03e42a780890da90bfe7c08544805300a42bd85810ce620ec3248e27097a0f4c073885b08a2110c29480bd1406286c47b88c9075613f45cc40298af6160433983d3005214a417f4585800609fa014c029140636542bd85810ce6389c41d84bd0c920f4c07384510a3214b42c28807035634c43da885187562e62403ca031b2a150471888270da2220438f8a0f137e287c3da8bb911fd191642886448b0b00a43a4444da33246dc1f891dc85cf4fbc9f640298b0215ec485852914061134296851909d219cc713883b097a19244f183af071a06ac5e88541104e20a4440879114062f442bd85850dde1bf401484cf1126201c23f88a504a60dbc173891127ce044c04f817c914b16042b986412a222292449ce270052007c0a7857b0ae6005c9f0832906563fb42f783631c96106c06a80fd04fa229423f8d991125278e501874f097a278c1d78c7693c715ec2c286ef1c6213e44f14e318a82209c90788811c62283c4f58e3708be46da718cb99279e38c271bca0f137e27ac47f89fb0a8e117c25291ee921715ec2c0867307a60bfa1eac3d307aa061c243890a8bbb16c42ee4e318742237a6f2cde50dfa3652717d3fb20e938ae1c08265030118ae1c0862a8f6b1ed450f49c78a3a147c47f47c3871a1cec1e442a190661db441387c3138e0a844a8483b8af615cc41d803d1399389e1e9853501ea11424ebce6713ad388e289863e9c3b18240174e1782c6410a708c9550c1e2592705c0fb1b99381e1bc924a9b1b13f46c6494d874e2532701c8f111aa0afc46f4dff897e13ec9224def857e42526f3c3870791379627b8bd102de48aa6eec4fd06ee4e1a6a5cd4b0fb9376e0fb88c2977313ec28f87630b0215cc382863d09f60de497f870b24960afc32a8955072a2ee26e8c8a103ee25926e7c51f074e561429f4dcd9b9a3ddc1f883ff1eb137368c08225235d37261e986932b8d37061e081b09b7312fc09a95a29b6f05bc6d8c6ff0a66509a4e2c3bd138936ae16094e69b3f00bc7d54d9dab2e50f25dad5a71051285639b947292e705c45da4925919207dc50a48a592e6249483a88a49b33071423f88989a6334c44474d9786aa531a6cac4fb09f2279a6c6c53f1b07493c23f4d8182de14549154d3183ee23e2677c3d30f0b14cc3c24bd189fa13e445c4bbb8006392a5dcc0bb24652ed637f94be972b0e5c318871496ff0e5c89e45578a26155a5b7c6ff1f552c8e1e98511017a110a4fac73b024127663a2863127a9271633082ae9377094415c9100926f145405e818a92630e640c5491f870e4de248ac393060924461ea86cb1217143c24b490787a618ec05f9248917b1bf40b78517245522a68cc84391fbd191645c88cd0b0215cc00b8025018e191444c93bf0c3221f48d38fe7100210d42a2488385b60eb4192485183ee279c2c08573002e009406386451282029c83a8fcb1fce1e44219885090d7493c2a2486987522e623bec1a9099a1df241ac3a11cb5201e45488d11d5222f20c7c505031d155e1e993e2831f155c0c78529044e1a5c2aa41e78482079a3dac1f711a1155e0c7857b0ae617b42f7808b0831142e284852b0e7215520d1c16f0a161b520c7c417007a063c0d789a0831f00f41e98529044e114432480c9031e05bc28581a30daa238c4e9839f28f1063e01e83d30a52114445a8377019214a401e83d5034e03e4471927b073e270428085570f1e483cb08818f2ba227122abc17f0226155a3bec9cf03ee22d232ac65513ba186449b46558c1e184449845b78b6e45422ced1552192099c7dc4189915e01ee0fb89ba80b30ebc95f403d80b200f41f5857b0ae601ec2f6805903124cf401e890700f5016601e818907d6007c00b83ef08020164046455787aa41420f9c59b286101ee03d9185081a460203dc3fb07ea464201ec189106a084c2ce877d047e201c03d911b03e64cf433a877d0d2e1a6432a803d233907ce2ce81f30ef901ee2ce883503121df412092a9047e084c1f5857b07da0104896806710d2473c3da85572666475403d91d28f6b16741f68869239e1ed43be48698b3a062441a877d047e0fb489682412552201c42580fb205500f62fd803c80f701ec96d484b84c651fa01ec5bb007916760c49183106a1674893823f109516768c1886921ce20d41098189235a454407e859d086a3f3a434d183106a0624120884ba372100c8d64849877253e241ac18907d6007c00b808c900f456c1f691468f6b1a6499e47a981fa0a023c4c2611fc11df63be918f07e247323bec3f707da466a32ad1d107da467a328c5bf27e9104eaef83fd082610248c245d587de)))) (q (q (ReplayFast.packedGroup 6 0x271c29c801703621a2c59180c901ce03e46ca92cd0a82209c907815711be0cec46d431b8776499a0fbd57d25fe0a5c5cc41f18a5e471a0abce29032a0e9c4b34017835607c43e1801f140606942c489c70a86209c4408519002e207c0ab81f70f6a23e486c8a4f1ba1055e0f887c3003e280c0d28589138e150c41388810a32005c00386fd02ae23fc86c910311a9055e0f887c3003e280c0d28589138e150c4138881241e146400383d302ae208c1d390d90326065409a80c9220e27ea0abc1f10f86007c50181a50b12271c2a188290f22209c90780170712001c1d7888b04a61a3c52780c903220654950847f02520d044cf898702fe496c18d815701f6366a411d20f07a6259c1d585f71cce14b44ab481f83e21f0c00f8a03034a16244e38543104e220428c801711a2223c86c8a4f11411f0e00b801f140613ec27e84f9035622e448388cc8b1306ac2c4873b1249162600393c68a33207c2c48519141e0ecc0d587c31151207e2c4801f140613f40d588c28a3316240d288f10756007c501851f03e2001c2a18827241e22040ca81931d6a032409486d12636399c4f741f18b1228240d5801f1406117c003845301ce03241e9844f0a6614640d28589002e208c48381f113d6207c4aa48239a621ed46e8881fa8f638a240bc5370b09201e1d6925a8fd3147486c47d787524e6a3bec3b30f851b5680a956722f51a3e1d792408d17001c2294655817609f2319c1330b3116260d589252a9a005a2c2c73b244516061d58e668af7433c1178f528ae7489411482172989155e1d487d68a9f0ecc3974017802e001c3f480071231005e00f801707a6001c227852d139a133c01e441181ce114a113c26704c2457a0f8c8e708be23c200bc00708a603241e9844f0a6a14cc28c9495035212f400f8a0303562f442a088271052483c3c880171c52239c447907511a506a600385d708a5063e3b1870a80f7000c10782631d0d00a61b58584804b0fdc2088f56803f001c113401791fe432c4fd4007800e280c0d68029002e001c50185570efa063a00bc017000e224a00bc01f004a22e4281801713cd009600f84ff0a02005c466401f8052197c00f802511be26fc0038a03005222bc0d4865523fa01ea0d4c00714061e3c9078e29019206a200fc01f0ae506a61e992ca804b001c0d38a02803f15ec0d44017800e280c0c785490a9e00a400f8017004a1bf48fe922b018e02220d4c0071406069c0c78649035207c426689d3138222d4471843506ee4f3ca6481808af7197c0144573800e280c2c4818e888f05ac1a740078bf223dc223851d000e19241e993cf075622243d08195019211442968817173213e44eb455d89160c022a6d199236e0fcc7be4447805233bc50d443d870e4bb21eac2631f650a861d28498834721ac23f4007800e10bc014867507a60a846e485152b8e110c34a9199236e45948ee844d0b6a164c0d1820f1b1e084c94e8ff9107e00044c742a18052155c003802919de19241e987b50a3a0a8427e84990a860d0441487910302027c95242a1805233bc3da851d000e19241e988cd09f612642a183411052484c385860926b9068e2c98041045a3fe2003c3d326ba17e400380290c6618242ab8cef0c922c8c46888cd1132223c27d8383031355ec9e740078bf213f401486930d2a155c6778649000e287c47c83ab173212f49c68417139d001e29c800680530f4c01486ff0312068c28995cb0c12367a0d1c1890052201c501883b097a068c0bb84fd03ee14cc33886470bf2259406495831a61068e2fc818916460a8469841898052201c5018189107612f41e985330ce211442fc8de501920f54223843d000e06ac45c845f03450f5629986ff003e0f4c22880f901120f52223c9e708be283221ec43d08be23c4abe89ae887b239cabe89a4854300a44038a030dfe20ec25e85330ce2191c6c080c911420e9ca1684f724563874a0141a391e2560c4ae41898a9a15cc15080291076005c1e980250312068c21e84471046031a21ec5090daa0d5c92941898aba15cc34582a1107612f43248a030af624f42a288330eda20a4909843d03121e441e9868f2b961602347c3d3115e19541c084fd114a06020c4c189115234c44a08645873e44e22aec54d054200a441d84bd12e6069c501851112e614342ae443d9bb607dc21e455d92e6143c322454d8ae61a2c150802910761cac2ae854d0a1e1d422c0c54510521e442c0907513ba0b1440f458191861a3c2c04655915e24a483a89a48abb1bfc25e801f002e00944b9922b02de2114a0180c70caa157439c8a030a8a20cc3b688c9135e24a430989a49193207c46488f10c26234a464c39f1bba539c44c481f917237744734581858a0bfa2b9c029054215cc30486ff1b3d15ce2c085731c461902347c8c30c2622e2223c6ff0a56153c2c085730c7e0f4c91584470caa2112345c57b00520a8437f883b0b0215cc1e9868f0d161d0439d863f034a207c91588450882195240fca03097a14344648899111e22e440f88cc9193143427b8a03097a07dc4a089e711f2147c5da853c9153230c0fb8a0c8cab195450689410c26279a345c68f00521bfc41d868b07aa143c70e93d48d170a842c085730c7e15ec41d84bd0d161414286864514051a2e3458893835e280a345c2a10af620ec25e83d326ba) (q (ReplayFast.packedGroup 6 0x86010801b11b5255e37386e103cd255625f8e8092a319c4229494d86f24ce41e1451984a614624a0c25324d2146615492330a3209f249ed20f0a8d24a6297872c924b142497c49198f22484ca5592290e1124461c98716921b14ac284873111f21cca13cc66b0cca079a13ac27504f20dba358c5c70d62079a187c313061e444a188d09306224202485d3012605241e1fb8463258a43c2055c2650155024e049804b000d23fe365945291f3172c92985fd06c123de1bc82c72b6d238e29288e291e31e3c43a88e79c12381404f86092011238e1d5920f110238a439180c90c9240ea29fc52720f1115628f92650a7d042e299842b0cca1152003c0070215237e0038e9291b7001cae448d5800e4c5a469c0072951234600395cc919b001ca2248c9800e5642461c007157922f600394229173001caae48b5800e53ba457c0072aad22a6003955e8cd3001c33448a5800e4b0a450c0072965226600392369127001c8d2488f800e5282435c0072969036600380d881d3001c0744857800e4e12246c007091920ee00393c88ff3001c95a477f800e4d1a3bcc0072685195e0038a4c8c43001c486461f800e36122eec0070c41176e00386568b63001ca054595800e50022c7c0070c3d162e00393fe8237001c08d455d800e4ea2153c007054d13be00392de89db001c96743ff800e4a7a1b0c0072521079e003858a8057001c01540578092079a019c05709da00cc07d85b080af13b41ff80330ba2000c1b58361048a0aa402b85950ba21fe414885da80af00cc1ff8057170913b61ff80330ba2000c122803307fe015c5d5418f89f614740c743ff80661744001877f049a163caf940a9977a0ca4104407b90fa1dac23f406b80d601ec5f3860f17d501ee30c8611195501ae6578bef0c263312019c03300d6000c381836b09e21c041ac84df0dfa1dfc054952509da388434c827f0c7e0ffc277855d00f611042ee820f05e23bc22eec5dd175610141788eba8bbb000c7208e51080a10cc5d1407b80060dac1ac827f17162db403d83f91da2098c72243ff800638f41ff8d911d0e08bc2ee463f800e1dc4a4d45dd97160fe4741455d89de000c6c4855d0ef236ba277c003045208cc6c444ed8dfa1c0403580a92a4a137c276848e8153001c00187030e020d641b395d309de162c2e480a9048617d2054c5e1015113be2be960887ff000c71e82f11d290ad600182b51caa0bcc6fd42b585e2384a11bc00307fe38f46e282671d2108ae15a8e82839f1a6431f40338066000c7268e8d04523abc27780031c9a03f46ea82371dd100ce0018e4d1b4600cc1268e8d04523b342ee805b039e3abc2d08163045638346ea883b1e0e4d7c5bb483ba1ea386a0e7c0031c9a3a34114836b06c239bc41d8f071332172c0e78f04845b000c11682211c7121060d38b4089df389427747f99d1a3a1c1fb8e828def08b410a8e6e8bb737b41fb8dea8b2b39bc73283f71cd115760018d8904c6369a03dc07b1dd90ffe001855d07fe39422aec26304c237621ffc2651b790ad672e8e871d22087c73f40a9815217d20e7c2ab0bb501ae15a8f09039e01ac6da80031cb23b842ca822f00660ffc97d8cdd0666270a15ac06b1b6a0ad40b38efc856b224c035800306b20d9c2ae83031946264c77041cf9dc2001c0e781bd00d6000c72c870306d61c041ac8367056a3c242e4858b0b4a168cae98f1513263c4474e827f05e2098c5f242b5800639642ca806b1b6a0ffc117803325f6059c0b188411dfa38543d7859f09163c520e7c30d000639640358db5045e00cc1b086ff06ce39ec19383251dc24a3c3d987af0b3e059c78a8efd0ff212b40e793a70b2a3c22035c0031cb20dac273836106ce13b474e8229056a01ac037806d1bee0aa473d8ee11c6a0c94148830f111e3c5c25d84a518950ad637b8857112621ac26f84ed0aba226411f82b491331c041b086ff06ce0c9c19285c72b011576001870106b21bf41b3855c9127000c72c87010dfa0ba417895251e2921ae42b86f70006396474e822906b21c0437e836710d615762ae952490d753ac78b800306b20d9c1818b91047e39ec1888c8e90af1bdc42b87f98006396417882ef0ff23c5242bcf091dc2000c72c85951d3a08a4760804107e23e8a3fcc48b1c291bde3fc8e7b0e02139c37f84ed10ae3bf4770889310d61bdc78b849d1a6d21ae77e81611c691fe674e8efd10d61edc3fc8ee12462224e1fa8ef6911f000c38086ff16fa5234973486b800639641148ee10b8641dc07d8df6907f15b4377483b86c20d9c36883272565208e23a84c7091d207e003828304fe024c93b47c384a6078c1da836f1d5a00bc038860900aa09fa0bac007076a094c16d8321286a05d4597951f00565674aa247b5876653fa345c36306aa0c02136c1c504d902d600380b12b7902b600380b5015917e65c8833b1741162616082c71829146600385ab12190156003805501111116009930887a70f4c2228fd708663f12222c4370872463a1e9d1cf1fc210d48ce41a98226480a0abc253063500f616d8f0e803f57a43a74017a0fe20a2003c03d003e280c0ab85f9002e06c445e852d02de14445b78399000e114c07d80f90316122c765871b03521a6422241a9802e1d3a0abc5f9002e14e40ab8db70361055e0ab84bd007b00f40d489cc82af) (ReplayFast.packedGroup 6 0x5ac30481bd03761be4702887510fa1dac2ea94ab12f60bac17787d105160a3c862869521810166304801d1202016404f8311136e37cc05d88aa8623252431889ad057a03f423340598c1224040df81bb04fa0e5c1ca838f136e22ac3b1896a803b007448081bd037e06ec4d98389124e016200ec90111be06ec0df8655281e0f042ba81bd002a007401381c10ee2022c01984410622049c3e1857b25ea0e5c97b814f095a1252220c1c1071e1f0c220492781f209f232ac3950ca924060f1890100460cfc493493f9c520a5c9e748218b0615d40df81bb04fa2084af1493980723ec495849318c62578a496c51d27f524861bb9348921306f488a909522fe1b5418b89468d730ddc280817e8d6f192ca24456b8d721adc2b548fb867625ea479c791105225521b8c37103c6237e19f891a86e30dc42ba8015004e161c46f8a110baa2312473c6b509e5237e3678127242917561c788de86e317540d38027003a053c1e088e706e20c42473c027003a053c0de95bb0881237e0e081bb11b30c0c3bb83008bab15f42c386ef088206f42ea832a912b14ac44a48cd8c120f8244ec52b27ad035e1e080d6912b1cf473a48918a3e4a821eac17107a921de7149505279d21ce47187da8def039473e468f8a4e378a303c4fb0a8113ce089921485370a6c14b910c89bb147439144d188fe22721eac6ff077e48d20f1c1e30ee2022c4e441e3804624e43b880fb01fa552c0de81bf03820f544d981e3034e066415484d1064e1102268c57d0aea0fac2f681bd0376257c15b841313fe130c8668fbd2026099c887869322d1104e25684ce83c704a43b8801d01f606f40df80270382053c0a681e308260c9c36886eb09ba23cc2688a1688270ee44798413056e257a209ca170736104a268c5252a261e84444945d08a50f561ea84d11365137e28b893089a306f4195844087ab1dc407d81bd037e070436884d103c60c941b886eb07360edc4d98a1711e60f544af44d19366110619a89948827573ca8943d5856e481475a431189a225a419d898a861f147c15ac383281908661878310804706ec011835104320704180811306061ad415a8123142203bc462422b8aea1dc4aa5857d04550ad610c81bb00460d440e086cb060508b60de81bb25a6435a115c08b0bd9086601183ad132a0ccc4bd41cf8c921b5414b82932019031e12888768097133497c4023818e008c01380150356049c2ba85870dfa1b3c15a897a8047086406383590dfa160c2ba81c10376008c3b883c906060c040e786b50226048c07e8237127e03bc44a40238432031c278835909be1bf42c18575038206ec01183c90602073c091822d0456012c2208229046e36f44968e5108723902115c5750dfa160c0de81bb1c7a3a740e7822a845b24840e081bb06060c0435a8113024603bc4484219aa96031c10c83590dfa07040dd892103560c0c1808777112108660de81bb04323a3471e821b1cb908660de81bb045a1bdc72640c78432104c00a8023003a06fc0e0838d06de0224063802f0c1213ccae54219843224e21c5c7230cf2150a10cc219071606fc00e81c11b4a0dba1c5c3c704320e2c07e81bb0c0e0f547df86078376099c13290d6843308643b8891b070e1a3a10cc3c9037e07041e3836f037606f410c8606871700bc91a838707161a3e19e897a8717181c48d838b070e2314508868f0ec7140ca918e048d1f25fc04581a5035e140c4b688d912ee130c28f87631c09181e0de81bb0486246a2eac1bd003a009c0e0814f29c2054a2bdc1bd03824bba273c7912426239a26ec39f074223ea268c333066a25aa209c16f0dfa0e6491a43718afa06f42c381c1064a0cac1dc86ee85ff1f6c268930e85ef1bac353427b86a20c9211cc61d04721ccc26c84e524a60d54303423986a20d7492984dd0c0d08d6373892883e3198439a41cb83f64a02025c04b0882031a026c04d09d213cc6f48b2e81db03b47968163208103b60ac815d1e4101ce15786210551013603981cb075e0e1c1e4804d01da09eca2740edaa22013603983af09ce48841c3923504a603b490481dd009a237a076c073017e072c039827b060e16a407683af0c7a03e42c840ed80e60ebc12983872652139c91a87a70bb603e4445407389ce0c841d7922104a60e1c916827d03b601cc46680ed26f501ce1c3825304fa0ebc2738fa70b564ca491a8669111601cc34741cb84a6139c1c383af03964f9c597836e83970ebc12981cb24120e1c27382f71c020dba0e5c4e70c1200bc190827b075e0614129898f0ada18dc2d180f90552072c11a935b28fa01d420e8231035e06941648ad3047207c44c942c988263dfc48485d51ead08e65c98bad15a62e9c6ff8ba4846b263c2d182348397094c1d78387131e18e407c82a90b4615b42c684e70c1200bc190804b286a195c1e4869504f6192412f82e90512072c11ac0fd22ed072e2a984bd078251f420d8231046a0b243e587af039621cc9c5820e846b0dc45d48ba3174e117c17f4231846a15ec11882391e6d08d6114823504663cf24c9cbaf175a54e4520498f875e139c304802f24420e1c91a804b11bd139e1c383af079206bc27884e70dfa1bfc9de8748930f14b43234973873a0adc90f442784b6109a4b3c61912992596a35845302521924a24495d897e150246dc8f90e61))) (q (ReplayFast.packedGroup 6 0x26b44d9c9f30a4a0eac37d8135135e06b428088c6935f05b41e883cf09ae1e8c0c947418e82237a4d6c525075625964b280c9032a437c3d086d1111252b44bdd37329291d06509874112f626162928a1892f71d044c2897a92d727a44ea896b2769261637c816d07a20f3c28183850fa61dbc3c788750f3652ac842870925421ad44c28159133b544c0c9839f1379261608981592a26261448f899c8e831be40b683d1079e25ec2818741073e26b43e9876f0f1e1e6ca558159032526b62668523066a27cc4cb899588ea1bac98147418e8226d24bdc1ad118d255e3049246928f0e7c2b38561110a1e6c75a936d032523e629288f892830f2c1e691829237140c27f88b6922f183c70249158c1e20da484c08b22ed23e637c83d1079e135c3e789230eda2224a6a867b0e4523461e883cd026a12a2462c38725a1230e2999460917b1b1409340e981d2067a04ad2cd02460b6c1c8811f0602000c94a8095117a161c9a248bd85b6047c99f802a91730ed40fd82ab06c6308a19cc3390bf122d69078881127d22be15f8ddc91570b6c48a48a98c621cdc9e048a5879e0f443b7420d870a0832450c50d01de43e4089887d29164e8244cc333066a326a449c5090e35089e7ed8226911f143c2ea486b8b4617ca40fc65f0c621a82268c3b3071a144c26842239eaa088c88a438b8fc220043ed88810742147427d838b12ed1fe61de92408f87038c15647a98c1e26523bcc23b128d005600a89168eaf00544a044d1802a13422c2c0150b09175600a85d48e33005438c42ef802a0bba049c015012509e600a82788de300544ab46cf802a23e2145c015051505d600a81748cd3005440f40ad802a02b205ac0150169001e00a80068bbb005445545db802a23422d8c0151185165600a88bc8b1f0054457458b802a22e22c3c0151169160e00a886a8afb00544544575802a19a22aec01511490ffe00a88a087b3005444c43d5802a224a1b8c015111d0d8600a87c281b3005406c40e9802a03a217ac0150ff10a9e00a88c4848b00543bc422d802a1772115c0150bb5079e00a85b083c700542ca41c1802a163a0dfc0150b15046e00a811a837b00542ae41bb802a0a9a0cec01507fd066600a8360824f00540f3402b802a00aa02cc27503c9008e786826128350076304943e802b15f42ba81bd002a06ec2b98213003a17bc34c8015037e06ec19f833d136625ec9048022803b00540de81bb003a087411490c4804f08741148f34803b08b400ac3d906e208ac00e891b03c6160c2be81bf0b0e07040d88171281e091400a8059072e0bac1ea83b70332067433986f11211005600e8245002a41744d681bb21ae15d42c386cf05ea25ea00ac01506e2009c4d68126848b08ac1b881b1048a05c4115891b03c606fc0e0805907620baa122c22b0ea2246c0f181bd0376091412186990f510bd617a917c87b3246c0de81bb0eae0f621b8c91b03c606fc0dd86548457246c0f1837100b208aa1b8c1af06e226ca4d6c91b037e078c91681bd03761d5a00ec91b03c6097c00e49a5875248624d0d5971c750f660df81bb07b2008a1b8c1ad06e1267e27c859889d30944a67435f86be13a4399493988663f2a205c09112710b9e9f682e723ba102c7be49998a721d424cac4ff1299264e28284cd0aa9263e32f944c92db2204907852512da064a4c5c38f263d25fe09494e292ef13ec4a6496da6e23ad225ac475098e12d24b5c5272a5925a61dd82ea81e707f407982ac8e5b4c84105872c863f0c7c18c836e92c7040c02e8752801f0174048800e82230b8408841f383e6098c650495f88ee37d24adc6b5286525661cc95f6929316942d18712928f01247ff42ff873e44e417f90ba928305cc2ae8b2e91e723cc23f49318f1e249e0ac817e922f0ed412982a9040a1bf41cb89170aba05ccaa14917872e1bf41da8253165e4a144a0490d86ee4a62113c2271f75240e31793f284eb000c13a48ff8a1e23fa480c17128ed089620182248eeb0ed43ba48fb800642fa347c5050d1d237e282804a84731cdc11c46b183821ac246dc693248514fe263853e83e30ef40f8402180260082469c3ad2501208e282882286d7144c731435986ba0daa02bc5a700ad00a61ac8028918b1bf4a2a48af8dfa55ca455c89311a521ae1dc88ae90770054a8c40978b46025a410c3ad2a0d1f0e1dc886a86d70dac41d4771a16e2e3238cc52f12ae1cc22eac52f0b0b0e341d984d08af711d426484b289a31cec46d858488cf1bf4ab244418a5a5432188c7370e310bbe3538671084e1fe2147c47909210a2e39c890c80b30e5c498401d9202160c2be81bd037e07040dd801d00b20e24af1827d0c1200bc147828b0c620bac33983c512be03e415dc1cf207a0a448a0428b871206fc0dd827d01760a2a147c1bf03821bfc1d9836e851728440df81bb071209f404f95e30c1237cc4624059920206fc0dd8059241223ec4d94059803a24040df81bb00b20a2c1a8827d051e03f417782bf05761dc448b42ef92b60b1c3b88902851f06fc0dd827d013e182431881bf037619544628df314210a2e304802f037e0704175828b051d0bae37e9562851f20841c788fa851718240df81bb0c62195446283710516258c4ac8df31c0a027c43e827d0ed60e3c268897a851718c40dd81bf0caa28441ce88c506ee) (q (ReplayFast.packedGroup 6 0x25ea061c0b3018600aa1a5c7270d9d025693e84428013002404a83710696130c4e593f1112d0dc625f89f28697144425f8a13143227cc45685d512fa0cec4da42ef877e0dc204ac009112e13ec37c816d0a3e22943cd889f02c2151a004c2ef0b0a181c40c8009035602521a2c475117d025637d84fb0fb2246c27d83d1079e1bec28e9297068a150441492130e120d2c72d85670ac2156c19d833526b21af2004c60710321614177800913ee0e6445988e9012a27540d589371352048c19d8974827b1ad448f40958df613e43ec4009801206ac2c240099426181c40c858505de025446084670a3a1bec1e583d1079e002409e84f90a7a209c41487d30ffa10ec304895909163a9a004c113001204f6456833b12e100360b78faf27d210b408d400989f2116c28e86fb106e159c0068009000a15842a0883510560cd419f878d0dbe21b43bd878b00fa04f40b448c18c0e206437d8585119623044d148cb8dfa55942c240958b0a0e6430388190df602544608937134502562c286fd02de2e3440c809509f2278204ac60710321bec3ec8094918313e43ec891a8c0f181c40c48bf89924c0a45dc6eb097522b609188fe8c0f161430388ad142628642c288970a2e05bc29786fd08ea17544da8335132e1bac45d8129097522ee1cf95a309f22e344f048b789924dca459c1a10b0922b617789f2914f145c49146079032181c44b489f835626d244bc1a111e9223639887350cbe1d4240cc04b14011f661e883cf02da147c94b4585809622fc2c284fb11961bf427c88b705de23e445d477181ce1dc22c2c04b117e161428e86fb07a20f3c3ec8819034a22b23ecc04b117e161428e88d10fb2223240cc8191119161617788bb009622fc1e883cd079e233c29788dd111a05b428f8897115a161444f88cb0e763b7c94b489f919e0bbc45d852f112e22b42c2804b117e2374446851f114d161602588bf09ee13ec2c288ca912f012c45f88cf11ba223417788bb112e230430388cb0e6e50f432f8351047208d42d846078a3e181a44bc8cf11ba22341cf804b117e147c4598545104e20cc907876d032a032446e888d009622fc3228897073e147c37f82ef11764ec444f82bf07860d1c41b84f90ee222da459c2ef1176012c45f8461116613244a048dd834a22b43ecc2ef1176039473e87d891a31bec41b48a78df220da303c16d079e0f4437c84fb0ede20a4303483787a20f3c40cc16d252d0bbe1778135103204dc09488a69033068417781ab026a025446e42ef91da20641778837034206ac46e483791da0bbc04a481985de238404a88ac89a3143c2c242ef879a0f4428d84a910321e8c0b6883703264a24a89834d11a213e427d82ef119e22b445b88cb0a661342177c193074e0bbc0d5899c85df06ac17749238a661612177c9b9131a252c4d1839906d60bba476c04b117e012c476804b106e06ac4d548ed834223b248dc1a111b9229e44688a7121f14d4072938e91e31ce492e404b835e012c4da48e7a956140c83d48e1834a2232468c3d1079a270244ad4970bd921ce90987912956239c87c45278e86207225ac5270969219647188f089e721cc322404b89e6012c4e589e110ca286437f88d1034e142c44a88f51426281c0d6839f11c2231c28190bb121e24ea432c86511a3012c4e581a70aa623d434788e090cb13cc4f0804b1396069c47a81ad118e23844328527142623444df49158d96436a470c9f311c220da487cb8d017e2cba47ec03311f32e343b880e1101d2196292850310c923464f08a130e8639d2279c4f3140e23e4468873d0a56197cac7855491f313cc50388f90a0a23443a192f890cb0de41e783d10df605b43e7887d0e120e843b7879b0ace156c733833b128e219435e48f9834e286450988f90a4a23d247cc4ff11ea1bec1e883cf02da1f3c3b788890f364f3c71488ef8c922396064845291c313044f948d1898e234447089f9097a20dc0d388fc91c3131c25e89f3106e23842a98e3b11e9238627984bd098e27b40d3883711dd23464e184c7136513ce4e184f3097a131c41b89f289e7270c0c6842f035a13ca41bc52311a24a4cb0847d9866a229a279c4f30fb2231c509850b130a20dc37d8a18906f14041bb839f02da0f441e787d3126226ba3ecc4f313ca22dc1bb87d90a4a142c4f447d9873e1f641e187db241e22041cf81930252142c4b5849b136d1f6615f8953058e0b14487892f072e1f644f49553066a26423ecc3bd051513ce02588e112360de402583cb079e13cc45988b72496183c22e87d889e70e7c0b6804b106e183c27988f913d113ce472839f009620dc307816d06f21be41e883cf057e13cc42648e5873e42ec02588370c1e2452279d21d0fb61f7435a87d30f22148c0bf84f313a920de1cf90bb02da0f441e78923129a149415f88e5106e27a448ac953276224ba41bc3cb079e117441b48e5929e27449d8892a91c30f2c1e788e111ca223422e89148097012c4e1c1a711e9228645086b524c649f430485d925492476a2c8697082d025619f83350676247447a88c712fa02544cb49c1914a204c25447418d6a1c2c304926280971d04266850b009526b609491c6809728643a0804b0e8e26d44d689e100961d043a189bf91c61f6c5038645127626f631d83e080971d04284804a936f399c4ea49ad899a) (ReplayFast.packedGroup 6 0x15b482549b79ea205847944677936e19da2c8c3af04a60e2492389a90b2218f24dbc68523b219fc8ef46858cf61a148ed49b59f120a02105c1d3276e48b2104d3d326420824105946c936708747a24673a82619ca4d7c5c508a526ae10e8f4893530a0c2d5827c934713ec27c8c6a863f050c277831e933b439471f86e104f1215e29786250c6e215c378928c93375324afe49978b8e107a4c8c6f11251176e28985da931f1bac19546078a5e181a4c6c11715f526162d385ec92d3094c4b4491d8bce1a7a075c52d123a079c07595fa93030e5c287852d285e1994335819d0e3621e4474466986c619a24bec2830502013c277497b8cbe563a4bac51f1b9522ee98084ba87ff14bc45d435f8a2e0e541ff866b12b223a41a5835e92e314bc98d84590dc21b9c21588e90bb5258642b86569133258444c8cd692c322644b0496b8296050c015496383a648224b0c33b191d257e19a8cfa92a70cd4627432f89060b6c19746278c72189c093494f8dda1b946d440b9875202e24a6c14703ce13bc04e494b83aa0142074c3bb01d11ace980894a850b095c142447b88f61aca4a5c4b3097612f43688834928f0cec665494185c20baa49dc4c9079524c619d8b1a925f3b2c4ac86310e9d24ae990820b0f69249e13e82810b463c9a48dc47f196923fe0e9922d05021c3c9db48f5a45e5792476c2e1005523a631b8625024d239e27c929a8aff15c42bf487b956a0bec52d48318fca21ec418480d8eba2032470c4fb0a8649349df48dd8f22482a46cc60f0c223042468c33b1969218e2cb87d58d7a218c3ea48cf8e024a12465c70112bd231e3a987a4800b00144b1400f800a003a2b5c0050ad51d7e002875e8ea700143a9480d800a20323eac0050fa91d5600287548ebb00143ae4759800a1d6245fc33519d522568e691cf0b462252459c3351895054ea1a832102a5229660e88611a8921b61bf940c90a732cc23f8ab4903313f455c47418e821c22408c0c9131d1c1e919827d0a320b8c13a4185a76e1a2c35a81852ab21c1a3ecc1290da2201c61d47d3aa76209a3e7c6cb09291e8e1c781d305b623623c2c77706051cce1d082bf240e436200ec4fb031e00745cc438b857e0e2c42646f7857e0e7494d4569972a18c4a5886c307aa17742ef869a841b0e1410695f90cf657d22b3c05d019615963c892130ac300141c28503295606049258103006e401a2adc2db1845135e3179510894f140c3c788751c5638121e8c38b29a90f3e3688806879b2ed4761437186ba3c3a1a6c79b110a3ad4a89804b8da204a4403403d875a00f2004c379057e214a002c4d710320dc4465804b000a002440c84fd02d60f441e683cf136a135c4f9851b1d024a5c1a688270df2204450984a727861b4450386a7057e258226bc005136a135c19a899689af1bdc025434d80120ddc40c84fd02d60f441e79297069a4a62249c78f104e21d4704946f0a850d1e1dc86eb0a8d012e004804b000b00140d288f4854f132445040058012206427e851f054e0d1c00287d90a821be41a688271052568c9078791025222fc4dc8135210a4a844fb89811336002e3758806800b0a9c00286f914250016153800902d60f3c1e8881909fa147c3e7887d0016001435a90f91425002e40c851f054e044c3e98a12800b002440c84fd0a3e0f3c1e8816b09ae1e8c153800506ee0df41c289b91302247c950899a800b0014004816b079e0f4440c84fd0a3e1f3c43e86091c0a0a9c50940058012206427e851f079e0f440b584d70f2e060404f84bd0926229441487cf10fa0d1c1539283000a38144f28ec30f0a282a002c009103213f428f83cf07a205ac26b8797030222944148543054e10dc4f280051346002c1d18991123e11fc4b8400b8012206427e851f079e0f440b584d70f2e05fc0ad89ae800b00240b583cf07a2206427e851f0f9e21f487c88a51052150c26b8797030210dc0bf876d0ad2159c00285610ab6159400595b6868f0a9c40c851f10da002427e816b07a20f3c50e86f9070a1f4c26b87cf114a1f64089879710fa20a425e818121f21c2c2a1809f28de1ad4304932b13d10a9e40c851f001213f415387d90a820d341a388292b461e4449342a7916611d428784bd118e232c29788cf282a1ccc4688929046a0a9a468c6cf09611cce297835106ae1ccca098718919f14bc23a850f0dfa1c4c92986c706a20d5c38c94110e65232e4368a18918f22fc463404b82ee012c0d848c790da26d439d8a1891830ee4a6548bf831a00240bb804b1b8122ce4598371103122ce4f98009103213f43ec834d1b7110ee25e843a90db206428e800909fa0f441e7940910521bec0b59297097a22144aa89f30796206400484fd07a20f3c37d816b0a3a4a5c4368797068205940bf42f3910a0f2a005c2f31c56002a44fc1652405225e1c685b0911b143c0ce871290db002440c84fd02d60f441e786fb0a3a135a41bc4751d8d1ff637e88f88fa700240b583d1079e239a2ffc7372ada50f21afc47b27490a9e37f873306be0d4415384f50bfe494a3c5c3970dce1bc40df863703ba4c8a11cc65304711dee0728dbe8c0f1bac0f84585857e25322a3c53311190026004881888cf22041e5419f8a62079c0cf409388ea261c212926101264a92004c009118d10ee9fb910687971c8c39086490da2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150c413920f1d0a0ffcac3865f11c90ffe2a188330eda14e43a890ef19f2213467d40eb81d631a407589710f160cd4457839f0a3e305c6728a190fb6483c23a819302520ffa457c78b01d60cd42c78ce481d71e2c4b8851f09f2150c413920f1d0a03ac457873721de313a457c0eb12e2147c27c8543104e483c3c58e85073e064c09488330eda25dc50486eb077231fc19d8645115d28265ea9139189925de075878b12e2147c27c8543104e483c742858f189d03ae0048539046a1e2c4b8851f09f2150c419876d14320e7c19d8827241e3a140c9812901d62fec37583b9115f496c5f640eb92e21e2c27c9587073e147c2a1833b104e483c7428193025203242c78cf9115e2a440758c8e86bf040c00740eb86be03aa4b8c00916920024584878b001225c44bb84f914122bd44c48b6694130cfc5b38add1332151425e84c31682267e2f5808b083d26661bc88292426512c384943b126126261ce8a1a92ef0e745b082bf16ce183c4bb49718f1600244b88989125314e411ac65f04721cdc2978929046a55ba4c4c52f12a650bc3248b6115ea28649ca868c92e31e2c004858f12a70cd4595478b8a5e00243c5959512a62bfc28f8543104e483c9508c4721de50bc32f899892a71e2c29c83470f1656543ef83a70a3e28242a180c9019a032c413920f032625c44c495c112a5262628f95950a86209c90789711052484c950898199b24efc5f94971a542333a4a9c25f2b2a147c2a18829104e483c9508cd9131233542b2886d1512075c64447df80122ce23c5cc5d0f1651d469287df00121e2c59c852f285e344428f86491d8620b43b4868d18111f7e3c5858f8dd6260211ac23506a2163c0d8478b80122ce466b8d110266267a257c4f91a2103ae28b8970801312bc0728e7d12a612bc004878b01d6068407284fb0fbe25365638c3310c23562075c78b001212bc07280eb034256cc3ef8c351ab625cc564478b8012039473e84af01d6068452f8691129a2db43ee92130f161c524a6c1a11aae2b144b98c308f170bec9258c16801312bc07280eb143a00243ef80e50a8f39f40cfc33519f9002607584af01ca0efc0cf894d153e03946df83bf0a72151c25686910ea243943c586490986239c69d80091a652a7e07283bf033e25340728dbf077e14e42a384ad0d221d443c584c311ce34fa257c4af18b9295eaca8d131a5e2a7c605851d1c5d285e819913705224592257c0eb2b2a03942578d2d07522156a478498895f0394075853102e214e41df8dbf0a8e12bc25686910ea234446958d2510b6183c42a91e491cf021c20c478b942e40da348c65f1d1503ae3c580e5034203ac1ce869114ae2dbc5638a5d155a14741ba82b711cd2dbe27e87df1ab225cc6194a5781ca068434880eb14ae2b1c55684f90fbd295e27e833b14ae1f7caf48cca94af13f419d85390e9e207466187d719951f7ea4795f48d231a443c5c0e51cfa254c075469181d64f0c0b880e5034239f46df878b08ea143c4f0842d03ce295c52e82b714321f7c3f08ac3155a1da440086130a8a1a4425e84c30ba2377c2108aa494af143c52b811316da1f844008545097a12425b6ca1916470cd45fd4a57873a248415f8714941b145c3a793c1141a3b2a075c0eb01ca39f444c40eb83422c8c52b8b6d097a130c0758d0896db29042a24a5794ae2b4a591c0e51cfa226452b95e915a714e455ec74f1039295e62e93c30f1606846888a9d1a4a18ac6044a4da0ea42145f14a4190521e44ad64a1fac362a223c5c0e51cfa2264072819f077e2534092819f077e03944a681db0216489c183878b0e1e38fa50ec1a12b65286e15b861912ed28661ce82b729cd1c5619a8cf887b7295c54f419f877e02dc05780f9033d0b4e1be82d307b51b261c986c90e29285e71f80c91b7e12b48eb468d8c261a32075c0eb1039284e0de82828d1b0ae43464a1181ca527c20b4a0fa7823b2c28b8a0d8b5226143204a0b89f613e46ab4a0992ea561cac64a078b2a137a501d26d0cb6114a259c9dd0d4908462968211096527ee149913691bb484c46e40eb88ea01dc20b80eb0d2e27ea4a7c38905b62314a2084ef0296253c92d4a018092011c345948493570e14a064223844608cc4d549ff819204a40c8472d8a5e43bc39640998132083a4fdd58f1bbd27e6104852d285e1734a1289e491bb47d446e48698c9621a24c2c7032a011c6629789848dab14b4a17955504f119ce85b852d08a6216c98086728ca7194c38c42bb85761b524fbcccb03462b1a4f9c4c318c527be0ae8f7c8437179c09340998132086a4f6c5a9061127ae5c8847f14951c661d987188437443410d915c93d34cdc2588129097a11524f3d2a1189d2796297872709750436038810c93c31bf44f049e38dd6234a4f0c50f1f5d2246566889116f925368018141033e10b44a649dd8b4654d24ebc4d9265d2756297942e93a7171c9b949cba16e27344e549d1899210aa372c6990bc21b9414149cf8a5e4c1c4c2c24b292e2612372c36304ae0ca43728126939b14b442d8453260212ec1ff86ed0ce5272e296845326024b9425d49c78cf64742088c143022110ae296845308a24dcc21589c6930b092c4c28242939333ec9228b66938f172c96e49c38a5e33c441c49c1aa820a0a4d9d5d7046626ca4dfc5a91369189e313935c9373) (ReplayFast.packedGroup 6 0x10ec53a843d03463112339d1d122b60a5c815443b98a649145864347a2c244cc148903081732c1c9228c4c80e3223c004c8c50ce602e403883470876002445d8d591692242c48ec4fb1aad242619d8a191211242e63481f706f2355a462c071068e3564339807111834fc45a448bb898634ca1a3c0090a720d1c45d401782b2005a45dc0b900e2151a396c9f90e59189e21286268127132404940958a1a025202cc5ab00b101c621780708ca71cfc32946858d0e1a12457c62d1239207e1c793b289d30ae4274433987820ce2359c3ad11890c6639b881e846b0c64ab441cb876a072a0bac38f02e900361fc90e0801302e403886730ad200240068539046a2d246998c691ab2130c359869515591b1e36086c7115d1ace27e837703ed19ce03880b901ca39f42a3458f867629ea004c00900e200340f3cd3308c2354a006c07103ce14e4006823516924fc46ac400d8dfa163c0b78517073211d4264800d1ae24c0c2e5844b069619ca2c7c1e7272d15a61ce839f1601079e05c807103ce4f0c0d08d59155a13f435941e781ca079c26484ba83cf03944e881e68a8f0cd467244bb88a619cc2e5890a80e313e4004845b017214e42a3858f00e22d0463188c1097634fc1bc833519ba0d1c6a082d3049207dc4179465097a2a9435a897689772d0429c82351a820b4c3c884bb0d2a227c55240718b1e151c00480b90ad201c44b193f11afe32144c48c33067e0cec5e788bb1995258e460807109f22da45848b670a3a262457a8963097a0f2c442882f146e075c49849639d2e256619f895891830e741cf8b0880e351d403845698172151c29c858f046a23049f88c850ad21a545634569867625cc6658c33067e15a45e7808b00ed230658488c10d2a28da460c33b12e6230458d458f8012117c22d8d3b0172002422f85470a72163c5b0833519f20d1c4b1458f8a8e002422f80b9133a2d842c78963a7e235f22c7c4f90b1e2b0c0b7833519f21bac8778963097a4dcc4f0458f98fe25cc61583350b1e33e24cec39d073e2c1a04dc09b04b9266607c8a068d230374070811a8a8f002422d80b913321a4407285471cfa239e19a8cdc8a8f13e407286b30a8d079e71f852d01ca11446df842d095a239c0f349998012117c05c80e51cfa1c524bdc1290af51ace1d0852d01ca114c22886b30c9210b40f38b99010e12f420c497788ea14442474909995e075c60c48bb8bd62422257c37906ee2aba21dc39d074231b21ffc37900390b4e28f88850f3620a475a93cf2a2638a42a086d10c9204a4064843a8173344400480b908b6342205cc0b905a62ce49f88d2c85a702e416980090a720d1c25780718cbe25ec0388452817306846888539017206c2108c3ab07fd01c62bd807124d6501a0a4cb3b248a336205cc2d30a72002449486910e9a14b423a857b0992052425886d1042214ec69680b90e422a74695882f1109084629680e508a210b498083eb237a51ac10881e7227600b40438f851b1645ba45bc11723c520961c2882510510b4e16988b7272e1a561cc851702de261434a800d8a2e1bf4229800d01f2137a25dc3a909762e62298c52d117512ee477942c81d750b4ad180c9025203aa1ffc52d241e22040ca8193019204a422993010c92520c25d42d39a22039473e81a112ee0ffc45b853102e2216c229930116fe504c32d89991a5a1bec05c8c5d19ae2a7464d8c092b5a05ac1694999872606fc38b4977801222dc22d8d090992284245bc3ff001222dc4bb8b311a2a343c23093f11a0125de4948008822304a40648110916f14c44948d0f08c23404072867308a611442e588b69253117c69243ff87fe24a400484af895e34924b1d5a3285a04a406489ca87ff4f0c00483bf07fe38fc2578d0f08b6341c0729003133a216c2568949082d12be22f8d1087ff12bc687845b07fe341a257c46108be34041ffc0e513a103ae296845326021b3c25d400981d60ffc4b18977001212bc4cc833b18d2310428f81d7190623845ed49cd8c1e512a4ccc9a316022c34585851d0a8623844148ae3242602eca25833b0c122bec19f945b159912be4d18b090a3e0e7c2a188271052483c3c88193095e29c24bbc96307fe0cec62088ad00124e5a4b8d0f90d52382470280a30142183430a880c92c70ffc62e44af82b2480a1ffc4af07fe13ec27c8d5709f213f455688ad0fbf0cec65643ff895e00241ff851d0a86209c419920f0eda286419f87df12c6561ca8980c9025214b435949638a3a150c57a8b6712b3266456e47df895e0ffc28e854310661db450c95f50c9203ac3ef895911ca561a4acc00912622306af48af48fbf0cec3eb85390e9e207466143ff895e0e7407580090a720ffc3a68b690a3e150c4138833241e1db4950819314320cfc0b0815919fa251c6198bcf23ae41b416d848b03910ffe00480eb095e0e743ef8b690a3e150c4138833241e1db4950819314320cfc0948cfd128e30cc1ff8bce8fbf14e43a7881d128d12be25787de90ab075c0d847df8fbe0e9c07589750192215469646958cb616c40ce869512b122be1ea84528f1705bc5074111a16e2732056c11101590ffe31882db12c6074c1ae82571c3e0ca437681be81d71e2c4b8851f073e03ac1ff89a30a86209c907819302523a1419d8c4f118231021ffc0eb14161e2c4b880eb0a3e)) (q (ReplayFast.packedGroup 6 0x484c1c383890d1a1872227c00900e202640d581a508960f5427c844f074e56a44ba81290192459414b91e9290e14c2227c5451052484c3c884f90c3a49141c3862914ca2374628444b8a8a20a490984f912c628ec5b5891716c9053603a814c87ab15144148791104e00241d690ef25da208421e83530712069414d8f0f13ed0a6e4ce84ea813301c427c80090a721d2404c84bd053617d4ad0899512560f5409481a5068d0f56297931d0e4e121a14dc09900e20a6a1a3c4c31682166466e429b8a7212f400489f3053614e43a487270a5e12f483c429b88ea1d241d989d513861c6407d8293868e087614d90110526402a04cc009035600240d2844f089601c400485390e9211d41ea892b043a14e43a487270bea11d42978573013226cc024832d13c915ce23a85451052484c27c86210cc908762fa8545104e483c27c80b9112215cc8ae821d225d0f5629c87490e4e19242a2882924260ecc1ea861d0e5a1514414921309f20cac42383270252052c0a183532b521b1c33281bd04fa26cca9e828287ab0ecc1ea467f8b9a5092332cadf1442245c56d444f8a7201c43a480090896275449585f50a8a20a43c8844f090e27aa227c6650a7201c43a48009076614bc39a847527d2073c25692012b1e113c9a286f1085a1b34a84802a83c31b3409281e08ccb14e403887490012112c4ea892b0bea1514413920f090e22422b9c5d318c5121e2b98f4700924fa4046444b8012069400484750a8a20a4909853900e21d24297803309f2121c30e867f1072192439386210d8e225c41586b5071211d44f283b30a5e199422580e101f603e44078719139e061c4a5831e8ccb11d44f2852f10b6114421686652616190c24b482ba1f21c243b4c37f144d19960a58143037a1994015468d8d8e13e42a2882d0ed2491467c868d17f519fe23a882a8ccb021407f4487801211d429c80710e920ecc2978033070e19fc41c866513ca121c03f80fb010a42dc228842d00562324a98825c8cff19fc00484750a7201c43a4882b876614bc44a81ce903f074c0de945b137e082a33fc0090a7201c43a483b3070e11d42a2882b0f1a14bc019867f107219944f28129090e01e403f80fb010a05a485b8451022610b401588c9103e0972243c83907660e1c2978719139e08d403a81431276112c06e880f0056121c185493b88a203fc21681bd2b8520e61d9852f13aa4fa441c83e50e3119fe00484750a7201c43a483b30a5e13e48ad867f112b1c9c258467f8a5e27548e880b90cf619fc44a4897963a068c51c46c78a8a20b43b488290f22265c3468ae50346288a339c60f0c262bda314ca6520ea2f5230eca710346310c48b8c3e87ab278c92d866b2849073e8ad852f13aa1cd48e886730526374c8964199834641d45e940eb89f20ea45cc8649128645949f4829324da44da038c00903321d141c686fd00e212f428792530e2e182430e86290d82225c0178faf07aa274c35140718012066407580710d8e116c63181ab1a8206943a284f90a3a0ea42a08b99105219243c886a10d4618c430e88970b92073c064942d15d641d451646c7801206ac49d8009033201c42a288290f221d141c684f9034a143caa692530e2e187431486c1024e253c27583a712ea0324363494f89f20ea45cc89438c921a8c9f491650bc2507c4fd493b801206ac004819900e21d1427c81a5118a151449d88269137226c0d18942927706943a2838d23ae143ca6d8717091641b41e5898d14490666075807109f200240cc845509770694b0184bd0a3a150c413883713e61f5c2618b3e833303ac0cc845588b6117c69d419989f2066428e8541104e00240d2845507962d8222ac4f9034a1f5c58484f90975077e0de88e905060a0412b84ef03be049a0ccc009035601c407581990012069422a86fd09f210ec4858a75075a068c62295110d96247c3048637023a0494017894e8d9f28ec0d18b1e8c430e9c4f445f7952a41d45ff4455801201c40758199034a13e42fb92f1265a2da492283a708aa04a467e89f72a22188444145f7834a13e49f485f7074e2394a1645f78a8a20a43c884750a1e13ac51d87570346278458f842d0d96125c08e85df824a00aa0ccc45b08be34f20c8d2f11f29012e2a288271102483c5378b070172068ca898eb5009630fa075c009071a06443a280eb097a143c23a92532606187436781990bbe1a8a075c00909f201c40c8897f2a9a06ac075851d0a82209c41483cb0f2224ec1d485f6927714742a08827110224ea075cc8509f21d141c680eb16d125fe0d280088bef2b8c83a8a2489d72be483a8a3a87972204907852d0bee544c1e58eb4897714742a18827241e14b42fb886f2a260f2e275897e832301c400481a5032227e422f89d1097a0f2c25d49f98a3a069427c8543104e08444b1c96316110f2e06483cb07520eac58343cb897a14741e588890f4238a45b049d188be14740d284f90a82209c4408211160e272e1d4893a933b13e428e854310521e444cb87d715c60f34512499795e641d451a49638fae2d820c8c00900e206444b18ef512ee12f425d850f08ea261407d9303132e225a4bbc4c923ad03ae1d380eb285a032442d419180e206444b1c45f1af9242e6408b0d17be29d428f83cc832300240d2807109f215ec2648129085603240c88b68918b) (q (ReplayFast.packedGroup 6 0xbca0c6c45b031a4fc4552418d89f220bc16941878a3a13e42a08829105e069427c851d0a82209c1088a368223320c9df8bda820b10b40c3404b96d64efc57c401d803a012c1728008804712ec5b3401d801206ac025801d004601c40048105034a12f45b0847516ce28dc48b887d0ed64c0ca5581130832105c24a808b26d50416025801d004601c40048105076611d42649303039e1c9c8eb4105834a112a054c897043a492c5b04099987e11fc537404b813213e428f8543104e483c00e804b015212f427c81050dd643bc21589ff096d041627c851f0a86209c9078c851c520444a89404b813213e428f85431052484c413920f003a01c4004804b035602e627c82e30a3e063495080b9122e2992025c09909f2147c2a188292426007401180710012012c29789d521de0414094814b028609cc06490b708a210b4015808701fe06ac1e381bd20024c7c30e41058dd6201c0d5861c809714e43a48c85035610f402540998132008a00ec02300e20024082801d05c9041600480710046007427c8105046a06940cc84bd16d211d429783b30e7e3a3c32989c30bca285c07d842083330eb40d28b690a5e1cfc0cc4235897a14741d4854308ce209a082c009035600240388023003a041411a844f12ed08d600e85451052484c0d286cf090e138a0ccc6eb0e610416011851d0a8a209c44089ca803b026400e80eba6fa321200ec01d097a13e428f8543106e209a054c51f13cd007604c801d190a06ac39f90ef0469007604c84f9068e13e428f8543104e220475a86d1241e544c0948e2901920eac04c8829100e06ac3c88a7107aa0e1470481992872007404f805701fd026627c851f0a86209c9078077874e25ec0c9404b89f2147c2a1882924260634025807707aa29ca03bc91710da298a011c009004602a400484f90132008c28f8543104e4df403b40238046002404c8071020a03ac0d281ab161208d611a8387034a13e4171831f298e231211ac2cd046a0b92166c1ab14e2121c0cc4235831a13e4166843a81d704140118009013201c411a80eb08f60e1c0d294c716d111ee11a80eb0a8a20a4909847b0356121c0d284e3912e12ee9df8af4890f0e24a63447b834a2da211ac4f9074e25d406495a911ca285c38889ee820b151441492130f22008c00480990cea01c427c83c1093610f40d5823505ca29c40b6851f20ea0f5470294ab1c1243e437c843108721dbc082914c846b06ac0d2843d21de13e411a889716d208741d48b99031e192430486a0846b43bc0d5843d13ee151441388b522c9008e04c84f900121cfc01196030a3a150c41380770153069411a4077ac0612f441b40238046002404c8071015201dc172c1a5161101de00481ab001201c404c802300ee02a4172844f834a0e1c2a288290f221cfc24342e58e7e27da03bc0a909f20ea45cc864900ee06ac172407780ee4fa407d8a0305250b9617281a5112d0b9627c83a9173219246eb86d10a8a20a49098791277e06941e3882b043a2bd435a818f003a4fa4304844f115e17842ee926d05ca11ec3348292889f27ac104829301f626ca054c73f09f20634054843b09f202a41a3c2e303560c7e2a28827241e544c714805d09f20eac5cc8e5b0b7220a49098791248a04ac4a2897114c90b360d582cc85c7491462842cd8a8a209c90795131c52017427c83ab1732396c2dc882924261e44538889b025625c41ea40a98a8a20a439f84f9015206ac1e389f7059a491467f42cd89f20b343c888dd248a17da166d245152902a627c83a712ea23bc5cc40238012026439f84f9034a008c25e89f32c0614741d48e490a861b4441380a9046b130c5a040a9a41e544c09484b6804700240d582cd0a8a20a43c88009034a026439f8071004602a411a8387090e13e41d48b990c920f9403b42358a8a20a490981a50e7e13e444b93bf15ea2da40d2821d0712375c1d48b990da219249f4801d0d322704a0f8846843b0e143b440a980460b3400480990e7e13e4ad48129015227dc2a283cb104d02a61d682db294a02a4037807680470b342a28829242600240d283ad01321cfc03884f90046113c44b93bf10561ad457a838916d200cc6eb83a917321b44171814b02861d5c0de821d046a0c7c23d9441010a075431f824c843b211c1418699043a03ec12542e386520cac1b182e105c6080c1008346889f1e440d2873f070e113c243c4eb147623745b5444f875a13e46eb83a917321b4432488d324b608040a1852d00ee021407d92e30055008e0048099059a13e4ad4812900461cfc4fb8009078e01c404c82cd09f256a40948023074e25d42a2882702da22044008829075a1bec9e78f0f12da192414c82d105c20b8c1018201069e113c457822d037a1b9434f444fa4261e442278ac5277e0dfc529444fa0ea0e141be8bee8047084c1d6867507820e1c16d94a500ee1de407e820f06020c0c2458fd722b6008c8c742cd8012069404c873f0356113a082c2cd0d5604143b387c8889f3214584851f0a8a20a43c88827110200241d6807107563ad4787896d0da20b6c11a8a71266e138c26c83d52472182ca5543d58346310a1a3c22d142506662a288290f22066204cc0090132069427c83d5097a12ec29790ef135a0d1a1eac009089e14bc04c92230c920ecc0d583d500e206941e485451052) (ReplayFast.packedGroup 6 0x79e00480eb00e2079c0718e7d0bcb151c68842cd8a8e333a0f3d39700e3069407580710012121c6ac4071835603ac0388b49059a03ac0f3407180e22d220d1caed07021792038c071155a339427e863280e30eac55684fd00e221bcad181a30da204a44038cac8bcb05fc08986cb123d16465179085162515ce55690851959007600e8a58869324742a141418c260b141a440eb828203ac004814781c625420a0c2cd01d600241dd80e329a2051c0a081a1034a39f42b985e50b22117c38a45e5801203ac1dd80e31cfa0694a688141028e17922b9c4f90bca24a42b945e584a606f49bd922d1131165604580fe8b232c8c0cf84f90a3a150c414879120ea0cd454845739a5a24b4ad6434986ea487c1a481868a771974a7d447b95e618645b14423876a4b42075c47b01d6108c4a942f784a61952075c0eb084613e4004857308be0bdc29d4573801208d45b0453b8a8614745b444e19596072c2b9422d876a05bc1ca8253017648cc4d488cf045a08aca2140eb9052484c21184e101d6002429c853b0d2a0baa2b9c33b15c914ee29d802288f703ac59c842381d6147c166842308f63b0c296d4dd19f111ee16684e10846147c413920f254233e4419876d1052484c07584f90a5a2734322833b08f62ff44568be088f720a4909851f104e483c9508cf909f227340048539072a094c05d86552466000c67d85170ae611eca5e892e8ae70cec28f920f2542323a296c51f104e483c95080eb19ae108e16680090a5a108a29dc0e70ae5108e17b84228a5b14e400480eb09c20b3429d82eb0a3e0e7c413920f032a03242b98829242614e43a890ef015a14b22b9c3b502de0e5412980bb0e0e49a229dc4e10a7603ac1668572814b09b4052800e8ae7002429c82eb82de039c17b8015141903061da816f04a6005417580c101b6037c4764561872a094c05d80c10caa48cc4d491f90c7a17f4aa8453b859a138407585390ea243bc21188271a5a02b400445318dfa05bc1cc83b505b60dbc12c934b040e08140df859526f114b66bf93bf1865138e1da82ad280a081408d40ad876a144490788812a9e21dc1aa8259040a046c056818a89c303ac9cb44bb94aa4efc54944b7913e1e3c0b0893c892741d461544878ce2104223dc397077a094ca1a847b09c200bc5978609016e482438d865703ba1b0c2ae447b877a094c42b8fa7241202dc0ee89608847147c2118ec31af911d6414879115ea41d451b447381ce4faa233c5f908b70cf497e40eb835603aa228d08520ea2fba225c8271052483c3c892a10bed0ad6842907517d903ae15a8009059a03ac51b844b16ce54545b4444b8a3a1144225845589f22d84595845f0542192488144518a3a113e216844b96c20f3457a443b96c60f3457b442d88962d9a075c2cd056a03ac216843b158a38b4563443b89f22b0c548845f0c6510b6075851f059a00242118827241e4a84a9d8a9081d70b3415a8009085a10ec228844f0a3e223c07544518a3e113c7168c33079a35f2227c51f18620f346bd443b801210ec22784f908a204cc2cc845f111e35f2228c77d19f9113e00493b11afd10ee21d844b81ce005221dc2f71afd10b628f83af09f2108c4138829241e2204aa787912542544c75a8253210a41d409486d117da201c5fd44238a3e13e42a193f108a90f563a295268747421483a8ae4868f1d1421e431f870a13e4249430fa10a41d45f842f382660e8c45b42e3904e20a490787912542421464842b580120b3415a93b105c62b0c51b830f14b90b8e43082e50a3e2bd215ac2cd00120b8c4a6851d05ca2b0c15a8a5c85cb21841c2940d18550b8e38284f901ce164404f82e3158e2b0c51b845f149d0b8e6f9860f16c254e46be42cd801208d6073866308a508461d782532211073e3af87f081d733f40758c32830f41d405394d8821b0e0c30c86f920ea029c3c787930e1a1f443df8fe481d71aec950409b8a1e27844c2809a80e3230445d401da10a2f9a004c01d18d20074075810d09ee00240388923030d01c627e807100110436086801d001206945a4410d801200740e780eb1aa60e9c28f81a50a5a084425e8d5911761bfc1d9847509a215ec2588d5702521bac37086e703264c2c672879b0666484c65682fb182e08d406e80e1021a001c3ab88d50d9a125211ac52d08ea12c4370845310b609e4366848e842300740e78d53248a0844004801d01d6356492b90ef19c9084628f8541105256a4ac180cd0196484c3c882fb001200744ef856103562ab20f3d3f103cd073e00e8c6900124df400e80eb1ab106669f88d3481d7002400e80eb0356063627e8aac830f06acad940eb834a2d2407593f1117503ae169816d0752147437d849b248a560c72d8b992b4603242dc86490256441c211876f0d5a11cc43386de80ef30e48428a6880e306ac558401d803a117c03b8c7f00ee0024075800900ee007403881a51612320c27c82d3105e06ac538407780ee007422f8071001235ec0d281ab08be2d841d384550a3e117c0c68ac280ef0074038800908b601dc0c3937d1afd061e0d28b6727e234fa03bc187034a06ac03b8198831b15ec4178129293901de29d845b031a20bc3cd937d16d201dc6a0419989f2063441788290a82147c9be8b68831b4df456341878356061c0d284bd075214740c68a37105e)))) (q (q (ReplayFast.packedGroup 6 0x117c05284bf05da14f459094a3104d0296599863319a1012e1508199008600240d084f905c6012c052426d858609b2052c45f0a3a13e459989a7075621bc76187d712ea126436888271052315c0648649241e1ef493a9513180604a40958613052a2e6c1618fed014a3252171cb3705da3462150c1ab03310a6e9df8c728333010c00482a103324ff45508d1f1a52255425f845f105236349098c9f122e2b4c697419980122b1c27c81a516ae0d1c25f854110521e4414d819905c6013422584ea85c720a43c8908505c62c7a0ccc1a509f2066214dc4f916ae0d1c25f854110521e44842907524260a6c14483a9122e14441c6842d061e1664275442d89f212fc2a08827241e005426a842c8753331c0268c2e853713e45ab8347097e150441487910752117c227890b02be0a6a227c4f916ae0d1c25f85411052484c1d489170f22421483a8389089e2c3462285110b3336e41a0817f09c7044c22ac6cb26f1113e27c815f16d10ea65b2815f19010d1e5ab84f91ace2aec76183cd105230843c89085197201340cc42a1808613e400485390a3a0d1c0d88171054212fc2a08827105222043c892131d520ea450f8a8919aa421422f87d7122e32246238cd90776038c12990030dfa15aa1d4ca9d09f2147425f85411052484c3c8853920ea42141d480e3089e117c48b845514ae2af45264455802a34aa227cc99180e0e3c00a88591a4d0ea627c851d097e15044148791210a484c29c8d2508be1f5c48b8c37157a317a150c51d09f2346454c845f1d861f5c1e6882918ae300c90983bb01c6245c9348d1d0c9200541508cd0868f147427c81a5075212fc1768541104e20a444087911d52113c1a38b2920ea117c3eb8ae708aa2bf2227c4f905da28dc27c851d097e1504414921305da2d8448b844f09f20bb45b0845f0fae2c221d4c1a50a3a13e41d48ab51462117c76187d7104e29ac90792a12a762a321d4c1a50a3a13e41d484e3264e117c76187d7079a209c9078c7116a6293c9508bf68753069428e84f90b3216e476183cd10521f4c5778791009a0ea22dcc1a50a3a13e45a887d3264e15022ccc51d09f2166422f8ec30fae209c4148b03241e1e444379513210a1f622ccc4f916a231bc993851d0a8256a46eb882902521b443c8880710a515aea7681528a233334643804d1869087610e924a863f13e425b813325421664907845f1aca0c7c55a44e396a613e42a0882711020eac922942d279e33a454680c90c92117c3eb83cd1896222c5fb44b799da33a44d58a8c87ab359455a886118350ea68428b1487473aa459540438086068400480430356346c69684f900950d26211853104b20ab406f89988423002468d404b85da2ce2021c0430012012c54e81a5158e2d5c27c8211156e12fc1768541144620a490993bf075228e2025c0430012012c1a484f927fa55d42a088290f22421407183bb02e256b4129926919361e9c1c7932904550d260d2804b808614e40d8800916ae0d244aa83a3075220a43c89075242613e4108804b061e30d4421844a87472554414879120ea209c44084f905da3aa41088ae707460b6c1c3843d1d621d1457b434980120d241d4c38d07a90d26108813c868f0bb47548a2885db0eac6dc404389f2002417684f90012010c1a381a527fa55d42a088290f224214ad695e919350d1e27c834716ae06641d48ceb16a6346c950879b0f22536c48d434789f206641a48955104e20a490787910b02421459c834716350d2668d82f7875a1d1463b404389f2002402182ed86920bae5388ab702be28da021c00900860bac17684f90a3a0bdc2a188271102129c75481a519ad129e0d28d1a85d713e45ab82eb033306645b442eb85d60ea64aa8827241e2204754858116550bae6758b531ad24a84907831e808713e4004804307520d2417543a989f204f44aa88290f2241d415a95ad108630c209ec8a51ad1010e0048043027a0d260d28a9c827b04f4176c1a51a5904f628e84f905ee150c176882906820ea43c8921302fe320c62e908521f2044c09e8c4085ef13e40d295751a5620942a042ed8a3a0edc0b885390a86126441486490f2242140d2874d1a56326ca1c82db04ea1a82021c4f90012010c175c2eb157629d40af8a3a85d728dc0f3c3ab1b722ada021c00916ae010c5b4800916ae010c27c8199990a35ac0afc3a71b71010e27c804302be25545a9415f90521e44842813196ce213c58d4043833213e41d58db90df605ac6388d1b13e235a40c587f3063e0e14442879b10520d3475a93cf2a2606542a08cb5123616e4326812b0262032c14c815f02b61e4c3cb87d101de21fc176856b28de010c3af419989f20eac6dc85431052062e3c8891b109e35a2075c7db094e539a056c33b0bf901c612c83550a22062c27180df023500260f381a1096e03ac2a381e700e2002429c8199015a0baa0ccc4b703ce01c40758539015a1d448778d5907420bdc60b83490c3235545a584610331186627d90bb1aa50d2607580710a721d448778d590692002217bc00902de0bdc00183210ac102b60f380eb001208b43038d59182e12dc1d081e701d600245a480ad0fb60ceca738cad0582156c5db43498a3a0d243e98b48896f01c40758d10802f13f428f839f096e150400b95a28c17421464945fd866a322a2fbc4fd2489) (q (ReplayFast.packedGroup 6 0x6ac68d409981ea0264054429b88fe2a72054c4f90a3612fc2a088290f222a748428c9a8133069427c851b097e150441492130f220084004877d09f20a6c1c484bf09f2531c04c815f0152117c58c40998132117c30e429b88fe0baa07ac0210012129c07a428d90f215f20f7c6370c4a162c43c8582835328d48428b1881eb03d40cfc19f0a3e2d4a0cfc4f90a823b0c0ccd57526fa4c9a07ac4f910521e4402180f5162a11fc51840f58a3e1df427c937d10a603d40c2cab9210a32da07ac9ab156d010e54c90851929008607a8021008613e40048d6b0a3612fc2a08827241e58440d08b6881eb008407a8ac682af14eca94883b0b0d03d60108043001203d46b584f90a3612fc2a088290f22008483a8c3280d3146c25f85411052484cacc86f910661db44008827073a49fc0b1815900d103d607a819e82a7151425e87ce81eb251c6b584f90a3612fc19f8ac70a8220a43c882db071e480c089830103a62f3a034c6bd10ba1d5416c8753069e0f7c0f7828d00d1012e1dd80f51d3614d40a94021808613e402584bf106a1b7417680210332055c0c281a1165506160cc80430042012c0ab84f9097e3a5c419876d1052484c41a86d105da0e840c28a1929ce4efc16081a905360ed429892808537068458441a986ba072c0d08ade830b066402180210096055c27c82ed03422bd20abc4f9097e3a5c4148791106a1b740ab8b2320ea2a420abc4f9097e3a5c419876d10521e4441a86d10742055c0c28a192272539c83a8a6f0582072c5244185830a0a6c27c84bf106a1b4428e8a5f0352117ca06833f05c617045bd429b89f212fc74b882711021fa4615415789f212fc74b88330eda20a43c883a1106a1b440ab8a1929ce41d41608a4b039629c20abc67502ae06140d4c2db09f212fc74b88330eda0e845cc8649105220d436882ed05d2297c1e1833f05961f2c42f81a90396138451e8b7b06360d5475841a994be13e425f8e971052484c41a86d317ba566438586150d79055e0ab8185872613e425f8e9710521e4452e84e32405055e1d084f9097e2e6474b88330eda20a417683c10a72297c1e182970e9a30c452e8af5105e0394819404b8042010c00488bf0332010c004804b0722055c3ee9213183a4efc6b4812308a9055e02582db0742055c0d48c71183a539c1608161030a1b44afe9305110a484c9df89db068d06a61c8816f074213e45cc864903521bf41a48c70835313e474b8829242620d436883a10352072c19c94e7277e0b045e041a985362f5a025c1a907521f6c3ee88810f2257f402586d1067e06121d4c3a918e22adc19f8165030a1ae4368899a87530e8427c88351d2e1b4441487910096072c1d48a5b1b5629121d4d07506730cfc5b941a989f2055c3f088011d2e2adc4b982dc830b072c5df415794323072010c0210332010caf483c115a500860cc8043001200840c283a10a3a13e40d484bf05da20d45cc86dd0c9233e419c845f0fae2cb40ab8c508353075c0d4433986f2503438a41a98a3a0cd425b41858332010c0108009030a075c19c84f9097e3a5c41492130f220e845cc864905da0b6c1c783a9067e0ffc0e99551060206a453943ff8cca055c5c343a9897e3a5c41388810fd235ea19cc4f9097e3a5c41492130a3a0de4a06818f2b320cfc30486b52c163864524418583ae0612116c2530ee9061628e84f9067e0ce44148e971d864c9a010c199008600240c2802109f212fc41a86dd05da08b427c8e971052484c19f8cfb0176566435a820b03422b42116c33f09f212fc74b8829106a1b7467d819ba4260de4acc870b0d6a182470c960b147d008627c8185097e3a5c4149213106a1b44176819b01760084116435d83422c2a116c1a116cd00861c783792b321c2c35a860926f20084141897d06ba211c03a925a833713e474b88290f220cfc0cd838f158a2f341bb92030302074c089809f2925066e16d8e971052484c41a86d1071e0e841bc95990e161ad430481c92a2e0c0cb058a2102e20edc0cd83ff03ef23ec9404185917e061427c833f045a0ce441481f71d2d08b61168c70830b13e419f818503ee075c19c41f7874214741e088850e4619245df85390e9a53a4ad841859d2e20a49098339017607dc0e9922d030a35a20fbc3a117820de40d081f715ad0ce6909879105b60e3c19c81d306060c0435a81132b32480c55c4339871e2f0446e8a448333010c00483a9067623440cc84f9097e0e8441a86dd1732192474b88330eda0e8427c8cc3191e117c3eb9139067e31045f695511721066627c84bf106a1b7417684f91d2e20a43c88c8f1636066415a81a11505066658d83b71d2e20a43c888350da20e5c318844715060ddc0c08339013e06621d4c04309f2002446884bf067620d436c86d305da0ea422581a11639112e27c8e971052484c1bc818f0e12183430a86bd10ba1d540d088d6888f068458d442d836e06e422388a2875313e425f8e97067620a441a86d90da614745418cc912f20ddc4179239031e183430a87d4868f06845aa42b3867632ca0a9c2530566116403a84f102a50c3e36e881485c730b43eb8bdc8543201c469844500ea4bcca7e42958d9622aa0ccc28305020d8c12a81d50b0e0ca2025cbd720ea29aa021c199008606ac69640438332010c00482a10096068428e84f905c6) (ReplayFast.packedGroup 6 0x2d4a04cc06900860f0401084f9001214e404c80b9156e146c25f8541105220cc909876d066a12ec09880a9014a3a22098ca1914b902e604c83bf027a146c4aa88290f2241d427c8c3105ca367415a409989f2026455b851b097e15044138829241e484cb08821c8133005c04c847512a9026600b809910c22bba054d5d914a1029629b81f10cc2038c3e183231b7d01a60218021001201a427c80a90a3602e422f811102e20efc9c9813114e24e4c27c84bf0a36150419f88290f220e5c35c95e5066a044c04f8153014a2df4365890482a742149c98c4082630cfc37b833b066a0ddc5488a830146292a05cc0a909f212fc28d8541104e483cb08831916c205c41df833b067e0cd45e58cc3014633e2054d3b1015231c422f839d057e234455b837712420f0c08987e11002054a054c3191ac5028e1cb80a2814b0e5c36582db05d60c22051c2db2882067a03dc5a50d4901a60218021001201a403d80a30a360f0429c875124ba320c27c8d7b08be1bdc1bb8ac48147359455c93b108be0ddc639839d057e0f0c49087e1100205942a2407b80120084021806909f20de403d851b097e50342a08827241e584405185411052484ca2586092b321ad419a833f033638640988ada8147146c1bc940d0676330a03dc0210012010c03d80e51b7e01a49d880a3071e02a419f80a511662e040a2813f103d02a627c87dd0fc2484c40089cd156a4c9c417854480f701a49d880a309f214e403d81ef05b60e3c1e0875106c2077405287dd24260ce44e68ab4814b21346b140a3814a1f7405180a9187621f43b5847f14d5028e42682b280d301a405184f90a3612fc2a08827241e584405c8b66814702644d0833b196d01a610883c10a7206149d8806906762a0a034c4f90a3612fc2a088292426512c30687910df205ac90195e5210a028c050811508621dbc2388c410a3612fc2a088292426512cacc8597066a20041bc86f9073a10b40344211878214e44688185934206c2098c17113160bac9db40b98676332405c895e82230f049cb40f58a3612fc2a08827241e58444ac40a589f21e449098853139a061204ccb55002e2ae203dcb03002e29aa021c0990042002402180f500f602940d084f90a3612fc5208540814b0efc27c8c0303422a6483a80a70f261e443ff88291b3a0bba03dc0f5014a01ec59c84f9001255d428d8541104e483c9448cd680f7010c03d81490221029600480f5004201ec0218111026202940a4c2db13b5044607a939680f703d402180990012008403d84bf09f2146c2a08829242604440c5821115d205241a08db8842314e43a884f9277e497416c414998165034603411189f2052203dcb331806347428f93bf0706503403d40f5834a0084021809901ea52ec0d5802105c613e425f851b0a8220a49098827241e084486580c912a213e40af84bf0a36150441492130221084610e82e5087503d60218099004252ec010800903564df45a983d508be147c60e88e1079a2ae2021c0430342008402181ab042203d414dc45b113206642fc40f589f203d20a4c14913024efc9228ae88423010c0d582108333039c0fd82b08263145c1cc8b3309f21cdc76592530b520d84aba924519a101ee43e88010261010e04c802109f2002403d81a50086146c25f854110521e44526829b14ed010e0cc84f900862a6460187930f22029c3ff882927860bbe68c845f1d8606a6309843e80f714e403d81b0833313e40cc851b097e15044148791242629341ed41999532300c4308d1c80f70264010877d09f20024010937d00f612fc28d85411052484c3c881a91b720d040cc8ac3281a2b120ccc451210a01ac702407b8efa13e403d83d50a3e3b0c41487912426066448b887a843b288c9df8a388333114455c413189f206642a040b985d60cba04cc09903ae04c404c80b900424e5c1df81710dfe002410e825301c615ac6df421d801200849cb838f27960bbc0e9821d0ef50bbe66b833717410876a448242814b13e4052845f1a3102e60d581a500424ec401094bb043a13e425f851b0a8220a490982e30172272451b891716c10b8e9be8020843b0694010800926fa52ec0f7c2e316a506a627c84bf0a36150441492130f2206a422f821d112d02e627c84bf0a3615044149213104e483c0af80b880f72d445188b1500f607ba171c51f063d07be10e8b548263008437f853901320b6c098804d064224040b781b0826302640eb8131013200240f78d1a833f0b6c1dc819e83df008417186cb03de5442171c18b09f212fc28d85411052484c1c786ff05c64a54175825505b60bbc1804339a4261e449b242e389f20b64171891718b6057c59b42eb83a60baa197c6ff071e4a5412a83b905b605c4a2082ef06121b1436688d505ea196496b42ef824a04742c382ee85d71bfc1c7929504aa0ee416d8171288207740ed82f50b0e4b5c1978dbe85c7299c0af8a2a85b3317c0af8b3a833f07240df86e904064a020c5c3b91b3904c60d58099031613e401080090efa16f40d2819f05d613e425f851b0a8220a41748130833f13e425f851b0a8220a46dc815f0682067c539940d14dd067e1c788dd1905062e010800903561df40d2819f001220a40c58ab6815331bc535891718e5026604c93b1004102660048099035613e405481a101eb31740af8b388153))) (q (ReplayFast.packedGroup 6 0x1de53d833b152e1cec0af925d14d101a6010800909fa01dc0a38023104e20a49078791210a01a20a3cd0b002e2d0a03bc4fd003a012c01080090e76351401188290f2216440af925d00ed04f69be804a803b008455695b3001200840258d450046007409e81531aae20a40a388292426305c3f28d5282a704f400e89a10095051e16d82eb071e0ce209ed5b3001200846a280f5804620a43c88572803b00749cb40c1968e584468740b99696584468940a9ac22057c62a40999a2258445a44069992658442c8401d834a56cc00480210096351401188292426007416d806901322abc51782fb02be29640268a6881330b6c1c38023105200847588d5680d30e1cad98023105201a47588aab145e1cfca93815f14d101a66aa8b4b0e7e549c0af8c6a803b56cc004802100963514011882924261e44413920f0b2236e40af90cb068201dc0648069013202a48428181195e027c17d870b12ae0072054c02115590266ad98aad210a32aa025c0211ab202e404c80c10042002407a84bf015204c46718ccf00960684545404b874205c428e8021001213f41bb9299173202b439982c50c9231240258bf4826312fc28e83a50dba051c2698e5a815312fc28e80210152066c26984fd2c2e0cec098813d028e2c942c0813b241e1f6c966864501762fd209ecb470276338a098cb130276322a07ac1311a15030605c813d013203d40a981a10042066c0a48021033e008419d8b13026a16049829449241e1b4432587db1872191419f80c10b822dc20cfc33b1955066e5988d0f026a5124324864b082231520a9c021013203d409e80091a160084004833b0292329a07ac0f502a505560aa8b3081eb026409e80b9004214e43a7881d01ea13f40c6c58f152d03d601187df249e03d20a9c099027a1bf405c80210012342c554801706762d0c6538171076e0e4c16d92952a221b2c300830304ea49ca052c50f0d96546a04cc1a50042002404c8d45004212fc28e80a909a6054c0a38b24813306ac09e80b9004202640cd818d014a0bb40118827105222043c887e90b222c0402681a283372d1c555818589fa0bb209ec13d143a04f40d08009004202e409e8d450046209c4408ea91052484c25f81851aae067c667819b19c5067e909879102e2354c3f482fb03362a5c07a8c5518020b6c190838f00060ce20c2c1a5027b008405c8009027a13ecacd8d551a8e04d4a2486490c961044635413d804202e409e8185097e0bb40118b47169620a490981ab1662066e1d083d1289619ec5cc4185804202e40048d471686350c1d581851a160e2c1e890bb066a31941638c1119be554c5d84185835604f6ad980b9004204f405282ed00462d1c5a58827105222043c892131d5216443f28b2515da0e3c36b413dab6600840048aa91a8e2d0c6a18385002e342c09e88090a3a1e3c3c88797110220a443f93cf2a66150a09ec38510a2063c32588d92a72319205cc0b9027a00840d58d110fbe05242a3415382763392078cca7067603c209eca0b0279051e7548137061d04f60048021027a352405c8023104e483c0a38d152c2206845a64147835602e209ec0b9028e008409e8153013212fc41a86dd029233920a9c13d00421f7a0a3c0210012051c0a98d490046209c9079611169a068405c4153828e02e4010800902a5055619d8b1282a70e841e0816f0a721d346a284bf05da008c41a8b9910521b4436e864924262d246ab8ce506765664a2583b7195a1ad4304839105b61a74181951703ee496a0a3c147004235620a3c0b9027b008400480f105da06840d58b3081e306ac68540b9804206340108aad0012008405c80f11a8a008c41487912406044c19a857302230a5467240f1955a35146ac84af00460cd44148791210a484c25f83a1106a2e6419f86d30db204f46ab8ce5176e044438482db01e2305a09ec96f195e063c38485fb10c504c619a8cde82230e8428e92991d2e063c41487911c5502e601080b9034a344207ac60b152d02e6010818d013200846ac80a985da2d22052cab105da28ba04cc0090042351203dc23913b218c45ca815500f60bd2034cd971389010e3c987bf04e1008e28d895c804301a40d080690086008427c800900460264052851b097e15044138833241e1db4b088af514320cfc584895303322b72052c0a509f230745a98d6306ea117c1629386814b0e6428b87370cbe17fc929926f0d5e078c2e386a2813305bc27c88a90132146c25f8541104e483cb08833f15ba24c44a983b9014502669d884f916a6358c638851f08be1bdc19a837319d60cfc04c4023808613e4054851b097e15044138829241e484cb08802309f20292054c06900860f0401080090a7202e407a875124ba02a460e40f58012008402180690172307405483bd1b3a234205cc0bb1ad22d4c1bc851f066a50346758d6307720914461865f0d3e1ba437189dd0bb902a66b4898918e1029625f851b0a82209c907961101ea2d9a04ccbbf285632d2034c09900d2010c01084f90012297455b851b097e15044138833241e1db4b088a19146e051c538409980860264034802109f200240528955105220cc3c8876d20ea421435c8335022602a408881470c520a545e940a98d72044c27c8b6d052a0ad2052c4f9014a4f0c60e9075014e1e4c3ff8d6308be06a41e640a5802e) (q (ReplayFast.packedGroup 6 0x35cc021c09b05b607bc02193db0149010e0dc809b03de06ac01f8ac104da354413582c317920b6c7568381071a1bf407387750cde093c12d81bf0bb6247c18186090226070c3b88ed901fe027c021817a84d709b46a883ad03562b041c082db071a1bf43659511123e1824089802f04d61f043b5817b04e3027c251426d875a06ac560838105b60e3437e861320ea029c01787930d664d2c07387bf049e19bc0fbc271037e4f920f7c1b9013600fc0f781ab03ee0eb416d834d0f7a0a3413682b918f10a362c0920d05c909b61c686fd04da0e0436595110c1200bc135426d8a4a29b455982510c960a344d241f7837206ac0fb8abe83df06e404d82db075a0e3401f8c7d05720944a6081ab15820e043158d5103de1eec36595110606182423e41ef98fa483c14e8e670192261c6b0409b807e026c65e8d7727b60cf45e2409b813606e401f8d770ffa09b204dc1b903de00fc6bb826d052a0eb41c68d4d06f614940b686fd0c2600bc04d836f05a2155c63c4295995230f43158a7e84db0eac37d83ad02da31e415c82510c964f44a248885110e04a409a87c519620a7c3ad81eb05a20c92070c0e1016a110a0f7c1ab037300fc06b86fd166a348c0dc829519a651c43cd879103de2a6c13690751a1a04ec3b88d1683df348c09d81ee852b06e40a4c149036109b66918c59052a192c68b8135289106e606b8c97061e035c01f8d23037209b40d842959a4631643158d0d130e032471487c709d10a36064898684db145c159829483732cd464b8d170b021e84444852507561c8c39093d1067a19243688c5927ba2e7201fc0d7007e06e4a5d8c04837300fca5d81b883ef07dc6a641b9837250720f7c8ad1a2d06e601f839303721cec97641b983720a3401f41b981ae343430980d704da2a6c0dc838120ea18ac3c98c590f7e06640f78b9c84db052401fc26d13ea00fa136c9f501ae09b428982b3153509b606b826d13ea3012136c0d7056a0c6413689f5061d09b606b826d063327d464b426d93ea05dc6868613037241d4315879318b21efc0cc826d17390c3e1998cd2856b2afc06b81ab1a410a361c995110d960dac15a828c85f3232428986cb024a0d0a175c0e305d50ac62608d3881af0ac406b8d4d05df0394175c5350c8d0ac61588dc085c714d417142e59aee148463c42e382e21094072930109e9042e1b585330a264da4085866b069609e40ce836511950b6629980e72a150b362138126856b188c31a82f4856702f493c42b1856202f428b92788563035c6a6429ba43e2afa06bcd6f184a035c0a08abf03422d6a06bc3c1283a035c19d814919790a563a7878a80e70d8c16f80728517038401541ef9b0e0b0c37e826d03de09ba134c36306e1091e12b9456848b0ee4940925b0cfe1cd210ec253077a0e5c00a80f901be203c91989a9119e23a42ae82070ff108460ee878529c9082e12a93ba83ef18ac63c41f1860e1c3c91341b9980a029c54d41b7836e06e43e841ef992e093c1c9842283c7192c0c441a987260a2a0d1ce7110d5067e0de828083370e1448c418d83a648b410587770d15062e36181e282d322d43c74155814e09a483a409989fe02620a9c5012bc9051e265841882230be4a9040f5872e18dc2d2871a81e30ddc2928732818348b407e82468173094c1da8940815b45347df843522c902a64da836313d9026615b839d12cd01de37584b480d304a425a4021863a1dfa00ec01d0096008419a8d10803b012c00e80210599012e0348077009501a60108009013202a46a281a1123a01a2054c1ab0133007401085e5034a56cc0048021003a351425f8ce5248a2d22025c01d0042002402581a1034a054c04c80ad192502664798a8b06622a5a025c04b0356007444c404b803a00240108d45097e2d24025833319c9012e64585f714f5007602581a10039012e04c801d029202e404c801d02de012c37f8021001202a40608b4316622d2cacd8b47004620a441992130eda0bec4268aed06422c02060c0a9017200740258021001214e46a28e8901e2483c3ed8827004613ecaca8909134502e60d5801c815302640c5804a8133008405c81550012008402580b902a604d405484d3097e026435386d11cda0e7c688409980120084025801d013202e40608153026a02a426984bf0a360ee418680f10f3e1e7490787c50f1a1d943ed8827095612a42a286d101ea14cc39a864902220cec0cf864517cd04466498d0f18aa300423083a70572094414f833d220903d609a84bf0176137c089816900f21a4407f40f1ac22569473340a9804202e40aa8009004202e40a98023104e483c054804b01720a6a060ca15009502e604c801d114e012a04cc01d004206ac04c80090042007407a80f10356008c41388291066483c909876d0172030417d811116622bb44268561160104460118827241e012c01085391d1202a207ac021001204f40a98069013313ecaca833b195d01a60118827241e026200ec04b0042002400e806901ea2ab46a2895510521e440a3920302260c3408841479a221bfc1c992950e76205c71f86050dd20bd40df86c90b564eda07ac01d009601a429b80210012051c0c684fd01ea054e4688d0a828f13440254069803a14e403481b100ef52ec0254069803a012c010800900d22aa45178a7b06762a5c03b84f71245) (ReplayFast.packedGroup 6 0x44da091c01d05d20bac00c40e3a62207e2070c50d084a0382059ce171e5d00660f68253007a052400c40838dfe14cc9c44019803a12fc1c3849b0a7200641d3813502be134c27d84fd1cda1b4404183ad05b609d4a7293790d961b142be843d0e922b1492f80b2810712fc00c83a7026a057c2698e6d0da213ec00e849b02a2020c7a0812301c635fa091c38707661cfc719854f0e621964272935d254a07047f993288107057c27e84fb003a126c29c93450186207439d8123122a020a091c3a71cce1e84444815f09fa126c0df8ac6818706ac5624019803a0064b0f80c305b6007400c8f41070e126c059827700462d9c4148eb1146d02ce10182db070e05bc966812327f24bac0598cdb00061acc8008ff304ba15dc3c0880711a623ec34f42038e7e10f2061c01d00323d049be81ab04ee008c5b3882710520a9444083a31475006600e8539052e030c00c8915026100660618297003a126c29c801902631d2421e401985b614341c386fd2a221b2c1b5951b0c12188c48f83030262220c979801904ba00bc3594131875a0e1c100823b0406049c02a93291fe64b6407f40c3852e2cac0988b6881074b3406193f902460e1ca8886cb06d6188c18381e507b2125404184ce852f0a5c27d80231052007414d925f054a28da14dc4fb004620a49098b6105f62bd214bd4bb16cd09d61d3849b02be04d42698e6d0da2496cb06928083db00f40a48253001207b414b82b3027a4df415a801d074e147c13a829b0562568c0948d6d248a396c1e78cec856b002414b8ab6856704f413a8a31027a00745aa85bd16ae0ac614d82a525750a5e0d5825283db07b400e8295817e128a0f6c149007a094c0048b53003a0a540f68297183624cc60f80cb053f12f44504297852e0a6e25e88a11ad10a5e27e851f0a8220a43c882712c4907b614a84fd0a2607b460d82dd10d2248c61041ed8a260a5427e851f03da4c9c2a09245104e33a41d682db12463c3c6b541ed8a26248c15c838104a2147c0b68d6b0fd2155c44282d10f7a20740f69510852b06ac55b400984da0022146c6ff11f109a6134800884f7197c35141ef8fba07bc93f427789f613f451c427589f620620f1c6110706078a135c0bf0501032e27e83a70a3e568ca16854100ba032c414921304d509b60b8836d11f109ae3f28564847319145ed413d9e8204f201ec03d188108761d58238807b052412981ab161229c427e821d190a0bb4638803d27e227ca01ec51f248a1504627803d104d087602581ab14e209ac4f9821d0a1a17541538c8284d706ac53884fd1612147c1c392450a8252ec62788290dae320a134c16f02e1020e2f180830835094e0a4801d154e4e5a10ec4bf18e107660ec95b483fb12f4a7a41df8fd22b0a0b8cb8d0066024e049857a821f4d1408e810f097103960b880e50a6a533432d8425119607049ae41bf8fd233e47548ab482930bbc00e40e989fa2e6426e81652c45038e0988cfa81b313f448640cd8a4a1bec1d3825106f641d43c7920f11021f44a898e2905a20b5c16a812906521b44392864f0c9a0a5c06640c1a86e3c3a05cc3590555028e1cf807b8a0642ea01fc5150565007e01f89bd003d01d61588d5e803f00fc1cb86fd00f602e40b8801f04a60c6c07183bb12d24ca428c82a9286a02dc0de85cd03fa01d447480e902221364aff401f81720694a2f807b103a00fc03d95e9007e01ec05c801f02e20e5c3a783b1279614dca8880d904ee4ca405180c081b31b2c0e98397245a0d8c1848125023a036427792e101fd028ea4b88e8803f05c41db80a3003d02e603d803f0172013403d881d017205243a2873b16b633cc6bb81bf1add052601f807b05b602e41d683970d9654441818609005e09d205cc1b100f6075c01f407ba8c6069465e9547007e518c03d821d075e094c00a80df0eae0e5c05c8d77119e077c103948116b501ee01f94632a9a01eca31814904d2323465d8cc1034a06fc58b426980f6551a0a4c9f528c501ee01f94632a9a518c0d28cbd00f6518c0d58d4d18f22d6c6b78d77157e14040a493d080f700fca31873b00f604820dcc0e70aea0ab20a4d55b110900fe01f81b909ae052211cd20f04d225b47148201019202d4824802a82af3d040d84149984a06e401f94db1a4206e440e941d029208e401f81a102e206e41c986fd05b60edc94a826b18f2038c9a5825902ae517a135c3a1056e0a6c6a64239807e1cdc6bb41ef910a1e6c49f4149a83a05240dc41ed872651420e3c62f0e6e08e4188888d06a2196439785c70d35061e06d940482ab0d4c13d40cd84a20dec0c381551c52185c0e380cd019620320dcc1ed037207ba0fbd34d2a2507b60fb803f03da3d040d281ab0efa0ccc53f8b1719521afc66041f7837233ca0f7cbe906662fe20f6c1b903da22c464b41ed86760c3c0dcc03f05ee518a01fc03f1add035e16d95d30bde37f42e388d2813731f467b81ed179100fe01f81a501ae348201fcc25007e2d6a021c02f071a1bf421182db0cde093c12d81f6807f06e404d80430dfa00fc0f78cf302761dc46af41ef835633cca38879b0f222afc83a8d4c807f00fc6bb409b8086026c67981bfa8e21e8444493d118f1026e01f81b90086026c63e8cf7057204cc0df84252a22182401789e10de60544a8e9092837f354431590bc8137))))) (q (q (q (ReplayFast.packedGroup 6 0xbac5ab403d89fa360c2a04019829200f400c8b1b003a00f4041826d023a00f45a98083040500f60258093007a031427e88f308fe1e441698c70818b024c0418a708097024c011801d018a012c1368c74818b008c01e81ab06763182049c10b012613ec28f801d054a20a414f85408127032c085801901260074062826d09f6079a062c4fb05da1c1400e816f03564fcc08680c502e2182464e810f1929024e08580cb003213ec176801d02be020c5408a7d0fae024c2308a7882bf13ec176801d06fe04341368ab50c96078c0c488cd14b5043600e816f035605c419d8d1a8197042c00c80cb021a01c400e802302e6055e1368cb8821b032c00c8071003a008c0ab801d004605bc0d5817119720cec68f40cb8216006408684fb02be05dc00e802302e632e406582a7098632920b9c01d070a13ec23f81170f2e05cc43f84bd0e81043608584fb074e00640af801d004604340abc26d1575043600e802302de06ac9f98609021a0cec0b88d1e821b13ec0118c9f0b0a331a085c019021604340ab8071003a07fc11381df196d089e27e837d08fe045c3c78173241e0584a8941ff803a18bc9ab41dfa7e223f20abc227003200741368cb508fe1e3c44093d1049104360858227003a09b40118d6a8217020c00e810b00e2077c00e853902ad042e0708083003a042c08681df84da2ae2086c6fd003a23e455b410b9aba1e8444481de81c3020c0118ac6810700fc00e404b807a008c4798a748047002c025802300e2038419a8cb528ea323a025c0e10096326a011c25301c2052401e810b003a00640868b1901062c7427d884d0fc22004011828d162904360858019002e0074070803f1505042e070804b0032326a070c1ff0107007429980830216038408693688217020c070810a83ff07fc0d0827283ff09cc13481ff067613ec00e804b0a72346c59c815f04ea31720ffc04b03fd09d692e92ab0ea109ce19d801d00962a74479828d1a35094e16c801c849323cc6b1422789fa057a025c04b0a66020c0708646841b10944658eb90c4d080e47982028417172419541fd80da053a0f6c0fb01a9071e0738440830b0b8c0d8413d88f2504a072c353295d030e34083d0816302fc31d8397246501c600e84bf0162052400580e5027a13ec06180bd035606145888135248a36e40af827319120e6c01e80c90cc201c41574185803a030c25f851b027a13ec2a088292426512c30493f28187030c0588149097e146c09e84fb0a8220a490980e5001600740c28db902be0d0401e870b0cc21824350873f054a29da0c2d37d162104f607281c70162002c66440e581620524072813d035612fc28d84fb0a82209c907800b1936002cb088b1a827b02c425f851b01ca13ec2a08829001600741528a8281cb039400e80b10016240c66440e58162052400580e5027a2c7454281851999039605881490016030c5888c9f030a29da061c0b10292002c5418017163502c600e80e5017a030c1bf84fb097e146c2a0882924261c2c30481ab085e0cec05840e581ca030c1bf84fb097e146c47985411052484c385860903fa07b439f86a10cc2080e51b815f14e107f60d281ec81cb030c1bf84fb097e007428d85411052484c385860927e6030c27d84bf0a361504413920f11e6039451b8581158d071e0e3801c818723cc0fe813d018507f60f681fd03ff0cec69541fd920600720f6c8f306762a72072c0e500390766057828a83830ef40f640d7870e035a088c3630221020e286808280330ba400c40af815e082a0dcc4fd041905fe113820e82fb05f4ac482651f5905f687f878922d105ce28f82530a81032e54389830196331a091d3cf0c9222e2087c2490e1504361ab88cb04f218d49ab40f384a205ac08640df955a4efc52e408382e611e404140db85ea496a052c0e7014902c62248d10814b19c4827407385fa0a1a005c53905d20064091800b009a2152005c00b05d208d400c4043a4221912005c01d02460ba400c800b0a722a9c0d883af1bcd002e55385390382048c174801903620ebc03982db001602c43a480430d96029425e81fd0396043c23b90f301e502c616d83af070e02c40fd81cb294a21240ec8021016b037c40740b185b60ebc1c380b12bde0a6c39386e30dd24ee405a80890056078424640438a720ba400c8123154e06c4039800b05b60ebc1c3874916ae5444365836b014a18249bc830b03f6072ca52811303763b6412582ad0da248fc09485950c92027c06d8c2302fa134c27e8abb14c212ac736881306821ef4021417d8a82568c41483410f221ef40bf804314c1036e5ab80db023b13f451b40db8a82209c41488810f221c7c0be8a3a80170b6c1d78387016204744ea800b04ee199c101896a8163096406d842901620272039caa702460ba400c853903620e1c1d7827505b201ca079c18701e602d40158125010a5712039c1c10e921bcc1b58073251606e4052411d83821d24a8886cb0c1200bc0399517060a0dbc08e82590056037c4c34073aa221824017836b06c601cc06d80df01f20be20dcc1b90aea07fc166429b85b60e1c1504297888a53f213bc66d0dce1ed213ac2e90032039c4c3425d85b6108c001830281d30e840744253aa5620a211dc5e30bd2049a101d51703c222f20f6c36305be157415541c18dfe1bf43a441bfa852) (ReplayFast.packedGroup 6 0x336c18294e500aa1b14246407980f215347b183ed1ee5037e06f8ac48437178410d427d8df61be407440a9871e0a04054827c806f0e14155803683e307c440e430f945e584455442b7856e0cfc5e542b7856e2e7a161c64b27a251248598567110900de29286fb006d0ade19f8d24855f0bd4193427386f209ca142c285174109be28480f4844b1114196402584de3734112802485571494abb429d867e0cdc66b4285867e0cd45cb42739a9623da137cdcd04de10141f68f6884df3d741fc9184849f0e5c3128284843b1424488418f831e0b1c16182728293052413982bf061d052615c82c50291080e15e82b9049107160d381c50782002a0e4c1a5001507160d282ae8377076c4da403782d6183c01b41b7803e09e20d0c4cb0161060e3a1892482df09c40e2829a829716a418141458702060c13741438ada53c209fc5072669047e854815920d1046608c904502c63cc208cc15d02b23c92059c0b302ce059478f407980f215341fc8405231902663398aed0c222d2a010c47b168d000e1b380030601002e194833105560cec14d814505560cec14d8329027e0cc4138802108e6049c0ef8271003e0bec1558a1900160a943ee40218556007c17d82db02de047c1c881a10566046498f824f00420264093402185b619840fd8ead0396181c01082ad0376539204cc3b91432026415b87db05ee204414e411985b6047c00f82fb055603842ad8127143202643ed82f7043a0464101413f823a0aac19d829b06520cc400f82fb0ea2050c0a28271027e0acc1cf80a32176077c27f8aa705ed051600f82fb05b607241c781d328561ad466d86f503bd04fe08e833b05360b14487813f022605940a2812703963d548b7808b0825051600f82fb073a026485d82f70a06080c0ef414385560cec14d801f06620b6c194816302ba050c75681b7024d050e00f82fb023a04fc15982ff06ba09c416e814302960d7a09fc01f05f604740a2813f06be09c430887cd0342077a1afc01f05f606f4a15818d03bd0d7600f82fb0a460e7c17f91e304e250ac0ef4353803e1d42101c391126d063e1018249058a063a0c4c2c904963d1c0c4400b85ee0aac0ef800b04e106de15587511bde04720cac60f0f9900de1c289170f9a37cc43a8037241e06dc0c9835f03290d3e34286770d021a248fb42b1821e0b54158891705a50d2e95e8452868f0d4ca484075880a0d1a004c00900e9026e004809a803f002400f43498012241a1a3c00908d90d0e00493aa824300240904341801255aa19cc00918250cc6004941c865f0024a5c43298012517a18fc00929810c6e0048b88863300246734315801224d2188c00914090c3e0048bd88617002463d43098012119217ec00913f90bee0048d7485f300246a742f780123532177c00908d50bb600484c485d7002454742e580123382171c00919e50b7e0048cf485bb00246af42d78012358216ac00914650b4e0048b44859b002459342b580122c5a159c00916b50ac60048b58855f002468242ab80123482153c00917d10a860048ca8853f0024658429b801232f2145c009197d0a1e0048bf884f30024613427580122bc2139c009180909c60048c2484d30024489425b80122e3a129c009170509260048b74844f002456c420380122e720ffc009178d079e0048a7e83bf002455f41c780122f220dcc009148d06760048bb2831f00245e1418980122e9a0c2c009178905ce004846882bf002423141578012319a0a4c00918b1049e0048c78823b00246b7410f80122d72086c00916bd042e0048d5081d300246bc40e1801235da06cc00918f9032e0048c288187002469c40698756149443988850f363ad40c986d100d102c629289648127418483483f120c9020e352865b0be501c62d1879480971c043818126807b169c9a0402386a2378200ec5a7048217c200cc75f1015005e0048b4f16be1484582400b90c225cc64140098016006400e8009038e002403880928013006400482eb00390026025801d007a006400b802301862c640048b1d070a020c14f818e8107182430880e115c900260618009009600f400c801d01622b941c084fd01062c52061c009009613f401182ed012700f465a4023802e012c00e803d0046331c04980c3105225540ab40c3809600f400c80230f22484c70482fb1c0a027c4ab8bf0812700240258023007a006400e8ccd01622fc41c084fd1972020e4aa88290f2209c40c04017809600f4041851d0126005c58c8b110372030c0744093807a012c041851d003a006400b8b1916222c741d080b101d22b9432480e7058a2cf406c84bf1629005e02584fd003a00f400b82ed04da3252041c023193e005c58f404b807a020c541403d8096024c00e829f0079012e025803d097e00741368d688097012c00e8019071a0ebc049837d11e611fc3c7826d003a0dac28986fd0032008c6b5851d05c62d4c065831519d5024e00e803d010612fc062404b803a144c37e80830a72061201ec04b0a3a00f4049808306662a42049c04b0a3a00f404940e1817e491a065c3ab0dfa0ed490788812a9e1c8443b836306d2096c3688207091a067443c40c584da2ada049c093034a012c0628083146d0316041801927b60cf45254093803a00641758083272d012e00e801901c213f423f879110521504136801d0046)) (q (ReplayFast.packedGroup 6 0x100400a40c7870a1be406387e483ab075415980e10a4a0b8c179829a83ab0bac19981e6837316dc24f849d2125026684585b70942455a010c09900410496003874a82230d3c33b81b90cee19f4341917481670a1405941098b8a14242a989490a9213342f686930e2622342409412810b019c72b401b810a01fc01540138026006c04640f582a60c8423340f1936e059c7c1409384b2059caea4051a11e429c34090b0800f001c05b809303aa093c1408085003e14a40c4839700a203d438b80f10aa6123c2108477047503d60c4801f0e1e122c2aa40f1800e024c0ea80b7003e0214140863723fa081a049c01f000e02dc0d7846703b604940f8402388ba0052003c01f23fa097400380ff0126022c07880230ada0d2c20b4023803e14a407881890aaa097400380ff0126022c0119301091d008e59783970dfa1c3c1408023022216b47fe86c311a903c604984cd003d024e003801f23fa06241cb809301ea099438b4093803e14a404981890aaa097400380ff035e06b4980848f09221c3c36581090502008c3bc88990c860c92049c015137a007c0d381af035a47f40c483970aa6494c38b86250c6e20742d8848b0d8207642ba866b01260a3408b8cc31636326c66580f118810a36561844d08ba2ab20ecc453000f0a3400f8529031215540ec8007051d0a3600f80fb0aa6237c03cc07900290a160ac816102ba3c8a003c01f0aa603ec12e81af015e47f400380250832277491f85f50bda23fc2e4832b113109ce661833b1a4903d60c480f50519097600f8189072e097492980f901fa0a1400f8189002a09cc07a829684bb03f412e801f0c6e0a1407c8273802a0a3414b425d84e6007c2948189072e0972139c625003e0e5c13980fd01f2237c2d889af053b0b9c00a427383121c3c13942978aa60b22146cf9508a50a1607e936284e7125c13981d9260109ce23c849684cb26bc999425d9be2155212ccf7502c23cb2126c1c90361057e21e81208003057c1a488050002290a0f7c4f70a0614044ec82f8838b05c415041a98b3a06a47d482631fa506a6130826521d505be0b7818483370b8c199829a82a70a74142413b883e0b2400a40eb834e0722012c41b004a0052061c1ab00150056061825d1a120054607813b1a6603ac69d814104b103ae06180eb1a7e1d0c12e824d1a1103ae0618259035200560758d41038a2d04292825d1a12030c0d68aa506ee005463187331a7647f469f81ef018606b455280eb1a8207145a0852504ba34241bb801518c61ccc69d91fd1a7e140cb0f8d330f22484c0a98e090862512a00ac25d1a12066c0738d3f002a239a0cdc0eb1a8207145a080c3035a2a940cd8859071e09ca0cdc8850f364f3c75a8e292a261924064831324d20ed466e41539a66030c0d68aa523fa34fc28180eb1a8207145a0852502da097468486fb0f22484c417876f02a6512c23784390c3614140cd4273a9ae328a12ec1af018503ae061825d154a09cc39c80ea84e7097455280c3035e342412680eb81d634fa126c33b103a328a075c0c3035203ac42041a9981e04ec4308d3281d7030c0d78d09049a34ec07581a8849b030c0d7889d0e7a318c126884f0f36357469b90ef1b850936684833b194506a6684839f1a662184607870502ee183c13987a9049a2eac15f809f18c6063411693de8277030c07581af1a1103ae061884104ba2a9409d8d41051a0974552813b1a820e7c0618d37066a0cec7338cdd1946483c19f83b903522eac69f80eb0f46303a12ec1ad018504ee0e28b41073e030c1bb825d1a7e26f413688e3181e34dc3ed813b078628643228cdd0582318c69d8473175509760e28b4110ca030a049c09304ba419c1f6906284bb0fdc201905e84b710e421b906084b306b4552424d9a7e37cc5524237870e336a118c6a90bf61b6c43141e38a06078c161422b803e0bea05cc3bd0aba02e2103c24d275a090a001c1af000508162b8883e83cb012c24640b5816a0a9a0d2c2710c2204720ccc6970e91000e0018199030f061c19e818483330694159819927b603820dcd1710cf245ca0c4c509003d061e12d833d053505e613a9449019502d61458611198501ce0ff8249037221840ce405585160a9c0f388610541000e1da804d070e0b6c0d5843d035e007c001811300aa234c0e5820500e60a8c05a86b5273205e4198823101fa02249a588cf0d9a13b2039c05511a6081c0c3880680ab0154191832900aa07ec1028003022606bc00f843d03560e1c02683b50e4e0a8c05a86b527321abc0bc83310c3e1d24118822b01fa011c6d08073046e09e40778a5c816b07ec10282db060636ec12e4055800606bc00f81a5087a0b6c1c3804d076a529402a80b50e4e06246818ed9088a0c0c3a487270d2e1bbc125857103c9062639383b5294a007c25687490d2e062407d8047055209644b540b585b60694001818700ab172c37693b925e5000e0d28387009a0ed402a80030b96173c15680fb0b8e0a5a001c38705b6015418286af29ca000c1da848d06b20aac05a9544852f0b6c37685cf294a092c14b4055870e336c00188d3100e081410380550d660a8c0c3c2db27720e1c15582db277206941da818725e604944b5433183fe03bc0dc4189883a0622194c2db27720e1c1da81871106081c15593450bbd0aae16d83b50006) (q (ReplayFast.packedGroup 6 0x16c2d385a30b4a0294020808593ba025c05b80fd092a190c0494041841e0474109808522be01041308270810b007c9ab83388083464c8f0855904e2066409340318bce0d4c2d3805b041e179c08e81910b4616941098041010a08fc0d3919722c644d4018867b0f4a479c3f1872723d64b6c03391b4834f021402081910e76169c02d820f0bce04742d185a50bd2069c18382f1016a0a2c1c4827f0c1e133c1b481c4834f168c2f38489266a0ce407e89dc810b169c02d83330bd2169404285a700b6083c109859f0f5a1fbc2d3805b041e0bc402081910e76179c08e85330bd200cc2d1858d05f6183c19082a7012e3a8c15087ab1be901062d3805b041e168c2d285e90426464c8f080410b3e1e9495b81a71ef20a148d841a7847e44c48028279236106461b581af0322016c2d385a30b4a179c3a587050426083c8c9855923c106462f381910aa616942d1836683230dac2f383630b460dac09f805b034e16942f385e902d6224c137874706aa22643ba819106da0aa41a4882311a10db64e3915a86d7168c2d285e706cf1d243a7838d2a1d0d9621c826784ce305a0d3c5e7023a168c2d281a7198605ac1b1c1af0e95069e2f485e70b4a168c2d3805b06c60474107813f05e2354c8cb8439034e03f47ee43638aa60472018c0410062167c8b1826323c10d7e154882318390cc600f85a70b4a0c1c08987cd05f50c862f382f3834a0bea176c60f18550a9e02083dc8317062ca93427980ce36b200ac015231e3d641539180802b09e400a8285235909e67b2825d1ee9069e7bd801523a5016e2d185e70bd2016c0d38d5304f204740ec843304b60c8213cc05b0bce17a42d282ed066209e407e82f284f303f413c43318b4e168c4ee817d185509e608e827906bd0bb62f4805b0bce0474176823f0aa60cf2176c05b0bce17a40d38d53023a169c2d1824301fa154c176833086c303f41e9435f823a154c7ad82a91046358a198d187234e0a342a9919c864346ec2a991c884f30a5c155833d0aa6460a0d3c5a30bce016c09f811c80b7168c9ab805b0bd2008c17b82790c221a1c60b81ad13ba2ab404f81a70a060e145a483211a22511caf243218bd2008c0d782f684f317a401182f700b6168c13c8c17035a27742ec8aac84f3008c17b81af00460bdc68882c5229607648bc855322d1016e2f4802304f2016c00f82f880b706bc02d42798b464d5a02dc5e90046169c2d1805b003e072469582f9021e11249f9826b266a0e7c04f81df04f213dc47a913880b717a401185a70b461694190813f1aae001c9648c170aa6016c0be43218b4604fc2f480231a220b1460b80071aad016e2a980fd00b5048e440812281bf0c841e187dd2426037c1af921f0662354a1afc35118550d761ce8569144a21845714359867e2b721a8cc171c0e30c21a7c3772b6d0d266928c090c26344219ec33d04b60a5c7b1433d9ee60b048c64085810a46d47bd8285232d0cde2cd85a123250cce1078ae100823d62042c08523160a5c7b0408585820212198cc171aae01ec556432186ee0dd452e42f385e646848eb82c11f090bce179919905563d8a179c1d9002a3df2176c4371f950bae808900f03b2404a02dc05b228e456c1608f5085cb000c12642b9887a06c20a4c149023908461c7821082930ce42b7814922f100a6014828783920aca014c1590266072415c801f05be0d0c3e686090c1e18441728287017e00a45978b8c85bf043c09982de85ab17640c642b985d604cc16a414da8d205320ccc251057220c20c5c35126dd05b6a4f90fc82cf3f0c7ec82c91fad02167b7825b1ef501d60c5816c80b7016c15581d91e95016e7a78015228900d600389b8800300d479b800102ce433201ad073218e01d410780350002433401d843500b60bb203ec06105de0bca03ac49b03d9016e40d8320801b170c0424001a192431c107800d004a01d406a833100fa0034867843500b6120c85c800080b700348678e470fce4adc2da805b216a019c180407d8116016a03ac4c900b70034867820f051e4322006c00d1e6e105401ad0c9218e096c107400d841e435c2a990d721920a5c03a8213218e00d402d807d001a1dcc869801f256e066486a85bf06010bbe962830880eb01d42a990d680eb01d486b8187003e1d4406b82c280eb43248638675052e016c03a82ef21a2200c34992b721a616ec180433181ee3e92194c2e717090c8e427879a862b1a4c22942cd859a0cdc11342d7a36209748c942c3865e061213ac0cb10c2042a0d4c9bb062a032c1618274821b0b5c0868d5d01b105f60bf817d051a06a203ec3eb00f90c261f5830885df0fac177432187d60f5a189c3eb25710bb61f582ec860b0fac1f3430187d64b52179c3eb07c50056204801485cf174c00a42c9880e0052160c40500290abe20180148557103c00a42a989820052153c3fd00290a8e1fd8014852f0fe400a428f87ee0052146c3f500290a161f9801484cb0fc400a425d87de005212dc3ed00290966206801480030fdc000420d8a660832127c3b9055d064634b819083331c9c0cc423b870e0c0203ac03500e901c63498070807b172401e421d8a4e007a0b6c21d003d05ae0c495fe818305b406040cd82d60332103c33f176d07c6835825b1f31079e5a98d631a3630746b584f3156e30740a08d4483b3) (ReplayFast.packedGroup 6 0x49c04c85c9001206ac0ef81c905660e9c02084c900a2045c05a829f2af23812028c099023a1f3430882708083049c1d381df003e228402a40278586026400580d7030d00262fa80310bd90006000802701fa277407d800901320d2a004c027011600c404c85ed0b8a01cc0188099004e022c2f685c50aee04fc0e48067099e0024020815f02d2093a020c099023a07241a1815100a100060138099023a072400f80dd000200c404585ed027e15dc2e28143008201cc033834302a2133c00490af0cf642c2039c099003e1d2400580fb03160aec09340418132047400f804100ce1d248bc917b0cf24592033c09913221ed41a940418392054426780848003037401381970132072400f85f5028a020420a807302a249ac0208001001603cc0b7404183920374013807302a2126c04c85f5010249ac20a8145032e047400f80410406019c079c749076614bca9b949880cf026408e80670d0e06fc0794067a27e472488582150b86019c7739331060901ce013814501ba065c0bb92710132007c19c804102f6421c83e8215035601ca0bdc09902f604720bbc027013217d420a814501ba065c08e801f0002002c0b7874902ee0ce4848817b835600a20bbc00b076602644eb94990b4a498a0b7d14d222a45e48b2821f22b1037601381970132007c06e815f028a05bc1a98041049a45e49f9833882df026408e80031106049c101816f0001057e04c80310116064206ec0270132072400f815f0e920d4c1dc80dd0062022c7ca813f0f6a05da06ec09902be0d4c00f8749004e07242fa80d7010e10542bc80dd1db2125206ec52f0dd625ac25880dd2601057e0af800a810b0864042831882ef0c9c0b4c2e103f9009e013800a8173026408e81c9003e02e4087415f8132057a0aad51307c2042a090c099023a0724113826904a6078c0e340df813204740e4801f021e0b7c05cc0e90d6e0c2a013c1ab0132009c1d783b3078a08ac06f8243038602e49d181208173077c04c811d039206a40934027804e06ac0e48185006202e40b4955502aa278c46982b921e605dc17a41718c121804017931e82ab02e4013818502d255540188155071205c42be8583048e0c74304802f288105c60aa8389079202e4013818502d25554018817a82ab02e40138185048605a4aaa803103924f640aa83c902e205ee192832b131e1ac487981778e5248020b8c1c90daa11120aac3c702aa43bc22241698132007c3a4815e8173026400f80b90e920f241c381208173066c00f82fb0356009c0c2824303a6070c0ef83870062026408e8271034a26ec01787cd024e044c0e080b902d2414c0f240278132007c1098223004e0f143a485a729324dd4297832f0132072406b832b088a54fa0b4c0030392178c13b84cf068600240a890ae8173026400f81430afe02e2079c01f03fe026408e860f0c2206741358248804f009c0798000804f08cc01341458132007ca7940f3842e08bc79f40cd80de43ea04cc1a701c2026414340c19c32182416a409980160264060822b039205dc0ea82e905fa0b8ca3881330f361e84a249213111243e470282311d69032e327864d0fa9030600f82fb0016032c0d581df070e0b6c0e48eb10332002c06582db070e06ac0ef81a71d621e6c00180c1039209d4136810c8197007c17d800b019a06ac0ef80cb0c1200bc0e48e0510ea483c0798145056a16040b8829e828b032c304800b03561d8c0ef40f3834e0382066c0cb0c12002c0d380c1019a030c0ef81c9003e000c093831f00ab03cc02a40cd836e026400f828b06f6000c09382510392043c17c80e9014e140408b818102d20512065c1a70392007c0058003024e0c7c1d680c10186077c14d817b019603cc0878311036e033417c40f385ee03cc13840cb83920c7c00f80e9019603cc085417b834e03840e482b30186077c14d837d04da045c224809f02f61e3c907858105b9030606081a7a6fa002a060c1c90182075c0d880c103ae077c0e4822b109e03840ccc34d056503060e4801f0016000c093831f04fa0384b0f81ab03920acc001812703be07bc14d83ad06fa42143c7920f110238a49e782990181037e1118184809f090c125804f27b10316177830080ef1cf403b920f03321f6c426823880ef0e7cb0880c500f60bfc094813300ed0316b088487073e1c145ed82bf109a031406f41998f36483c3ed864511ee0cec5918a5d17da2de416d93c51d6101de5488077156d03163ee84e70189064e2f98aa30415064609f820b0bd9063e155828d03b23d5a09fc5f5006248fa01bc3ab006d010e1cf80430325029611f8e0e813306ac0ef4097812e0764164915c812f451412c9148810b06e404c406b80d60b5c0ec828d230d01ae8e7919d04b646ea02dc69f02220472020c18f023900c62f385a50b46169c02d80310082021409f806b2592083c8f291ed04c6025c70c82731992183c6564097982e0bb4618406ba5920d6c83791e523da01aa042c5a7006216942f3800b06b60482020c03100b64592018c0310aa600c42d285a300b6169c2f48041002a04fc04280fd02fd021660b835f06c101062d280310a0a123c98080f913b900c601885e706a601040d581df003e016c2d385a30b4a179c1079335010a0ce48f082f106620a6a042c1ab0b4a0212020c5e706a606440d581df0062)))) (q (q (ReplayFast.packedGroup 6 0x4ddc08382130056023c729811b2311037612c81d902520a340ec80d9008a07ac06480e30b8a171c06e82ad23120a44340811881c703649998494808b0114071812b03b20a3488b412ba2320974892412982ca418a071c01501c601da084d061059241a2071c0d9025501ae2d082610211011606c8077002a037409681312236486c2e4823f025243742f88db3004a01144ee844900d60f4c0be80e3180216241674131825a005403b80d904b604ac893412d802a01dc06c912d0257172411f81290be2011ca9b40e39fae3f1412d8fce819f033c095812d01c5033e0da875d0eb21edc3c381f90266033a069c0610522136c0698137261a1fdc13c412980de115a06cc07701b20052093c0fd00290486148809100be19d4090820f04c207cc3d891930d264652090c291032e0904024825f065a0b2c84c81390f91025e04b82af228d010602c8055008104768f991a1055e475a08dc5c500110466154809b18dd044622280b2821f427c12d90ac821b26bc004410ba28a4524147914281c33e747d0825b1f3d00d607085a30d3200d49928641000e18f2084c435081503de0b391cd22b640ac6c9912c81e734ac6048a9d10c23442070c00b00ef038403b40dd81be0372077c0eb0449036607d80d8802b00540c7801501de3d6c12d8f6681df005414b82c1230503a6344868723e10386074825901c103a6074828d03b24612074c0e9232103b6002909881d309748d740e180ee0a8c164918081bf037c14681d92285037e8a7825d2289025e04b916681bb45448ad825b228d01de03b918f23060a3c8cd407780ee46b413291cc80ef096c15791b8800301dc00040dba4aa000206cc16d0001035e0c18000818f079c00040c382120002060d0fd000102fe0d0800080d301a400040bd828e000205dc8f1000102e630d8000816f264c00040b58d1e0002057c8df0001026e29f80008133142c0004085a0760002039cecf0001019e266800080b7132c00040598a52000202ac5050001014639e8000809b14ac00040418aaa000201fc551000100d62a58000805300d42af40278a920002012c1af0001007e000850724f203dc4384017835a0002005c5530001000e2638001804a000404c811d0392030c0ef800b0006049c00b82b3074e08ac00f829f1aba1e6c9098917054a0bda00fc22b0a0645ac16e40178186077c0008017022e0a6a00bc0c304da007c00081df004e0a2c00b87cc804f077c04c811d003e0bdc28090850f2e21fc48b82fa804b00040cd401781320474307826d05ed000601381d7049a009404c801f026206ac0ef8025007e026408e802901be013402080011c0a48ec00b404d83be013401f8099023a072400f879b0f42484c44489170562055c9e8810a8003009401f80df0356077c0138099023a00a402082d50242000410480512a26036404d8066808301340138099023a0724304860f02aa0b4a000c025007e009c0948001035602e40ef884f110a1e6c00b8055009a0104013838f0132007c16d896b0422547c0dd4017813204740e480172a26043202ac027025200fc05c884f0f360144a8980e080030104013838f0002074c8bb9469003501460e482cc804b0144161802500a20ecc0e4803f000210f402a89d5088a016c16d804d004e0e3c04c801f0c1205c4017863d00b2052a02ac72b0e4e0912012c00100aa03f40124067857a420202ac027165e01441d9805503b6019c02c82db0585019e013805503ba01441d9838f0506095c06d82c280ab0134013838f0132007c1408347029626d2028c041004e0e3c0008050809b0104013838f00020134028c1d322ee006ca349344809b0134553824c809b0b0c01380bf165e00fc1c780010132047400f843d05b60eb43a494410a66091439382f50c720442020c0af004d00fe013804d0015009e0008099023a00fc304801f06720444324802727e60b9416c81c9005205e43088040807f000404c811d003e00fc3a480510ade45e48fd868923c90146251809f017a077c6f9822a8083043ca2480e8807f009c0008099003e19c416c856f00b5009e04c811d003e09c402081df004e0c2c3088df310c2027c2518156804f0724020834103be00fc138801f05f60acc0288113022e009c14d4041835600fe04c801f06a600fc1264027813204741d380c713760b440e1823a80030004020819a8003002c01381ab0002077c115818d0182027c4ad400180aa06ac0ef800102260142000c001004e08f40e48041070e053411f85c901320c1c05984c9266501560008027047a07240208387029a08fc1a1805501da019c81f81631e51019e0008027047e026408e801f0d021a1c08c88db1e66058c8234055822606ac0ef80518132007c17d82f30f9901060008027047a007c02082db001606ac1c3823703be0c0c08986b501de0bea020c1c9008206c4013800103f6010404c805100aa007c01fc03f02910156020809906a501460138001040208f404c801f00a20e5405d8655124e095408d893680a30934020c0270002080404c811d003e06ac0ef822b00820e243ab92ed0e9201443e6820d0c1e0bda028c0410132009c0d581c9003e0acc00081fb024e08f40ef822b28721e6c05783a707124bb43a482010eae044c10689271cce045c05b81bd053e25ac8ff40418456009c00081fb003e) (q (ReplayFast.packedGroup 6 0xe612d805321c5003600685d10539003600e802300723e1c02585c90b8e3d247b98045094a0c5c00182130019012e01c8f87001202d4008403982ba008a019c0610189008e057802280572ce409a802a8023007400d8010801b0034947401b803e0f9400d800f801e0072018c03101ae2d9a018c017146e009459c88a11692218457a833b16360cd459587a306b100aead68d2d03ee2ce2013c0670131005620c80148037006c015800300ce1a5c01980710072015c11f80fd01f60354140803d0062014c8cc80cf22c9006e02c802b268a006c013403182fe098c042402780561a5c01c401b8b8a000c018804b004e01fc12080fd01f6006c04481050d160c1c04e86c50c06086a02cc03300e21a5c015806700f23fd407e80fb01aa0a0401e80531fbe0d948cc4053814e3f2c12d8fd4807b47948e4825b234d00ce2e28189000e4dfc039803d0d2e00cc9298357018600742f58466809f124c6a9403d8b8a0024003937f00e600f4045928702d6119a01ec03d0b8a02f4004403d800e4dfca8885c50012001c03380eb00a6015c2d3803d00c607a4027811080a7001c9bf85c50012062403380eb013201cc37e846704e62264045824303f652dc1008059107a180c02980e5016603c4049950f0d0e121442284f480a711140a78dc7027901465108adf15aa2184565404980a2013405b404796463022022d1cb23de0a5c7c5403380ea036a016d1b7238a0abc8c64013a6ae128c14a80f900bd003e007800b0025008e08790a4801f002c007825b055e4712009c0b900664772008c00b00f1003e05c8005a31a0a3c8d140038006128c00180f9004e191a001c06700a603f4009805d04b6001400180ef01c2011402381591f2d001603380250016008c0098053000603bc07d80fd008a00b4023804903da06cc02e806f04b6004400290891fde003c84185c3042a1fb2002c00b004a019c0118053002603f40018045002200b4023804903da017407780fb036601bc002825b02b23faa002c06704b606cc33a8091000a01b40699057001f08d4a0f40058122019412d8103000a003c3ac880305121e1c3fa8173283e03443288437026a09e488f91210b462a8a037c25b051e1a8c0a980772136042c7e3901d061a040c050800f223a0a24066405d8006014c022804903da06cc023802d00ce03f407d80ef002601bc03b8083055e16848138fd1214610d4048805d0206073c1ee40838366042c8c29097202e3f0402e81031c860244463406f804a054c029804500ce000c07780250326078423340458016009404d805300ce0234037800b0046000c07e80fb01de004c0418097008a26bc2f940a18122136a022c0a1238a096c085911d21363f1c022901c81430abc147918c812f18b42594083804a054c001805300ce002c0118013011a01bc04b80830b4603bc13d82050655025e07e80fb01de005c3528ff703da021404b80a104c624e460b40a19f92096c7e9409784c2029c60b8a5d086a028488f909d230e034c80f4085810a025c053c43704cd02167db825b1f71020e04292e90105021635181a30d41014e009800b00ce0cf2009c00b002600e603380788027019c001800b01fa03ec0778013002e00e40469383005a01240f681b300a6067c0bf8337182e29740f8811703a21e947ef8085014e408c0328ff0814f02840768439014200148554053814e019c00180ef00724e0c08f80530b46383a029c06700720234001800b01fa03ec07780a701922074029902d235e018406c915c80a7019c2d185f3140239c201cc0230016000c033806f00a603f407d86a50d4217142f985a713ba07b40bf8c172b3e033c7e19019223200e410a8120819f033c1b28fcd1f1e51fc7da40cfa36240bca3f913080a701bc02980670006008c07e80fb01de029c06e915d211a40447dd9145221a453c34980910076170c14980ce81bb029c033800301de03ec07e802300a601bc18a80d9a15240b47ec9191235e44bc2e18091052200ec06740c9804a119a053c00b00ce02e4019c265236d008e005802500ce008c0198d25014e0b9c5d040a780ce008c00585f523b900ce01282b7004a00cc2fa91651dea477416382c5057e0ca407a8b788047019c01282b70046081c688409b903a119a04bd15504b6452a047c6891bf102160d98115014e02843ae87ad03a101de03b828f055e417a03bd06704b6418a036d05904b6416a022c09101a500fe6968581167100d60758025167100ae34b8040803b00ac00e80d9002a03f407d8f9105d6406c81584350946354c3439037006a40d2015c02b003a005407d902304ba4062015c015051a07640e6801d8056011408e8045003a00ac04b80d9024e00fc93c803501d201b2022c0d9008a0022036c3d31aa5011606489ae803b032403b89af00ee00ac8ad918f01b20054022801d041e01b48d64077808a00ac8ad801503d603248e6822101fa03da036c5b328fd017e46d808480570054015806d011e037c04d825d00be01dc107409b82ca418203bc24100920cb4832815b2141017e01580450522097402f821501fa026c2d781f500ee3f3204dc06d01c6023e036802b02ca042203bc7b30f5e3c32036c02b00ee0584036909904ba4282036c0d926ee00c40758ed9247e026a015c0d9008a076414680dd008e01dc0b0909700da) (ReplayFast.packedGroup 5 0x33aa011c0270009008605b80048033000c6a980190d72044c19d8cc3004a008c2964019803e0cec66180210f1e1e4490787dd2c220d3c6b18025000a016c6be852d056e026400c4023809e23ac15b40218e3a009400280231856001c01040238006354c00f802520ea25cc3c78c7f0a5a048c15b401f81d6005c51b800500ce007c0758031000e00d40018b4916c2050457a401f800a019c01280eb0062007c010c74b015d007e075800500ce00c45b080eb006a000c00f80211696050457b402181d6001403380310006007c0108035002e140c7028df310fe027c3b6833f109a014404580ff01ce000c00b80eb06ba42ec571401f81d6000c5a480eb003e044c0ca8b66803f03ac5b380eb000a019c01880350c1e245c6f987cd10fe027c08b876d067e0cd4426801f159e2c3c1168afa803f000c07580a92762074c566401d875602fa00dc335004a005c0758cfb12a6011c0518a90802703ac16282bf15ea2de46198bed17f6156c5ed400380264d5c00280670832000c07e870f012900460088cfa8027007c0028067002604ea00ccd7b0f461bac0e594d28023320c0ba8cc880031e8c000400f979e0cfc696400d8a4604d4021400b86465842004c0af000b007400580790007000c07d80c080070024007800500c2000c20a800923ba16d48cc8ef5010e020404580fd00363f7a004c0fd00320014001805b082a020407580fb029e00240808061001a468c7f1803b086a024401980110611006607d8005004601940018415010e020404580fd011200648ee919920663f7c2da801b803610bc21c91e500521fec1804029a3ba45943dc87611da6390c89b820f0b562eec2e686a30051006e048803b0b26459418987eb0fe249643b08c0d0156390c12f91e5279a083a00cc065001200348d18fe3007610d4048807d00660c2409780118ac60062006c5b5063602b40194009a07240547c9808f204100160018415236e45648c691c5011e03f47ea4003801a00e4002825b005a3fd4876800301f6084c07e8044800b00e4002800d0072004407d918d229a4084030803d02e6200c3f192b70012006c24d84ad07d216fc8d54009801217d409f85c9042646ac96d9122807b19d4340811b235100462178011231900e68cc800d236e4594025826523ba3fd410780fd1fbe003c8db826523ba098421c947f007a44dc2d180a4802300347fa80b501f6000c00880fd047e00240148038809700348db826523ba3fd410785a10f06459411482610816003e07d9032801b003405a800f01f600440864045a31a46dc8ac902900d63f5201cc03d08920a0401c9033226e083c8b2884b2331))) (q (ReplayFast.packedGroup 4 0x2ab455b8e070f325842008c0250022004c382874b0169004e00080170012007c009864514ba001c56240138002005c0088013001a2b1a009c01f0fb6483cb088001002e2ada008c001002e008c562801100120004001801701d6004c3ed87dd241e484c703830e8027000400b8009003e19144268a5d276229c2008c487002100260008017158500060048001004a3492008c00500b6010421580fb0029003600f801d00090026000801f0006009400b80eb1a2200240798c092b5a18ac3c78c5d241e02ec01f8d2d0796031a004c003004a0004688801f000a001c69583852496183c0ca803710ea00bc6f98113022e34b4907809f19364ec40548c5d03ba35740048d1a8003007c0018025000a0e7c00c800100b600340588d59028201040928c32801b0014000805b01320044006895e8023000400c800d003e0e7c001807b066a0cec0128ce5191e2c8c0a9860f05a90036002848700b643bc2eb842a801301541a289850de10006004800100320ddc012874b000e007c19f833b066a00340099418801b001c012801701d6031a000c04d0042006c186801900461bfc00f80030676000400696110f36483c90987db06a20d3c15f8011109e381c6564001867e007c00b88d1177e00046b4401b8032008c00f8025066a226400d895f0016) (q (ReplayFast.packedGroup 2 0x12003c00d001200140008049003e000c012801701d634444d88d2d1a3614041d5813522d61604015944919361e6c3d08007071e484c4448d2b10b243e47028eb518ba165c35480ca801b00140008049004a00346964009804a005c54e4001802e00240008025153900260048001003e000c00b80130022) (ReplayFast.packedGroup 1 0x500ce001c0008049003e000c0128017067e0cec0048a4b040e2e44007821d179a01a44308bbf00162de2004c001133e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36449 : (runProg 6 (evenMask 217) (s36449,get4 s36449 0) p36449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h88 h98 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36449 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,Z7090,(R u1 Z3 1)⟩,⟨Z970,(R (R Z4699 u60 60) u124 124),Z970,Z970⟩,⟨Z1829,Z5455,Z1829,Z1829⟩,⟨(R u113 Z2714 113),(R Z6194 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3880,(R Z7320 u88 88),(R u72 Z174 72)⟩,⟨(R Z1144 u88 88),Z5123,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 Z2165 106),Z5583,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2850,(R (R Z6458 u88 88) u99 99),Z2850,Z2850⟩⟩,⟨⟨Z406,Z4254,Z7550,Z406⟩,⟨(R Z1354 u92 92),Z5226,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2338 45),Z5708,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6656,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),Z4463,(R (R (R Z7733 u98 98) u99 99) u104 104),(R Z695 u16 16)⟩,⟨(R u29 Z1508 29),Z5334,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2516 113),Z5954,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3375,Z6864,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R (R Z7136 u64 64) u98 98),(R u65 Z28 65)⟩,⟨Z996,Z5057,Z996,Z996⟩,⟨(R (R Z1870 u98 98) u104 104),Z5498,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2764,(R Z6260 u99 99),Z2764,Z2764⟩⟩,⟨⟨Z256,Z4136,(R (R Z7362 u99 99) u104 104),Z256⟩,⟨Z1172,Z5147,Z1172,Z1172⟩,⟨Z2199,Z5608,Z2199,Z2199⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6536 u98 98) u99 99),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u106 Z503 106),Z4306,(R Z7595 u98 98),(R u106 Z503 106)⟩,⟨Z1404,Z5247,Z1404,Z1404⟩,⟨(R u45 Z2394 45),(R (R Z5744 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3234 u64 64),(R Z6756 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4516,(R (R Z7753 u64 64) u98 98),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1557 29),(R (R Z5370 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2532 49),Z6006,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3465,(R Z6924 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R Z7180 u104 104),(R u1 Z45 1)⟩,⟨Z1031,Z5078,Z1031,Z1031⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5518 u60 60) u124 124),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2783,(R Z6364 u98 98),Z2783,Z2783⟩⟩,⟨⟨Z290,Z4175,Z7497,Z290⟩,⟨Z1212,Z5186,Z1212,Z1212⟩,⟨(R u12 Z2251 12),Z5646,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u106 Z2978 106),(R (R Z6568 u64 64) u98 98),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z551,Z4364,(R Z7629 u64 64),Z551⟩,⟨(R u29 Z1468 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5787 u60 60) u124 124),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3300,(R Z6808 u98 98),Z3300,Z3300⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4556,(R Z7783 u99 99),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5406,Z1606,Z1606⟩,⟨(R u49 Z2590 49),Z6052,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3533,(R (R Z6992 u98 98) u99 99),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3845,(R (R Z7249 u98 98) u104 104),(R u1 Z101 1)⟩,⟨Z1107,Z5101,Z1107,Z1107⟩,⟨Z2047,Z5541,Z2047,Z2047⟩,⟨Z2822,(R Z6412 u98 98),Z2822,Z2822⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4215,(R Z7529 u98 98),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1292 93),Z5207,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2317 109),Z5675,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3037,(R (R Z6600 u64 64) u99 99),Z3037,Z3037⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z4411 u60 60) u124 124),(R (R Z7663 u88 88) u104 104),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1492 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2497 49),Z5856,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3328,(R Z6845 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z929,(R (R Z4611 u60 60) u124 124),(R Z7809 u104 104),Z929⟩,⟨(R Z1786 u39 39),Z5431,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2661,Z6116,Z2661,Z2661⟩,⟨Z3618,Z7017,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3694,(R Z7094 u64 64),(R u1 Z11 1)⟩,⟨Z983,(R (R Z4712 u60 60) u124 124),Z983,Z983⟩,⟨Z1833,(R (R Z5461 u60 60) u124 124),Z1833,Z1833⟩,⟨Z2734,(R Z6202 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z183,Z3885,(R (R Z7333 u88 88) u98 98),Z183⟩,⟨Z1148,Z5127,Z1148,Z1148⟩,⟨(R u106 Z2175 106),Z5587,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2859,(R Z6466 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),Z4276,Z7559,(R u65 Z440 65)⟩,⟨Z1358,(R (R Z5232 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u109 Z2358 109),(R (R Z5714 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3181 u64 64),(R Z6672 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z715,Z4469,(R (R Z7737 u98 98) u99 99),Z715⟩,⟨(R u93 Z1528 93),Z5339,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2520 113),Z5976,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3385,Z6876,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R (R Z7144 u64 64) u99 99),(R u65 Z32 65)⟩,⟨(R u28 Z1000 28),Z5061,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u109 Z1906 109),Z5502,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2771,Z6274,Z2771,Z2771⟩⟩,⟨⟨(R Z269 u8 8),Z4144,(R Z7371 u104 104),(R Z269 u8 8)⟩,⟨(R Z1195 u88 88),Z5159,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2211,Z5620,Z2211,Z2211⟩,⟨(R u49 Z2895 49),(R Z6542 u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z4328,(R Z7599 u99 99),Z512⟩,⟨(R Z1409 u92 92),Z5254,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5749,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3243,(R Z6767 u88 88),Z3243,Z3243⟩⟩,⟨⟨(R u80 Z813 80),Z4531,(R (R Z7765 u64 64) u98 98),(R u80 Z813 80)⟩,⟨(R u29 Z1568 29),Z5378,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2553 113),Z6014,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,(R Z6950 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,Z7202,(R u65 Z64 65)⟩,⟨(R Z1039 u92 92),Z5084,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5523,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2787,Z6378,Z2787,Z2787⟩⟩,⟨⟨Z300,(R (R Z4180 u60 60) u124 124),(R (R Z7503 u88 88) u99 99),Z300⟩,⟨(R Z1222 u8 8),Z5192,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u106 Z2270 106),(R (R Z5650 u60 60) u124 124),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2990,(R Z6576 u99 99),Z2990,Z2990⟩⟩,⟨⟨Z557,Z4378,(R (R Z7646 u88 88) u98 98),Z557⟩,⟨(R u29 Z1474 29),(R (R Z5282 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u80 Z2468 80),Z5806,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3311 u124 124),(R Z6817 u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z904,(R (R Z4578 u60 60) u124 124),(R (R Z7790 u64 64) u99 99),Z904⟩,⟨(R (R Z1654 u88 88) u92 92),Z5411,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2605 113),(R Z6064 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3545,(R Z6996 u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z113,Z3854,(R Z7266 u104 104),Z113⟩,⟨Z1116,Z5106,Z1116,Z1116⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R Z5556 u60 60) u124 124),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u103 Z2829 103),(R Z6420 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z340,Z4231,(R Z7533 u99 99),Z340⟩,⟨Z1307,Z5211,Z1307,Z1307⟩,⟨(R u109 Z2321 109),Z5694,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3043,(R Z6608 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4422,(R Z7668 u88 88),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2504 49),(R (R Z5860 u60 60) u124 124),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3335,(R Z6850 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z934,Z4619,(R (R Z7814 u64 64) u104 104),Z934⟩,⟨(R Z1791 u39 39),Z5438,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2670,(R Z6134 u99 99),Z2670,Z2670⟩,⟨Z3633,Z7039,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R (R Z7110 u88 88) u104 104),(R u65 Z19 65)⟩,⟨Z988,(R (R Z4722 u60 60) u124 124),Z988,Z988⟩,⟨Z1837,Z5475,Z1837,Z1837⟩,⟨Z2749,Z6216,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z195 1),Z4126,(R Z7338 u88 88),(R u1 Z195 1)⟩,⟨Z1154,(R (R Z5135 u60 60) u124 124),Z1154,Z1154⟩,⟨(R u106 (R Z2184 u98 98) 106),Z5597,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R Z2866 u64 64),(R Z6476 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z455,Z4280,(R Z7572 u88 88),Z455⟩,⟨(R u28 Z1369 28),Z5236,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z5722 u60 60) u124 124),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3199,(R Z6688 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z746 u16 16),Z4479,(R (R Z7742 u98 98) u104 104),(R Z746 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2524 49),(R Z5984 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z6894,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R Z7148 u104 104),(R u1 Z37 1)⟩,⟨(R u28 Z1004 28),Z5067,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1934,(R (R Z5506 u60 60) u124 124),Z1934,Z1934⟩,⟨Z2775,Z6288,Z2775,Z2775⟩⟩,⟨⟨(R u72 Z277 72),Z4149,Z7379,(R u72 Z277 72)⟩,⟨(R Z1199 u88 88),Z5164,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2236 u99 99),Z5638,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u113 Z2934 113),(R Z6550 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z517 12),Z4336,(R Z7607 u104 104),(R u12 Z517 12)⟩,⟨(R u28 Z1414 28),Z5259,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2421 109),Z5757,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3260,Z6774,Z3260,Z3260⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4541 u60 60) u124 124),(R (R Z7771 u99 99) u104 104),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1582 93),Z5384,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2576 49),Z6024,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3498,Z6957,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3818,Z7208,(R Z87 u98 98)⟩,⟨(R u29 Z1044 29),Z5088,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5530,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R Z2810 u39 39),Z6384,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4188,(R Z7507 u88 88),(R (R Z322 u8 8) u39 39)⟩,⟨Z1254,Z5196,Z1254,Z1254⟩,⟨(R u45 Z2297 45),Z5657,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2999,(R Z6584 u99 99),Z2999,Z2999⟩⟩,⟨⟨(R Z561 u76 76),Z4384,(R (R Z7653 u88 88) u99 99),(R Z561 u76 76)⟩,⟨(R u93 Z1484 93),Z5299,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2477 80),Z5810,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3316 u124 124),(R Z6822 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z908,Z4587,(R Z7799 u104 104),Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5417,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,(R Z6072 u104 104),Z2628,Z2628⟩,⟨Z3589,(R Z7003 u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,Z7307,(R u65 Z125 65)⟩,⟨Z1120,(R (R Z5112 u60 60) u124 124),Z1120,Z1120⟩,⟨(R u45 Z2095 45),(R (R Z5574 u60 60) u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u103 Z2833 103),Z6430,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z344 103),Z4240,(R Z7540 u104 104),(R u103 Z344 103)⟩,⟨(R u28 Z1322 28),Z5217,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2325 109),Z5698,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3047 u124 124),(R Z6620 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4435,(R Z7673 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,Z5318,Z1500,Z1500⟩,⟨(R u113 Z2508 113),Z5864,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3341,(R Z6854 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z957,(R (R Z4681 u60 60) u124 124),Z7818,Z957⟩,⟨Z1821,Z5442,Z1821,Z1821⟩,⟨Z2677,Z6150,Z2677,Z2677⟩,⟨Z3641,(R Z7060 u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R (R Z7129 u98 98) u104 104),(R u65 Z24 65)⟩,⟨Z992,(R (R Z4727 u60 60) u124 124),Z992,Z992⟩,⟨(R (R (R Z1866 u98 98) u99 99) u104 104),Z5479,(R (R (R Z1866 u98 98) u99 99) u104 104),(R (R (R Z1866 u98 98) u99 99) u104 104)⟩,⟨Z2754,(R Z6246 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z233 65),Z4132,(R (R Z7354 u98 98) u104 104),(R u65 Z233 65)⟩,⟨Z1164,Z5142,Z1164,Z1164⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5604,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z2877,(R Z6488 u88 88),Z2877,Z2877⟩⟩,⟨⟨Z491,Z4300,(R (R Z7589 u98 98) u104 104),Z491⟩,⟨Z1400,Z5243,Z1400,Z1400⟩,⟨Z2382,Z5739,Z2382,Z2382⟩,⟨Z3208,(R Z6721 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4504 u60 60) u124 124),(R (R (R Z7747 u64 64) u98 98) u104 104),(R u80 Z756 80)⟩,⟨(R u93 Z1536 93),Z5362,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2528 49),(R Z5996 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3460,(R Z6909 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,(R Z7162 u64 64),(R u1 Z41 1)⟩,⟨(R u28 Z1009 28),Z5071,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1943,Z5512,Z1943,Z1943⟩,⟨Z2779,Z6352,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z286 72),Z4156,(R Z7492 u99 99),(R u72 Z286 72)⟩,⟨Z1205,Z5181,Z1205,Z1205⟩,⟨(R Z2240 u99 99),Z5642,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2964,(R Z6558 u98 98),Z2964,Z2964⟩⟩,⟨⟨Z524,(R (R Z4358 u60 60) u124 124),Z7614,Z524⟩,⟨(R u28 Z1424 28),(R (R Z5265 u60 60) u124 124),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨Z2435,(R (R Z5780 u60 60) u124 124),Z2435,Z2435⟩,⟨Z3293,(R Z6797 u99 99),Z3293,Z3293⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4547,(R Z7776 u99 99),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),Z5388,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2586 49),Z6036,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3506,(R (R Z6973 u88 88) u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R (R Z7228 u88 88) u98 98),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z5093,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5537,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2818,(R Z6400 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z328 72),Z4202,(R (R Z7522 u98 98) u99 99),(R u72 Z328 72)⟩,⟨Z1278,Z5203,Z1278,Z1278⟩,⟨(R u109 Z2313 109),Z5661,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3016,(R Z6594 u99 99),Z3016,Z3016⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4402,(R (R (R Z7659 u64 64) u88 88) u99 99),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1488 93),Z5303,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2492 49),(R (R Z5815 u60 60) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3320,(R (R Z6840 u98 98) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z924,Z4602,(R Z7803 u104 104),Z924⟩,⟨Z1735,Z5426,Z1735,Z1735⟩,⟨(R Z2652 u60 60),Z6084,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3613,(R Z7010 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7312 u104 104),Z141⟩,⟨Z1139,Z5117,Z1139,Z1139⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z5578 u60 60) u124 124),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2843,Z6444,Z2843,Z2843⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4248,(R Z7544 u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1342,Z5221,Z1342,Z1342⟩,⟨(R u45 Z2331 45),(R (R Z5702 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6636,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z688,(R (R Z4457 u60 60) u124 124),(R (R Z7681 u64 64) u88 88),Z688⟩,⟨(R u29 Z1504 29),(R (R Z5324 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2512 113),Z5868,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,(R Z6858 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z962,Z4691,Z7835,Z962⟩,⟨Z1825,Z5449,Z1825,Z1825⟩,⟨Z2681,Z6178,Z2681,Z2681⟩,⟨Z3649,(R Z7086 u99 99),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,Z7091,(R u1 Z4 1)⟩,⟨Z971,(R (R Z4700 u60 60) u124 124),Z971,Z971⟩,⟨Z1830,Z5458,Z1830,Z1830⟩,⟨(R u113 Z2719 113),(R Z6196 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z177,Z3881,(R Z7322 u98 98),Z177⟩,⟨(R Z1145 u88 88),(R (R Z5124 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2166 106),(R (R Z5584 u60 60) u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2852,(R (R Z6460 u88 88) u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z408 1),Z4258,Z7553,(R u1 Z408 1)⟩,⟨(R Z1355 u92 92),Z5229,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2339 45),Z5711,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6658,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z696,Z4465,(R (R Z7734 u98 98) u99 99),Z696⟩,⟨(R u29 Z1509 29),Z5335,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2517 113),Z5956,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3378,Z6867,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R (R Z7137 u99 99) u104 104),(R u65 Z29 65)⟩,⟨(R u28 Z997 28),Z5058,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1871,Z5499,Z1871,Z1871⟩,⟨Z2768,(R Z6264 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z265,Z4137,(R Z7364 u99 99),Z265⟩,⟨Z1187,Z5148,Z1187,Z1187⟩,⟨Z2206,(R (R Z5614 u60 60) u124 124),Z2206,Z2206⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6538 u98 98) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u106 Z504 106),Z4308,(R (R Z7596 u64 64) u98 98),(R u106 Z504 106)⟩,⟨Z1406,Z5248,Z1406,Z1406⟩,⟨(R u45 Z2395 45),Z5746,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3235 u64 64),Z6757,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z807 80),Z4519,(R (R Z7758 u64 64) u98 98),(R u80 Z807 80)⟩,⟨(R u29 Z1565 29),Z5373,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),Z6008,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3467,Z6946,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z61,Z3795,Z7181,Z61⟩,⟨(R (R Z1036 u88 88) u92 92),Z5079,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5519,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2784,(R Z6366 u99 99),Z2784,Z2784⟩⟩,⟨⟨Z291,Z4176,Z7499,Z291⟩,⟨Z1214,(R (R Z5187 u60 60) u124 124),Z1214,Z1214⟩,⟨(R u12 Z2260 12),(R (R Z5647 u60 60) u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2979,(R (R Z6570 u99 99) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z554,Z4369,(R (R (R Z7643 u88 88) u98 98) u99 99),Z554⟩,⟨(R u29 Z1470 29),Z5279,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5803,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3304,(R Z6809 u99 99),Z3304,Z3304⟩⟩,⟨⟨Z883,Z4565,(R Z7785 u99 99),Z883⟩,⟨(R (R Z1630 u16 16) u64 64),Z5408,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),(R Z6054 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3536,(R (R Z6993 u98 98) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3847,(R Z7251 u98 98),(R u1 Z102 1)⟩,⟨Z1108,Z5102,Z1108,Z1108⟩,⟨(R Z2051 u39 39),(R (R Z5548 u60 60) u124 124),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2823 103),(R Z6414 u99 99),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u72 Z334 72),Z4216,(R (R Z7530 u64 64) u98 98),(R u72 Z334 72)⟩,⟨(R u93 Z1293 93),Z5208,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2318 109),Z5676,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3038,(R Z6602 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4414,(R (R Z7664 u88 88) u104 104),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1493 93),Z5308,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2498 49),(R (R Z5857 u60 60) u124 124),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3331,(R (R Z6847 u64 64) u98 98),Z3331,Z3331⟩⟩,⟨⟨Z931,(R (R Z4612 u60 60) u124 124),(R Z7810 u104 104),Z931⟩,⟨(R Z1787 u39 39),Z5432,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2664,Z6118,Z2664,Z2664⟩,⟨Z3619,(R Z7026 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R Z7099 u104 104),(R u1 Z14 1)⟩,⟨Z984,Z4715,Z984,Z984⟩,⟨Z1834,Z5462,Z1834,Z1834⟩,⟨Z2736,(R Z6204 u104 104),Z2736,Z2736⟩⟩,⟨⟨(R u72 Z186 72),Z3886,(R (R Z7334 u88 88) u99 99),(R u72 Z186 72)⟩,⟨Z1149,Z5129,Z1149,Z1149⟩,⟨(R u106 Z2178 106),Z5589,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2861 u64 64),(R Z6470 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4277,(R Z7560 u64 64),(R u65 Z441 65)⟩,⟨(R Z1359 u92 92),Z5233,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2359 109),Z5719,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3182 u64 64),Z6680,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z722,Z4470,(R (R Z7738 u98 98) u99 99),Z722⟩,⟨(R u93 Z1529 93),Z5342,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2521 113),Z5978,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3430,(R Z6883 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R Z7145 u104 104),(R u65 Z34 65)⟩,⟨Z1001,Z5062,Z1001,Z1001⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5503 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2772,Z6276,Z2772,Z2772⟩⟩,⟨⟨(R Z270 u8 8),Z4146,(R Z7372 u104 104),(R Z270 u8 8)⟩,⟨(R Z1196 u88 88),Z5161,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2212,Z5621,Z2212,Z2212⟩,⟨(R u49 Z2901 49),(R Z6544 u98 98),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u12 Z513 12),Z4331,(R (R Z7604 u64 64) u99 99),(R u12 Z513 12)⟩,⟨(R Z1410 u92 92),(R (R Z5255 u60 60) u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2411 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3245,(R Z6770 u99 99),Z3245,Z3245⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4535,(R (R Z7768 u64 64) u98 98),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1569 29),(R (R Z5379 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2555 113),Z6016,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,(R Z6951 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R Z7203 u88 88),(R u65 Z66 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5085 u60 60) u124 124),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u103 Z2019 103),Z5526,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2796,Z6379,Z2796,Z2796⟩⟩,⟨⟨Z314,Z4183,(R (R Z7504 u88 88) u104 104),Z314⟩,⟨(R Z1224 u8 8),Z5193,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2273,(R (R Z5651 u60 60) u124 124),Z2273,Z2273⟩,⟨(R u106 Z2991 106),(R Z6578 u99 99),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z558,Z4379,(R (R Z7647 u88 88) u98 98),Z558⟩,⟨(R u29 Z1475 29),Z5283,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u80 Z2471 80),Z5807,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3312 u124 124),(R (R Z6819 u88 88) u98 98),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z905,(R (R Z4579 u60 60) u124 124),(R (R Z7796 u64 64) u99 99),Z905⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5412 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),(R Z6066 u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3546,(R (R Z7000 u64 64) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3855,(R Z7267 u104 104),(R u65 Z115 65)⟩,⟨Z1117,Z5109,Z1117,Z1117⟩,⟨(R (R Z2055 u8 8) u39 39),Z5557,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u103 Z2830 103),Z6424,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z341 103),Z4232,(R Z7534 u99 99),(R u103 Z341 103)⟩,⟨(R u28 Z1310 28),Z5212,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u109 Z2322 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3044,(R Z6610 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4426,(R Z7669 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5312,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),(R (R Z5861 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,(R Z6851 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z936,Z4620,(R Z7815 u104 104),Z936⟩,⟨Z1818,Z5439,Z1818,Z1818⟩,⟨Z2673,(R Z6136 u99 99),Z2673,Z2673⟩,⟨Z3635,(R Z7043 u98 98),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R Z7111 u88 88),(R u65 Z21 65)⟩,⟨Z989,(R (R Z4723 u60 60) u124 124),Z989,Z989⟩,⟨Z1838,Z5476,Z1838,Z1838⟩,⟨Z2750,Z6224,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z4128,(R Z7341 u88 88),(R u65 Z221 65)⟩,⟨Z1155,Z5136,Z1155,Z1155⟩,⟨(R u106 Z2185 106),Z5599,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2867,(R Z6478 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z459,Z4293,(R Z7576 u88 88),Z459⟩,⟨(R u28 Z1370 28),Z5238,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2363 109),Z5723,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3205,Z6696,Z3205,Z3205⟩⟩,⟨⟨(R Z747 u16 16),Z4492,(R (R Z7743 u98 98) u104 104),(R Z747 u16 16)⟩,⟨(R u93 Z1533 93),Z5353,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2525 49),(R Z5990 u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3455,(R Z6900 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R (R Z7151 u64 64) u104 104),(R u1 Z38 1)⟩,⟨(R u28 Z1006 28),Z5068,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1936,(R (R Z5507 u60 60) u124 124),Z1936,Z1936⟩,⟨Z2776,(R Z6290 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z282,Z4151,Z7390,Z282⟩,⟨Z1200,Z5178,Z1200,Z1200⟩,⟨(R Z2237 u99 99),Z5639,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2942,(R Z6552 u98 98),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z518 12),Z4345,(R Z7608 u104 104),(R u12 Z518 12)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5262,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5758 u60 60) u124 124),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3261,Z6775,Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4542 u60 60) u124 124),(R (R Z7772 u99 99) u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),Z5385,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2577 49),(R Z6026 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3500,(R Z6958 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7209,Z88⟩,⟨(R u93 Z1070 93),Z5089,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5531,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2815,Z6386,Z2815,Z2815⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4196,(R Z7508 u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1255 29),Z5198,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2298 45),Z5658,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3011,(R Z6586 u99 99),Z3011,Z3011⟩⟩,⟨⟨(R Z562 u76 76),Z4387,(R (R Z7654 u88 88) u99 99),(R Z562 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2480 80),(R (R Z5811 u60 60) u124 124),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3317,(R Z6823 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z920,Z4588,(R Z7800 u104 104),Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5418,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z6078,Z2647,Z2647⟩,⟨Z3591,(R Z7004 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R Z7308 u88 88),(R u65 Z126 65)⟩,⟨Z1121,Z5113,Z1121,Z1121⟩,⟨(R Z2107 u42 42),Z5575,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2835,Z6432,Z2835,Z2835⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4242 u60 60) u124 124),(R Z7541 u104 104),(R u103 Z345 103)⟩,⟨(R u28 Z1323 28),Z5218,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2326 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3048 u124 124),(R Z6624 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4436,(R Z7674 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z5321,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),Z5865,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,(R (R Z6855 u64 64) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z958,(R (R Z4683 u60 60) u124 124),(R Z7822 u64 64),Z958⟩,⟨Z1822,Z5443,Z1822,Z1822⟩,⟨(R Z2678 u124 124),Z6154,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3642,Z7082,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R Z7130 u98 98),(R u65 Z25 65)⟩,⟨Z993,(R (R Z4728 u60 60) u124 124),Z993,Z993⟩,⟨(R (R (R Z1867 u98 98) u99 99) u104 104),Z5495,(R (R (R Z1867 u98 98) u99 99) u104 104),(R (R (R Z1867 u98 98) u99 99) u104 104)⟩,⟨Z2757,(R Z6248 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z239 65),Z4133,(R Z7356 u98 98),(R u65 Z239 65)⟩,⟨Z1167,Z5143,Z1167,Z1167⟩,⟨Z2189,(R (R Z5605 u60 60) u124 124),Z2189,Z2189⟩,⟨(R Z2887 u104 104),(R (R Z6490 u64 64) u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4302 u60 60) u124 124),(R Z7590 u98 98),(R u106 Z492 106)⟩,⟨Z1401,(R (R Z5244 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u45 Z2383 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,(R Z6722 u99 99),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z757 80),Z4507,(R Z7748 u98 98),(R u80 Z757 80)⟩,⟨Z1553,Z5367,Z1553,Z1553⟩,⟨(R u49 Z2529 49),(R Z5998 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3462,Z6918,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,Z7165,(R u1 Z42 1)⟩,⟨Z1018,Z5072,Z1018,Z1018⟩,⟨Z1945,Z5515,Z1945,Z1945⟩,⟨Z2780,(R Z6354 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z287 72),Z4167,(R Z7493 u104 104),(R u72 Z287 72)⟩,⟨Z1206,Z5182,Z1206,Z1206⟩,⟨(R Z2241 u99 99),Z5643,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z2969 u42 42) u60 60),(R Z6560 u98 98),(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨Z531,(R (R Z4359 u60 60) u124 124),(R Z7617 u64 64),Z531⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5266,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨Z2440,(R (R Z5783 u60 60) u124 124),Z2440,Z2440⟩,⟨Z3294,(R Z6798 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4548,(R Z7777 u99 99),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5389,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),Z6046,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3527,(R (R Z6974 u88 88) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R (R Z7229 u88 88) u99 99),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z5096,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2041,Z5538,Z2041,Z2041⟩,⟨(R u103 Z2819 103),(R Z6402 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u72 Z329 72),Z4204,(R (R Z7523 u98 98) u104 104),(R u72 Z329 72)⟩,⟨(R u93 Z1281 93),Z5204,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2314 109),Z5666,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3017,(R Z6596 u99 99),Z3017,Z3017⟩⟩,⟨⟨(R u12 Z569 12),Z4406,(R (R Z7660 u88 88) u104 104),(R u12 Z569 12)⟩,⟨(R u93 Z1489 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2493 49),Z5816,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3321,(R Z6841 u98 98),Z3321,Z3321⟩⟩,⟨⟨Z926,Z4604,(R Z7804 u104 104),Z926⟩,⟨(R Z1736 u42 42),(R (R Z5428 u60 60) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2653 u60 60),Z6088,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3614,(R Z7011 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3877,Z7314,(R u12 Z161 12)⟩,⟨Z1140,Z5118,Z1140,Z1140⟩,⟨(R u109 Z2121 109),Z5579,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2844,(R Z6448 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4250,(R (R Z7545 u64 64) u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1343,Z5222,Z1343,Z1343⟩,⟨(R u45 Z2332 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6648,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4458 u60 60) u124 124),(R (R Z7684 u64 64) u88 88),(R Z692 u16 16)⟩,⟨(R u29 Z1505 29),Z5325,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),(R (R Z5869 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,(R Z6860 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z967,Z4692,(R Z7836 u64 64),Z967⟩,⟨Z1826,(R (R Z5451 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u49 Z2682 49),Z6180,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3651,(R Z7087 u104 104),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,Z7092,(R u1 Z7 1)⟩,⟨Z979,Z4701,Z979,Z979⟩,⟨Z1831,Z5459,Z1831,Z1831⟩,⟨(R u113 Z2720 113),(R Z6198 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3882,(R Z7323 u99 99),(R u72 Z179 72)⟩,⟨Z1146,Z5125,Z1146,Z1146⟩,⟨(R u106 Z2172 106),(R (R Z5585 u60 60) u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2853,(R (R Z6462 u88 88) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z415 1),Z4270,Z7555,(R u1 Z415 1)⟩,⟨(R Z1356 u92 92),Z5230,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5712,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3158,Z6660,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z708 80),Z4467,(R (R Z7735 u98 98) u99 99),(R u80 Z708 80)⟩,⟨(R u29 Z1510 29),(R (R Z5337 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2518 113),Z5958,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3382,(R Z6868 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R Z7138 u99 99),(R u65 Z30 65)⟩,⟨(R u28 Z998 28),Z5059,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5500 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2769,Z6268,Z2769,Z2769⟩⟩,⟨⟨Z266,Z4140,(R (R Z7369 u64 64) u99 99),Z266⟩,⟨Z1190,(R (R Z5154 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2209,Z5616,Z2209,Z2209⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6540 u98 98) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u106 Z505 106),Z4320,(R (R Z7597 u99 99) u104 104),(R u106 Z505 106)⟩,⟨(R Z1407 u92 92),Z5249,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2398 45),(R (R Z5747 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3237,Z6759,Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4520,(R Z7761 u98 98),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1566 29),Z5376,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2550 113),Z6010,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,(R Z6947 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,Z7183,(R u65 Z62 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5082,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1974 u104 104),Z5520,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2785,(R Z6368 u99 99),Z2785,Z2785⟩⟩,⟨⟨Z293,(R (R Z4178 u60 60) u124 124),(R Z7500 u64 64),Z293⟩,⟨Z1216,(R (R Z5190 u60 60) u124 124),Z1216,Z1216⟩,⟨(R (R Z2263 u42 42) u60 60),Z5648,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u106 Z2982 106),(R (R Z6572 u99 99) u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z555,Z4373,(R (R (R Z7644 u88 88) u98 98) u104 104),Z555⟩,⟨(R u29 Z1471 29),Z5280,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5804 u60 60) u124 124),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3305,(R Z6810 u104 104),Z3305,Z3305⟩⟩,⟨⟨Z894,Z4568,(R (R Z7786 u64 64) u99 99),Z894⟩,⟨(R u80 Z1642 80),(R (R Z5409 u60 60) u124 124),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2602 113),(R Z6056 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3540,(R Z6994 u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3850,(R (R Z7257 u99 99) u104 104),(R u1 Z103 1)⟩,⟨Z1111,Z5103,Z1111,Z1111⟩,⟨(R (R Z2052 u8 8) u39 39),Z5553,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2827 103),(R Z6416 u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4219,(R (R Z7531 u99 99) u104 104),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1299 93),Z5209,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2319 109),(R (R Z5677 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3041,(R Z6604 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4416,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1494 93),Z5309,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2500 49),Z5858,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3333,(R (R Z6848 u99 99) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z932,Z4615,(R (R Z7811 u64 64) u104 104),Z932⟩,⟨(R Z1788 u39 39),Z5433,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,(R Z6124 u88 88),Z2666,Z2666⟩,⟨Z3620,Z7029,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3697,(R Z7106 u64 64),(R u1 Z16 1)⟩,⟨Z985,Z4716,Z985,Z985⟩,⟨Z1835,Z5464,Z1835,Z1835⟩,⟨Z2742,Z6212,Z2742,Z2742⟩⟩,⟨⟨(R Z191 u76 76),Z4123,(R (R Z7335 u88 88) u104 104),(R Z191 u76 76)⟩,⟨Z1151,Z5132,Z1151,Z1151⟩,⟨(R u106 Z2181 106),Z5593,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2864 u64 64),(R Z6472 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4278,(R (R Z7570 u88 88) u104 104),(R u65 Z446 65)⟩,⟨Z1360,Z5234,Z1360,Z1360⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5720,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3183,Z6682,Z3183,Z3183⟩⟩,⟨⟨Z724,Z4471,(R (R (R Z7740 u64 64) u98 98) u99 99),Z724⟩,⟨(R u93 Z1530 93),Z5343,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2522,Z5980,Z2522,Z2522⟩,⟨Z3434,Z6887,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3761,(R Z7146 u104 104),Z35⟩,⟨Z1002,Z5063,Z1002,Z1002⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5504,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2773,Z6278,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z275 72),Z4147,(R (R Z7376 u64 64) u104 104),(R u72 Z275 72)⟩,⟨(R Z1197 u88 88),(R (R Z5162 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2225,(R (R Z5622 u60 60) u124 124),Z2225,Z2225⟩,⟨(R u49 Z2907 49),(R Z6546 u98 98),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z515 12),Z4334,(R Z7605 u104 104),(R u12 Z515 12)⟩,⟨(R Z1411 u92 92),Z5256,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5751 u60 60) u124 124),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3258,(R Z6771 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4538,(R (R Z7769 u99 99) u104 104),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1580 93),Z5380,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),Z6018,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,Z6952,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R Z7206 u99 99),(R u65 Z67 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5086,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u103 Z2023 103),Z5528,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2802,Z6380,Z2802,Z2802⟩⟩,⟨⟨Z317,Z4184,(R Z7505 u88 88),Z317⟩,⟨(R Z1225 u8 8),Z5194,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u106 Z2279 106),Z5652,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u106 Z2992 106),(R Z6580 u99 99),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z559 u76 76),Z4380,(R (R (R Z7651 u64 64) u88 88) u98 98),(R Z559 u76 76)⟩,⟨(R u29 Z1476 29),Z5284,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2473,(R (R Z5808 u60 60) u124 124),Z2473,Z2473⟩,⟨(R Z3313 u124 124),(R (R Z6820 u88 88) u99 99),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z906,(R (R Z4580 u60 60) u124 124),(R Z7797 u104 104),Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5415 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6068 u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3547,(R (R Z7001 u99 99) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3857,(R (R Z7271 u64 64) u104 104),(R u65 Z116 65)⟩,⟨Z1118,Z5110,Z1118,Z1118⟩,⟨(R Z2056 u8 8),Z5558,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2831,Z6426,Z2831,Z2831⟩⟩,⟨⟨(R u103 Z342 103),Z4235,(R (R Z7538 u64 64) u99 99),(R u103 Z342 103)⟩,⟨Z1316,Z5213,Z1316,Z1316⟩,⟨(R u109 Z2323 109),Z5696,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3045,(R Z6612 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4430,(R Z7671 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),Z5314,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2506 113),Z5862,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,(R Z6852 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z941,Z4679,(R (R Z7816 u64 64) u104 104),Z941⟩,⟨Z1819,(R (R Z5440 u60 60) u124 124),Z1819,Z1819⟩,⟨(R Z2675 u124 124),(R Z6140 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3637,Z7054,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R (R Z7117 u64 64) u88 88),(R u65 Z22 65)⟩,⟨Z990,(R (R Z4724 u60 60) u124 124),Z990,Z990⟩,⟨Z1864,Z5477,Z1864,Z1864⟩,⟨Z2751,(R Z6232 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z226 65),Z4130,(R (R Z7342 u64 64) u88 88),(R u65 Z226 65)⟩,⟨Z1156,Z5137,Z1156,Z1156⟩,⟨(R u106 (R Z2186 u98 98) 106),Z5602,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z2868,(R Z6484 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u12 Z460 12),Z4296,(R (R Z7577 u64 64) u88 88),(R u12 Z460 12)⟩,⟨Z1376,Z5241,Z1376,Z1376⟩,⟨(R u109 Z2364 109),Z5724,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3206,(R Z6708 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4502 u60 60) u124 124),(R (R Z7744 u98 98) u104 104),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),Z5357,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2526 49),(R Z5992 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3456,Z6903,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,Z7153,(R u1 Z39 1)⟩,⟨(R u28 Z1007 28),Z5069,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1937,Z5508,Z1937,Z1937⟩,⟨Z2777,(R Z6292 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z284 72),Z4152,(R Z7489 u88 88),(R u72 Z284 72)⟩,⟨Z1202,Z5179,Z1202,Z1202⟩,⟨Z2238,(R (R Z5640 u60 60) u124 124),Z2238,Z2238⟩,⟨Z2946,(R Z6554 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z519 12),Z4349,(R Z7609 u104 104),(R u12 Z519 12)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5263,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5759,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3263,Z6793,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4543 u60 60) u124 124),(R (R Z7773 u99 99) u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5386,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),(R Z6028 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3501,(R Z6963 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R Z7214 u64 64),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z5090,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5533,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2816 103),Z6392,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4200,(R Z7510 u88 88),(R (R Z324 u8 8) u39 39)⟩,⟨(R u29 Z1260 29),Z5199,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2303 45),Z5659,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3012,(R Z6588 u99 99),Z3012,Z3012⟩⟩,⟨⟨(R Z563 u76 76),Z4388,(R (R Z7655 u88 88) u99 99),(R Z563 u76 76)⟩,⟨(R u93 Z1486 93),Z5301,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u104 104),Z5812,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3318,(R (R Z6828 u64 64) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z921,Z4599,(R Z7801 u104 104),Z921⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5419,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2649 u60 60),Z6080,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3595,(R (R Z7008 u64 64) u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R Z7310 u98 98),(R u65 Z128 65)⟩,⟨Z1128,Z5114,Z1128,Z1128⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5576,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2840,Z6434,Z2840,Z2840⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4243 u60 60) u124 124),(R Z7542 u104 104),(R u103 Z346 103)⟩,⟨Z1327,(R (R Z5219 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u109 Z2328 109),Z5700,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3050 u124 124),(R (R Z6626 u64 64) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4447,(R Z7678 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z5322,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,(R Z6856 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z959,(R (R Z4684 u60 60) u124 124),Z7825,Z959⟩,⟨Z1823,Z5445,Z1823,Z1823⟩,⟨(R Z2679 u124 124),Z6156,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3644,(R Z7083 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R Z7131 u98 98),(R u65 Z26 65)⟩,⟨(R u28 Z994 28),Z4731,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R (R Z1868 u98 98) u99 99),(R (R Z5496 u60 60) u124 124),(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨Z2762,(R Z6256 u98 98),Z2762,Z2762⟩⟩,⟨⟨Z244,Z4134,(R Z7357 u98 98),Z244⟩,⟨Z1169,(R (R Z5145 u60 60) u124 124),Z1169,Z1169⟩,⟨Z2197,Z5606,Z2197,Z2197⟩,⟨(R Z2888 u88 88),(R (R Z6492 u64 64) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4303 u60 60) u124 124),(R Z7591 u98 98),(R u106 Z495 106)⟩,⟨Z1402,Z5245,Z1402,Z1402⟩,⟨(R u45 Z2385 45),Z5741,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,(R Z6739 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z758 80),Z4511,(R Z7749 u98 98),(R u80 Z758 80)⟩,⟨(R u29 Z1555 29),Z5368,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),(R Z6000 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3463,(R Z6922 u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R Z7169 u64 64),(R u1 Z43 1)⟩,⟨Z1019,Z5073,Z1019,Z1019⟩,⟨Z1946,Z5516,Z1946,Z1946⟩,⟨Z2781,(R Z6356 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z288 72),Z4168,Z7494,(R u72 Z288 72)⟩,⟨Z1208,Z5183,Z1208,Z1208⟩,⟨Z2242,(R (R Z5644 u60 60) u124 124),Z2242,Z2242⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z6564 u98 98),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z538,(R (R Z4360 u60 60) u124 124),Z7625,Z538⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5271,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R Z2456 u64 64),Z5785,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3298,Z6800,Z3298,Z3298⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4551,(R (R Z7781 u64 64) u99 99),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z5404,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2588 49),Z6048,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3528,(R Z6975 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3842,(R (R Z7237 u64 64) u88 88),(R u1 Z99 1)⟩,⟨Z1091,(R (R Z5099 u60 60) u124 124),Z1091,Z1091⟩,⟨Z2042,(R (R Z5539 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2820,(R Z6404 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4211,(R Z7524 u98 98),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1286 93),(R (R Z5205 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2315 109),(R (R Z5669 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3018,(R (R Z6598 u64 64) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4408,(R (R Z7661 u88 88) u104 104),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1490 93),Z5305,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2494 49),Z5853,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3325,(R Z6842 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z927,Z4608,(R (R Z7807 u64 64) u104 104),Z927⟩,⟨(R Z1737 u42 42),Z5429,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2654 u60 60),Z6096,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3615,(R Z7013 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3878,Z7315,(R Z164 u8 8)⟩,⟨(R Z1142 u88 88),Z5121,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2122 109),Z5580,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,(R (R Z6454 u88 88) u98 98),Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4251,Z7546,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1352,Z5223,Z1352,Z1352⟩,⟨(R u45 Z2333 45),(R (R Z5706 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6652 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4459 u60 60) u124 124),(R (R Z7686 u64 64) u88 88),(R Z693 u16 16)⟩,⟨(R u29 Z1506 29),Z5328,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),(R (R Z5870 u60 60) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3372,(R (R Z6862 u64 64) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z968,(R (R Z4697 u60 60) u124 124),Z7844,Z968⟩,⟨Z1827,Z5452,Z1827,Z1827⟩,⟨(R u113 Z2708 113),Z6182,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3672,Z7088,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,Z7093,(R u1 Z8 1)⟩,⟨Z980,(R (R Z4711 u60 60) u124 124),Z980,Z980⟩,⟨Z1832,Z5460,Z1832,Z1832⟩,⟨Z2731,(R Z6200 u99 99),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z180 72),Z3884,Z7327,(R u72 Z180 72)⟩,⟨(R Z1147 u88 88),Z5126,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2174 106),Z5586,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2856,(R (R Z6464 u88 88) u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z434 65),Z4273,(R Z7556 u64 64),(R u65 Z434 65)⟩,⟨(R Z1357 u92 92),Z5231,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2357 109),Z5713,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3179 u64 64),Z6668,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 Z709 80),Z4468,(R (R Z7736 u98 98) u99 99),(R u80 Z709 80)⟩,⟨(R u93 Z1527 93),Z5338,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),Z5974,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3384,(R Z6873 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R Z7139 u99 99),(R u65 Z31 65)⟩,⟨Z999,Z5060,Z999,Z999⟩,⟨(R u109 Z1905 109),Z5501,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,Z6272,Z2770,Z2770⟩⟩,⟨⟨Z267,Z4143,(R Z7370 u104 104),Z267⟩,⟨Z1193,Z5155,Z1193,Z1193⟩,⟨Z2210,Z5619,Z2210,Z2210⟩,⟨Z2893,(R Z6541 u98 98),Z2893,Z2893⟩⟩,⟨⟨(R Z506 u76 76),Z4326,(R Z7598 u99 99),(R Z506 u76 76)⟩,⟨(R Z1408 u92 92),Z5253,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2409 109),Z5748,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3242,Z6766,Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4529,(R (R Z7762 u64 64) u98 98),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1567 29),Z5377,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2552 113),Z6012,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,(R Z6949 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,Z7184,(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),Z5083,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1975 u98 98),Z5521,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2786,Z6377,Z2786,Z2786⟩⟩,⟨⟨Z298,(R (R Z4179 u60 60) u124 124),(R (R Z7502 u88 88) u98 98),Z298⟩,⟨Z1219,(R (R Z5191 u60 60) u124 124),Z1219,Z1219⟩,⟨(R u106 Z2269 106),Z5649,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u106 Z2989 106),(R Z6574 u99 99),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z556,Z4374,(R (R Z7645 u88 88) u98 98),Z556⟩,⟨(R u29 Z1472 29),Z5281,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5805,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3306,Z6812,Z3306,Z3306⟩⟩,⟨⟨Z900,Z4576,(R Z7789 u99 99),Z900⟩,⟨(R u80 Z1648 80),Z5410,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2603 113),(R Z6062 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3542,(R Z6995 u98 98),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3852,(R Z7259 u99 99),(R u1 Z104 1)⟩,⟨Z1114,Z5104,Z1114,Z1114⟩,⟨(R (R Z2053 u8 8) u39 39),Z5554,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2828,(R Z6418 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4220,(R Z7532 u99 99),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1304,Z5210,Z1304,Z1304⟩,⟨(R u109 Z2320 109),Z5693,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3042,(R Z6606 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4420,(R Z7667 u88 88),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1495 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2502 49),Z5859,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3334,(R Z6849 u99 99),Z3334,Z3334⟩⟩,⟨⟨Z933,Z4616,(R Z7812 u104 104),Z933⟩,⟨Z1789,Z5434,Z1789,Z1789⟩,⟨Z2667,(R Z6132 u98 98),Z2667,Z2667⟩,⟨Z3632,(R Z7030 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3699,(R (R Z7108 u88 88) u98 98),(R u1 Z18 1)⟩,⟨Z986,Z4720,Z986,Z986⟩,⟨Z1836,(R (R Z5470 u60 60) u124 124),Z1836,Z1836⟩,⟨Z2748,Z6214,Z2748,Z2748⟩⟩,⟨⟨Z194,Z4124,(R Z7336 u88 88),Z194⟩,⟨Z1152,Z5133,Z1152,Z1152⟩,⟨(R u106 (R Z2183 u98 98) 106),(R (R Z5595 u60 60) u124 124),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R Z2865 u64 64),(R Z6474 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4279,(R Z7571 u88 88),(R u65 Z447 65)⟩,⟨(R u28 Z1368 28),Z5235,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5721,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3195,Z6684,Z3195,Z3195⟩⟩,⟨⟨(R Z745 u16 16),Z4476,(R (R Z7741 u98 98) u104 104),(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),Z5347,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),(R Z5982 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3451,(R Z6893 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R Z7147 u104 104),(R u1 Z36 1)⟩,⟨(R u28 Z1003 28),Z5064,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1924,Z5505,Z1924,Z1924⟩,⟨Z2774,Z6280,Z2774,Z2774⟩⟩,⟨⟨(R u72 Z276 72),Z4148,Z7378,(R u72 Z276 72)⟩,⟨(R Z1198 u88 88),Z5163,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2231,Z5623,Z2231,Z2231⟩,⟨(R u113 Z2921 113),(R Z6548 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z516 12),Z4335,(R Z7606 u104 104),(R u12 Z516 12)⟩,⟨Z1412,Z5257,Z1412,Z1412⟩,⟨(R u109 Z2420 109),Z5752,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3259,Z6772,Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4540,(R (R Z7770 u99 99) u104 104),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1581 93),Z5381,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,Z6020,Z2575,Z2575⟩,⟨Z3496,Z6953,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R Z7207 u104 104),(R u65 Z69 65)⟩,⟨Z1042,Z5087,Z1042,Z1042⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R Z5529 u60 60) u124 124),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2805,Z6382,Z2805,Z2805⟩⟩,⟨⟨(R Z321 u8 8),Z4187,(R Z7506 u88 88),(R Z321 u8 8)⟩,⟨(R Z1227 u8 8),Z5195,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5654,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2994 u124 124),(R Z6582 u99 99),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4383,(R (R (R Z7652 u88 88) u99 99) u104 104),(R Z560 u76 76)⟩,⟨(R u29 Z1483 29),Z5298,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2474 80),Z5809,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3315 u124 124),(R (R Z6821 u88 88) u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z907,Z4584,(R Z7798 u104 104),Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5416 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6070 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3553,(R Z7002 u99 99),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,Z7285,(R u65 Z117 65)⟩,⟨Z1119,Z5111,Z1119,Z1119⟩,⟨Z2083,Z5573,Z2083,Z2083⟩,⟨(R u103 Z2832 103),Z6428,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z343,Z4239,(R Z7539 u104 104),Z343⟩,⟨(R u28 Z1321 28),Z5216,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2324 109),Z5697,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3046 u124 124),(R Z6616 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4433,(R (R Z7672 u64 64) u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1499 93),Z5317,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2507 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3340,(R Z6853 u99 99),Z3340,Z3340⟩⟩,⟨⟨Z955,Z4680,(R (R Z7817 u64 64) u104 104),Z955⟩,⟨Z1820,Z5441,Z1820,Z1820⟩,⟨(R Z2676 u124 124),Z6148,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3639,(R Z7058 u98 98),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R (R Z7128 u98 98) u99 99),(R u65 Z23 65)⟩,⟨(R u28 Z991 28),(R (R Z4726 u60 60) u124 124),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R (R (R Z1865 u98 98) u99 99) u104 104),(R (R Z5478 u60 60) u124 124),(R (R (R Z1865 u98 98) u99 99) u104 104),(R (R (R Z1865 u98 98) u99 99) u104 104)⟩,⟨Z2753,Z6244,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),Z4131,(R (R Z7353 u98 98) u99 99),(R u65 Z232 65)⟩,⟨Z1158,Z5139,Z1158,Z1158⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5603,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z2871,(R Z6486 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u12 Z471 12),Z4298,(R (R Z7588 u98 98) u99 99),(R u12 Z471 12)⟩,⟨Z1380,Z5242,Z1380,Z1380⟩,⟨(R u109 Z2365 109),Z5738,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3207,(R Z6712 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4503 u60 60) u124 124),(R (R Z7745 u98 98) u104 104),(R u80 Z755 80)⟩,⟨(R u93 Z1535 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2527 49),(R Z5994 u99 99),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3458,(R Z6907 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R Z7157 u64 64),(R u1 Z40 1)⟩,⟨Z1008,(R (R Z5070 u60 60) u124 124),Z1008,Z1008⟩,⟨Z1940,Z5510,Z1940,Z1940⟩,⟨Z2778,Z6350,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z285 72),Z4155,(R Z7491 u98 98),(R u72 Z285 72)⟩,⟨Z1203,(R (R Z5180 u60 60) u124 124),Z1203,Z1203⟩,⟨(R Z2239 u99 99),Z5641,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2953,(R Z6556 u98 98),Z2953,Z2953⟩⟩,⟨⟨(R u12 Z522 12),Z4356,(R (R Z7611 u64 64) u104 104),(R u12 Z522 12)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5264,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2424 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3292,(R Z6794 u88 88),Z3292,Z3292⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4546,(R (R (R Z7775 u64 64) u99 99) u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z5387 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2579 49),Z6032,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3505,(R (R Z6972 u88 88) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3827,(R Z7217 u98 98),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z5091,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5536,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2817,(R Z6398 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4201,(R (R Z7511 u64 64) u88 88),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1261 29),Z5202,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2312 45),(R (R Z5660 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3015,(R Z6592 u99 99),Z3015,Z3015⟩⟩,⟨⟨(R u12 Z567 12),Z4400,(R (R Z7658 u88 88) u99 99),(R u12 Z567 12)⟩,⟨(R u93 Z1487 93),Z5302,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),(R (R Z5814 u60 60) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3319,(R (R Z6839 u98 98) u99 99),Z3319,Z3319⟩⟩,⟨⟨Z923,Z4600,(R (R Z7802 u64 64) u104 104),Z923⟩,⟨(R Z1734 u42 42),Z5425,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2651,Z6082,Z2651,Z2651⟩,⟨Z3596,(R Z7009 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3874,(R Z7311 u99 99),(R Z139 u99 99)⟩,⟨Z1131,Z5116,Z1131,Z1131⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5577,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2841,Z6436,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4244 u60 60) u124 124),(R Z7543 u104 104),(R u72 Z380 72)⟩,⟨Z1341,Z5220,Z1341,Z1341⟩,⟨Z2329,Z5701,Z2329,Z2329⟩,⟨Z3051,(R (R Z6628 u64 64) u104 104),Z3051,Z3051⟩⟩,⟨⟨Z671,Z4450,(R Z7680 u88 88),Z671⟩,⟨(R u29 Z1503 29),Z5323,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2511 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3353,(R Z6857 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z960,Z4687,Z7833,Z960⟩,⟨Z1824,Z5448,Z1824,Z1824⟩,⟨(R Z2680 u124 124),(R Z6168 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3645,(R Z7085 u98 98),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R Z7132 u98 98),(R u65 Z27 65)⟩,⟨Z995,Z4732,Z995,Z995⟩,⟨(R (R Z1869 u99 99) u104 104),Z5497,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2763,(R Z6258 u99 99),Z2763,Z2763⟩⟩,⟨⟨Z247,Z4135,(R (R Z7361 u64 64) u98 98),Z247⟩,⟨Z1170,Z5146,Z1170,Z1170⟩,⟨Z2198,Z5607,Z2198,Z2198⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6534 u98 98) u99 99),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z502,(R (R Z4304 u60 60) u124 124),(R Z7592 u98 98),Z502⟩,⟨Z1403,Z5246,Z1403,Z1403⟩,⟨(R u45 Z2386 45),Z5742,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3232 u64 64),Z6748,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z776,Z4512,(R Z7750 u98 98),Z776⟩,⟨(R u29 Z1556 29),Z5369,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),Z6004,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3464,(R Z6923 u99 99),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R Z7176 u88 88),(R u1 Z44 1)⟩,⟨Z1025,Z5076,Z1025,Z1025⟩,⟨Z1948,Z5517,Z1948,Z1948⟩,⟨Z2782,(R Z6362 u98 98),Z2782,Z2782⟩⟩,⟨⟨(R u72 Z289 72),Z4171,Z7495,(R u72 Z289 72)⟩,⟨Z1210,(R (R Z5184 u60 60) u124 124),Z1210,Z1210⟩,⟨(R u12 Z2249 12),Z5645,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z2972 u42 42) u60 60),(R (R Z6566 u64 64) u98 98),(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨Z550,Z4362,(R Z7626 u64 64),Z550⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5273,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R Z2457 u16 16),(R (R Z5786 u60 60) u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3299,(R Z6806 u88 88),Z3299,Z3299⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4552,(R Z7782 u99 99),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2589 49),Z6050,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3531,(R (R Z6981 u64 64) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3843,(R (R Z7248 u98 98) u99 99),(R u1 Z100 1)⟩,⟨Z1095,Z5100,Z1095,Z1095⟩,⟨Z2044,Z5540,Z2044,Z2044⟩,⟨(R u103 Z2821 103),(R Z6410 u98 98),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u72 Z332 72),Z4212,(R Z7525 u98 98),(R u72 Z332 72)⟩,⟨(R u93 Z1287 93),Z5206,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2316 109),Z5674,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3023 u60 60),(R (R Z6599 u64 64) u99 99),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4410 u60 60) u124 124),(R (R Z7662 u88 88) u104 104),(R u12 Z574 12)⟩,⟨(R u93 Z1491 93),Z5306,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2495 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3327,(R Z6843 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z928,(R (R Z4609 u60 60) u124 124),(R Z7808 u104 104),Z928⟩,⟨Z1785,Z5430,Z1785,Z1785⟩,⟨Z2660,Z6114,Z2660,Z2660⟩,⟨Z3617,(R (R Z7015 u64 64) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3879,(R Z7319 u64 64),(R u72 Z173 72)⟩,⟨(R Z1143 u88 88),Z5122,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z5581 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2847,(R (R Z6456 u88 88) u98 98),Z2847,Z2847⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4252,Z7547,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1353,Z5224,Z1353,Z1353⟩,⟨(R u45 Z2337 45),Z5707,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6654,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),Z4462,(R (R Z7687 u64 64) u88 88),(R Z694 u16 16)⟩,⟨(R u29 Z1507 29),Z5330,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2515 113),(R (R Z5872 u60 60) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3373,Z6863,Z3373,Z3373⟩⟩,⟨⟨Z969,(R (R Z4698 u60 60) u124 124),Z7846,Z969⟩,⟨Z1828,Z5453,Z1828,Z1828⟩,⟨(R u113 Z2713 113),(R Z6186 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3675,Z7089,Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36449 ok36449)
