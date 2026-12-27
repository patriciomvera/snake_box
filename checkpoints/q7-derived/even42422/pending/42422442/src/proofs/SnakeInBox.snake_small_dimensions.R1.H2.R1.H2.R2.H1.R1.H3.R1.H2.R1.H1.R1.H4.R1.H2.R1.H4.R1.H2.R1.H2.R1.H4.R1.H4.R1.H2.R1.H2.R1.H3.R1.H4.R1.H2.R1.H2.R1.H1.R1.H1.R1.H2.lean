import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s18045 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116558433779736) (lf 286725) (lf 286725)) (node (lf 134702591025317) (lf 118757658886164) (lf 134702591025317) (lf 134702591025317)) (node (lf 15906676933) (lf 7305793441184017317910) (lf 15906676933) (lf 15906676933)) (lf 3342711)) (node (node (lf 24740957888523) (lf 131951999451166) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362543153) (lf 129752774836272) (lf 4362543153) (lf 4362543153)) (node (lf 1974385) (lf 891813885987192880) (lf 1974385) (lf 1974385)) (lf 774706001822973982)) (node (node (lf 10268876937) (lf 17046683720) (lf 10268876937) (lf 10268876937)) (node (lf 7583932489) (lf 8707529810309797806088) (lf 7583932489) (lf 7583932489)) (lf 1139548161054703836) (lf 17046986878)) (node (node (lf 3288653833) (lf 1062934733338279944) (lf 3288653833) (lf 3288653833)) (node (lf 2056403) (lf 8707754992490189996044) (lf 2056403) (lf 2056403)) (lf 3326245) (lf 1135024764781297750))) (node (node (node (lf 7158066364012550996100) (lf 1080947480969412632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 499755) (lf 1130534358420930582) (lf 499755) (lf 499755)) (node (lf 15638257831) (lf 7231871364596804927524) (lf 15638257831) (lf 15638257831)) (lf 810737553325326360)) (node (node (lf 9597722761) (lf 864785691555921964) (lf 9597722761) (lf 9597722761)) (node (lf 97926090784102505085681668) (lf 1130534360702631992) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175186156) (lf 8560172056890246201400) (lf 16175186156) (lf 16175186156)) (lf 1144003926154002462)) (node (node (lf 33537050976269) (lf 9371900858127027437632) (lf 33537050976269) (lf 33537050976269)) (node (lf 12544200348022960848916) (lf 8560036922513145774088) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 8523751521) (lf 1144019869408149568)) (node (node (lf 3154485291) (lf 1130494775330652172) (lf 3154485291) (lf 3154485291)) (node (lf 16980353181) (lf 118756785651726) (lf 16980353181) (lf 16980353181)) (lf 3350935) (lf 6346382606463792283672))) (node (node (node (lf 13221666949) (lf 95667980976156) (lf 13221666949) (lf 13221666949)) (node (lf 9224227824150015983770) (lf 1130534359360454692) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 68727060930637) (lf 972878685588095012) (lf 68727060930637) (lf 68727060930637)) (lf 1080947480969371672)) (node (node (lf 117110136316053) (lf 95662612480046) (lf 117110136316053) (lf 117110136316053)) (node (lf 126458200121538) (lf 138003206422598) (lf 126458200121538) (lf 126458200121538)) (node (lf 16980549845) (lf 1044953874094161990) (lf 16980549845) (lf 16980549845)) (lf 1135014320024813612)) (node (node (lf 1843357) (lf 1144052852273938508) (lf 1843357) (lf 1843357)) (node (lf 65426781003799) (lf 8560172030501967134728) (lf 65426781003799) (lf 65426781003799)) (lf 3449251) (lf 138551552344136)) (node (node (lf 1062952877763625100) (lf 1098963530625744908) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101305049) (lf 8560027921910960783380) (lf 15101305049) (lf 15101305049)) (lf 3211601) (lf 9297870665461944008728))) (node (node (node (lf 11208351879) (lf 1134992876326453276) (lf 11208351879) (lf 11208351879)) (node (lf 16980091061) (lf 1071947981182058534) (lf 16980091061) (lf 16980091061)) (node (lf 1957999) (lf 9076843009546522525732) (lf 1957999) (lf 1957999)) (lf 878307490923020316)) (node (node (lf 963853893275631750) (lf 954862082686812212) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5302231115) (lf 1071984265065775208) (lf 5302231115) (lf 5302231115)) (lf 16443580601) (lf 1135006073083625524)) (node (node (lf 99517413499013) (lf 698140414741495816) (lf 99517413499013) (lf 99517413499013)) (node (lf 15101272279) (lf 6789140486433576091660) (lf 15101272279) (lf 15101272279)) (lf 3326231) (lf 138546787237955)) (node (node (lf 4362477615) (lf 1044920335231418382) (lf 4362477615) (lf 4362477615)) (node (lf 1925315) (lf 6125057705276382412822) (lf 1925315) (lf 1925315)) (lf 3178857) (lf 783709903146827800)))) (node (node (node (node (lf 1138821) (lf 139648178307096) (lf 1138821) (lf 1138821)) (node (lf 9002839869819446395028) (lf 1071941933398343700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15369543845) (lf 8781532967083465801750) (lf 15369543845) (lf 15369543845)) (lf 3391869)) (node (node (lf 11611119757) (lf 1144001175227039774) (lf 11611119757) (lf 11611119757)) (node (lf 106115624304824) (lf 134150821412912) (lf 106115624304824) (lf 106115624304824)) (node (lf 7584210993) (lf 118760409694256) (lf 7584210993) (lf 7584210993)) (lf 89620801454110)) (node (node (lf 119309428007061) (lf 15033172044) (lf 119309428007061) (lf 119309428007061)) (node (lf 1513271053890715720) (lf 8559964864919107715080) (lf 1513271053890715720) (lf 1513271053890715720)) (lf 9335178535360133824700) (lf 107215269232704)) (node (node (lf 7046750217) (lf 1098963530357309448) (lf 7046750217) (lf 7046750217)) (node (lf 1810525) (lf 6125057700878335901710) (lf 1810525) (lf 1810525)) (lf 3326247) (lf 1144031961552699459))) (node (node (node (lf 4630585349) (lf 1143997876692156440) (lf 4630585349) (lf 4630585349)) (node (lf 1548467) (lf 90170355744804) (lf 1548467) (lf 1548467)) (node (lf 16577781959) (lf 8707610890496253411364) (lf 16577781959) (lf 16577781959)) (lf 878307490654584856)) (node (node (lf 9530605704) (lf 94563235102764) (lf 9530605704) (lf 9530605704)) (node (lf 125358554259650) (lf 118760410406980) (lf 125358554259650) (lf 125358554259650)) (node (lf 7986913395) (lf 8560181064089500958776) (lf 7986913395) (lf 7986913395)) (lf 810742501865848876)) (node (node (lf 10537312397) (lf 5235114056) (lf 10537312397) (lf 10537312397)) (node (lf 134704738771141) (lf 891787497708060680) (lf 134704738771141) (lf 134704738771141)) (lf 8389533761) (lf 10939367496)) (node (node (lf 59926672416805) (lf 1130504670935449612) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376054815) (lf 8560181040999756775438) (lf 6376054815) (lf 6376054815)) (lf 3178821) (lf 702645109585575960))) (node (node (node (lf 1543577607) (lf 810733699934355484) (lf 1543577607) (lf 1543577607)) (node (lf 4362575901) (lf 137999849750566) (lf 4362575901) (lf 4362575901)) (node (lf 110016824881924623630630988) (lf 972885282657959972) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 1135014318682636312)) (node (node (lf 7822230218758660702340) (lf 954858784151945262) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1035945575395639430) (lf 1130533262130511942) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298262528114529304756) (lf 1108004268877463622) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 107214061273134)) (node (node (lf 15101075609) (lf 9298239994716249522262) (lf 15101075609) (lf 15101075609)) (node (lf 12618104422856248672278) (lf 8560181037701221892104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326217) (lf 116559171977292)) (node (node (lf 61026184060943) (lf 698140415144149006) (lf 61026184060943) (lf 61026184060943)) (node (lf 942181) (lf 882786895388868628) (lf 942181) (lf 942181)) (lf 3391829) (lf 94568200896536))) (node (node (node (lf 13356032135) (lf 8855392004271011168284) (lf 13356032135) (lf 13356032135)) (node (lf 4362592303) (lf 1107976778201088038) (lf 4362592303) (lf 4362592303)) (node (lf 110620845065368920025317422) (lf 118758396264486) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 954852741669879836)) (node (node (lf 31337759301653) (lf 12885524544) (lf 31337759301653) (lf 31337759301653)) (node (lf 7315496973) (lf 1108013062084804712) (lf 7315496973) (lf 7315496973)) (lf 135256306548920) (lf 589891)) (node (node (lf 1026919682161262724) (lf 1130494775062216712) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 123709622493337) (lf 8560027917512914272268) (lf 123709622493337) (lf 123709622493337)) (lf 3375389) (lf 963886874261880867)) (node (node (lf 7583834161) (lf 1071941932995690510) (lf 7583834161) (lf 7583834161)) (node (lf 7315726437) (lf 7305649325995941199894) (lf 7315726437) (lf 7315726437)) (lf 3195245) (lf 7084360455804573614104)))) (node (node (node (node (lf 1138823) (lf 7822284261949826400280) (lf 1138823) (lf 1138823)) (node (lf 4362543157) (lf 747682760361295894) (lf 4362543157) (lf 4362543157)) (node (lf 7047274567) (lf 8560181045397803286550) (lf 7047274567) (lf 7047274567)) (lf 3383707)) (node (node (lf 43433863667727) (lf 783720898263105580) (lf 43433863667727) (lf 43433863667727)) (node (lf 680003) (lf 1130511270958104632) (lf 680003) (lf 680003)) (node (lf 925801) (lf 1044943972181000240) (lf 925801) (lf 925801)) (lf 954852741804097566)) (node (node (lf 119309428007049) (lf 131955757547606) (lf 119309428007049) (lf 119309428007049)) (node (lf 16309199059) (lf 7305649318299359805448) (lf 16309199059) (lf 16309199059)) (lf 1148555360443678942) (lf 954870336271843392)) (node (node (lf 3825508361) (lf 698136016963354636) (lf 3825508361) (lf 3825508361)) (node (lf 8389369933) (lf 7305649321597894688782) (lf 8389369933) (lf 8389369933)) (lf 3178801) (lf 1135030262339436640))) (node (node (node (lf 4630814725) (lf 9298113859841822457880) (lf 4630814725) (lf 4630814725)) (node (lf 1564851) (lf 891802896575283236) (lf 1564851) (lf 1564851)) (node (lf 13282160193960349040712) (lf 882795691481890852) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 107212584845336)) (node (node (lf 1220629) (lf 1135001672419475500) (lf 1220629) (lf 1220629)) (node (lf 1026937276495052932) (lf 1062957274601717828) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727329415253) (lf 9002902928456405270596) (lf 68727329415253) (lf 68727329415253)) (lf 94568939356204)) (node (node (lf 10551960982613777399822) (lf 117653516173384) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 134704470204565) (lf 1071931485487235080) (lf 134704470204565) (lf 134704470204565)) (lf 3187075) (lf 13086867528)) (node (node (lf 90673421184014633310388236) (lf 1130512367516958732) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 17114603743) (lf 7231799298206673846292) (lf 17114603743) (lf 17114603743)) (lf 3342661) (lf 9297861658262689251352))) (node (node (node (lf 4764852231) (lf 116558702215196) (lf 4764852231) (lf 4764852231)) (node (lf 4094009373) (lf 891803996086911014) (lf 4094009373) (lf 4094009373)) (node (lf 132507057873069) (lf 8560181053094384680996) (lf 132507057873069) (lf 132507057873069)) (lf 734173611149213724)) (node (node (lf 47830433718291) (lf 12080185396) (lf 47830433718291) (lf 47830433718291)) (node (lf 7047028807) (lf 1130537660177088582) (lf 7047028807) (lf 7047028807)) (node (lf 17114783975) (lf 8781713156148537688168) (lf 17114783975) (lf 17114783975)) (lf 1135002774548742190)) (node (node (lf 319523) (lf 85221278965768) (lf 319523) (lf 319523)) (node (lf 135804116066455) (lf 1062968268442927112) (lf 135804116066455) (lf 135804116066455)) (lf 3293453) (lf 131954482479180)) (node (node (lf 855780147877691534) (lf 1130494775464869902) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 106994141370981130044981282) (lf 972878684514353172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359067) (lf 774702704026288152))) (node (node (node (lf 9740205143286557491204) (lf 774706002426953758) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8523341855) (lf 107762541953072) (lf 8523341855) (lf 8523341855)) (node (lf 132507192058031) (lf 7305793449980110340134) (lf 132507192058031) (lf 132507192058031)) (lf 1008895937198424092)) (node (node (lf 1261038683667218452) (lf 138551351017536) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 5302181903) (lf 8559919828922833928200) (lf 5302181903) (lf 5302181903)) (lf 1040507) (lf 14228414548)) (node (node (lf 126455515504802) (lf 882790748243132424) (lf 126455515504802) (lf 126455515504802)) (node (lf 1007699) (lf 118756651433996) (lf 1007699) (lf 1007699)) (lf 3522845) (lf 1080980471888609364)) (node (node (lf 1482805) (lf 675621316220600340) (lf 1482805) (lf 1482805)) (node (lf 7315693605) (lf 972868789043773462) (lf 7315693605) (lf 7315693605)) (lf 3162479) (lf 7822230218754297856024)))) (node (node (node (node (lf 1335435) (lf 9371810764144247308312) (lf 1335435) (lf 1335435)) (node (lf 1405158271937314840) (lf 1130511268676403222) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6912794663) (lf 9076689879462610255894) (lf 6912794663) (lf 6912794663)) (lf 711652308504789016)) (node (node (lf 9961593105864873598982) (lf 11543314476) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1728707) (lf 1044936279022436408) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 130856380121136) (lf 132507192107241) (lf 132507192107241)) (lf 1080950779504255006)) (node (node (lf 1286299) (lf 1080969471202017344) (lf 1286299) (lf 1286299)) (node (lf 46734814781461) (lf 747672308155727880) (lf 46734814781461) (lf 46734814781461)) (lf 9408965512754617893054) (lf 1080969474624847936)) (node (node (lf 7046897713) (lf 698140415009931276) (lf 7046897713) (lf 7046897713)) (node (lf 16980386013) (lf 9002749776382260445198) (lf 16980386013) (lf 16980386013)) (lf 3277113) (lf 1144046259834699888))) (node (node (node (lf 13221568645) (lf 86871887822876) (lf 13221568645) (lf 13221568645)) (node (lf 1466523) (lf 1130531060825522212) (lf 1466523) (lf 1466523)) (node (lf 7449976939) (lf 1098968476816900132) (lf 7449976939) (lf 7449976939)) (lf 954846689523687448)) (node (node (lf 46731190542357) (lf 11677532206) (lf 46731190542357) (lf 46731190542357)) (node (lf 98530627489893313900199942) (lf 1130537660042870852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443662549) (lf 1098997069488488516) (lf 16443662549) (lf 16443662549)) (lf 963877534184423468)) (node (node (lf 1843359) (lf 1080981565829988424) (lf 1843359) (lf 1843359)) (node (lf 9002984002601856041108) (lf 8560117987306438590472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260675) (lf 117658683621448)) (node (node (lf 846771849111306380) (lf 1062934733606715404) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1144037465621446814) (lf 6789140490831622602772) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3293511) (lf 6641539518842936737816))) (node (node (node (lf 10134560903) (lf 85767007830044) (lf 10134560903) (lf 10134560903)) (node (lf 12953559213) (lf 1044926383417786406) (lf 12953559213) (lf 12953559213)) (node (lf 1135039063399416036) (lf 1044953871812460580) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 810737553593761820)) (node (node (lf 10256777027746147745798) (lf 7822284277342989189172) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4899512329) (lf 129756868862060) (lf 4899512329) (lf 4899512329)) (lf 16577798361) (lf 107214463893556)) (node (node (lf 1466531) (lf 1130480481410842632) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061472918) (lf 6051171644292049518604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326223) (lf 117653516173379)) (node (node (lf 1071961176664227982) (lf 882790748645785614) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1876131) (lf 8560172037099036901396) (lf 1876131) (lf 1876131)) (lf 3318163) (lf 9371720692151699734552))) (node (node (node (lf 1006739467) (lf 10603790366) (lf 1006739467) (lf 1006739467)) (node (lf 12819226783) (lf 14496784432) (lf 12819226783) (lf 12819226783)) (node (lf 1080995317913796782) (lf 1044953871946678310) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1134992876326379548)) (node (node (lf 12416393367) (lf 14362001480) (lf 12416393367) (lf 12416393367)) (node (lf 6510207053) (lf 7231790284410349322248) (lf 6510207053) (lf 6510207053)) (lf 2056427) (lf 15033172035)) (node (node (lf 3825524773) (lf 118757658787848) (lf 3825524773) (lf 3825524773)) (node (lf 2056413) (lf 972885281047347212) (lf 2056413) (lf 2056413)) (lf 3490079) (lf 1144030864524427348)) (node (node (lf 64325255864357) (lf 828747553519894548) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443580645) (lf 118757322522646) (lf 16443580645) (lf 16443580645)) (lf 3482023) (lf 105563317338136))))) (node (node (node (node (node (lf 90119) (lf 123155503644696) (lf 90119) (lf 90119)) (node (lf 6936804533563976614036) (lf 1044920335634071572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15906676901) (lf 972885281718435862) (lf 15906676901) (lf 15906676901)) (lf 3449251)) (node (node (lf 42334217805837) (lf 8855301933377975222302) (lf 42334217805837) (lf 42334217805837)) (node (lf 11806208975238779568176) (lf 138004547862576) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7584211053) (lf 118759604289584) (lf 7584211053) (lf 7584211053)) (lf 810737553727979550)) (node (node (lf 12416393365) (lf 639052) (lf 12416393365) (lf 12416393365)) (node (lf 1513271052682756168) (lf 7231799291609604079624) (lf 1513271052682756168) (lf 1513271052682756168)) (lf 1139548161054703804) (lf 105564055601216)) (node (node (lf 7046832167) (lf 1130533257969762312) (lf 7046832167) (lf 7046832167)) (node (lf 1728667) (lf 1062968268711362572) (lf 1728667) (lf 1728667)) (lf 3162407) (lf 1135024762163740739))) (node (node (node (lf 1089541) (lf 83568118824984) (lf 1089541) (lf 1089541)) (node (lf 417835) (lf 1098963531296833558) (lf 417835) (lf 417835)) (node (lf 16577847527) (lf 7305658340891777351716) (lf 16577847527) (lf 16577847527)) (lf 10939990040)) (node (node (lf 1171597) (lf 94563100852268) (lf 1171597) (lf 1171597)) (node (lf 97926681079912863791333380) (lf 1107986673805738040) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175186152) (lf 8707746009480191049784) (lf 16175186152) (lf 16175186152)) (lf 1144001175226966046)) (node (node (lf 10478164998020038606868) (lf 8855401031261475225664) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12544308438262509879316) (lf 8707610875103090622472) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8523751489) (lf 1144019866924638272)) (node (node (lf 11745468587) (lf 85221546786828) (lf 11745468587) (lf 11745468587)) (node (lf 1826911) (lf 972885281181564942) (lf 1826911) (lf 1826911)) (lf 3375425) (lf 6420169582758764707864))) (node (node (node (lf 13221798021) (lf 783712102304301084) (lf 13221798021) (lf 13221798021)) (node (lf 1548349) (lf 1107975678689460260) (lf 1548349) (lf 1548349)) (node (lf 68727060930605) (lf 8560118002699601379364) (lf 68727060930605) (lf 68727060930605)) (lf 1080971123154092056)) (node (node (lf 6641530511650192507012) (lf 95662746697774) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 117661100425350) (lf 1044943975603830854) (lf 117661100425350) (lf 117661100425350)) (node (lf 16980549813) (lf 1062968272603676742) (lf 16980549813) (lf 16980549813)) (lf 1144008874291871788)) (node (node (lf 15101075613) (lf 1080980466318344270) (lf 15101075613) (lf 15101075613)) (node (lf 65426780905495) (lf 8707745983091911983112) (lf 65426780905495) (lf 65426780905495)) (lf 3178761) (lf 139646433034307)) (node (node (lf 1433647) (lf 1130537656284774412) (lf 1433647) (lf 1433647)) (node (lf 123709958095064) (lf 6789149498030877360148) (lf 123709958095064) (lf 123709958095064)) (lf 3244369) (lf 9371657641756916432920))) (node (node (node (lf 13355835527) (lf 1080949679992717340) (lf 13355835527) (lf 13355835527)) (node (lf 12684992669) (lf 1130534359494672422) (lf 12684992669) (lf 12684992669)) (node (lf 69826572574799) (lf 828753594659766310) (lf 69826572574799) (lf 69826572574799)) (lf 107212853280796)) (node (node (lf 963857191877664902) (lf 963869282075787316) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 128656485138570) (lf 1130534363923857512) (lf 128656485138570) (lf 128656485138570)) (lf 16443449529) (lf 1144013272338382900)) (node (node (lf 810742502000967812) (lf 738675560167014408) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 123709622509721) (lf 7231862344203410636812) (lf 123709622509721) (lf 123709622509721)) (lf 3408153) (lf 138551552344142)) (node (node (lf 4362477613) (lf 1130531059349127182) (lf 4362477613) (lf 4362477613)) (node (lf 1925283) (lf 738672805482364950) (lf 1925283) (lf 1925283)) (lf 3211625) (lf 783709903281045528)))) (node (node (node (node (lf 1204357) (lf 864774696171208728) (lf 1204357) (lf 1204357)) (node (lf 9002857884217955877012) (lf 1130534358286712852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1892455) (lf 9002893895968383074326) (lf 1892455) (lf 1892455)) (lf 3416479)) (node (node (lf 774704907278172292) (lf 9298239963929923944478) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 565315) (lf 135250333057072) (lf 565315) (lf 565315)) (node (lf 7584194665) (lf 1044942872669356080) (lf 7584194665) (lf 7584194665)) (lf 107212987498526)) (node (node (lf 12416393353) (lf 16107044940) (lf 12416393353) (lf 12416393353)) (node (lf 1728595) (lf 6125057697579801018376) (lf 1728595) (lf 1728595)) (lf 2089087) (lf 105564055650368)) (node (node (lf 3825606693) (lf 1130537656016338952) (lf 3825606693) (lf 3825606693)) (node (lf 6241820749) (lf 738668407435853838) (lf 6241820749) (lf 6241820749)) (lf 3506473) (lf 1144031966183538774))) (node (node (node (lf 1409392645) (lf 1134990677303214104) (lf 1409392645) (lf 1409392645)) (node (lf 1548459) (lf 137999715532836) (lf 1548459) (lf 1548459)) (node (lf 16577781927) (lf 9002758795676143108132) (lf 16577781927) (lf 16577781927)) (lf 83567715835928)) (node (node (lf 1543675923) (lf 954857684640301100) (lf 1543675923) (lf 1543675923)) (node (lf 116561454579844) (lf 138003206406212) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577896691) (lf 972886384317087812) (lf 16577896691) (lf 16577896691)) (lf 864785697394393132)) (node (node (lf 12684861589) (lf 116553870311496) (lf 12684861589) (lf 12684861589)) (node (lf 119311307415701) (lf 118756382998536) (lf 119311307415701) (lf 119311307415701)) (lf 8389402689) (lf 13086851144)) (node (node (lf 59926672416781) (lf 882790748511567884) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989279) (lf 1071975468100337678) (lf 6375989279) (lf 6375989279)) (lf 3195205) (lf 702645109854011416))) (node (node (node (lf 2617319431) (lf 7896017197248293535772) (lf 2617319431) (lf 2617319431)) (node (lf 8389140541) (lf 828753601303609382) (lf 8389140541) (lf 8389140541)) (node (lf 110016382146554406048989228) (lf 8560172045895129923620) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 1144003925751349272)) (node (node (lf 7822230220957885309060) (lf 963865983540903982) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4899528773) (lf 1071965573368102982) (lf 4899528773) (lf 4899528773)) (node (lf 2023543) (lf 8707908146763358076998) (lf 2023543) (lf 2023543)) (lf 95668451000366)) (node (node (lf 1843393) (lf 9372026971011221946454) (lf 1843393) (lf 1843393)) (node (lf 135804250415303) (lf 8707754990291166740488) (lf 135804250415303) (lf 135804250415303)) (lf 3178765) (lf 116553870311491)) (node (node (lf 61026049777679) (lf 1130485979371716622) (lf 61026049777679) (lf 61026049777679)) (node (lf 827427) (lf 118757188304916) (lf 827427) (lf 827427)) (lf 3424597) (lf 7084324427007554584600))) (node (node (node (lf 1122313) (lf 9298239962830412316700) (lf 1122313) (lf 1122313)) (node (lf 4362592287) (lf 1130538757541249062) (lf 4362592287) (lf 4362592287)) (node (lf 140203907735787) (lf 1044926379994775590) (lf 140203907735787) (lf 140203907735787)) (lf 954848888547205148)) (node (node (lf 31337759301641) (lf 12885540928) (lf 31337759301641) (lf 31337759301641)) (node (lf 59928551661581) (lf 1130534364192292972) (lf 59928551661581) (lf 59928551661581)) (lf 135255501242552) (lf 622659)) (node (node (lf 1368103) (lf 85221278351368) (lf 1368103) (lf 1368103)) (node (lf 14564368537) (lf 747674507178983436) (lf 14564368537) (lf 14564368537)) (lf 3391773) (lf 963886879429279828)) (node (node (lf 11216124835161333678124) (lf 1130534357884059662) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7852597349) (lf 972867689532129302) (lf 7852597349) (lf 7852597349)) (lf 3244397) (lf 810731500642664472)))) (node (node (node (node (lf 1204359) (lf 7896071238244798824472) (lf 1204359) (lf 1204359)) (node (lf 35737953542169) (lf 85222217875478) (lf 35737953542169) (lf 35737953542169)) (node (lf 7047274535) (lf 8707754997987748134934) (lf 7047274535) (lf 7047274535)) (lf 734172511369134104)) (node (node (lf 9961448981879698046982) (lf 783720898397323308) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1614019) (lf 891813891691561016) (lf 1614019) (lf 1614019)) (node (lf 7584161841) (lf 1062958370958917680) (lf 7584161841) (lf 7584161841)) (lf 954849988058832926)) (node (node (lf 1269787) (lf 963875879145537600) (lf 1269787) (lf 1269787)) (node (lf 8929188018558074372242) (lf 972867688592605192) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1148555360443678910) (lf 963875879145439267)) (node (node (lf 7046897701) (lf 1130481581190922252) (lf 7046897701) (lf 7046897701)) (node (lf 6241755165) (lf 972867688995258382) (lf 6241755165) (lf 6241755165)) (lf 3244337) (lf 1144037461594194016))) (node (node (node (lf 9463472261) (lf 9371900836136794882072) (lf 9463472261) (lf 9463472261)) (node (lf 1564843) (lf 1130512369127571492) (lf 1564843) (lf 1564843)) (node (lf 16175145191) (lf 891802890870849572) (lf 16175145191) (lf 16175145191)) (lf 89620398850072)) (node (node (lf 15944596496403) (lf 1144008871808434220) (lf 15944596496403) (lf 15944596496403)) (node (lf 1630279) (lf 1130533261996294212) (lf 1630279) (lf 1630279)) (node (lf 68727329169461) (lf 1044953873959944260) (lf 68727329169461) (lf 68727329169461)) (lf 107213927055404)) (node (node (lf 15100797085) (lf 131948912164936) (lf 15100797085) (lf 15100797085)) (node (lf 9003002018649834406084) (lf 7231952413996934955016) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195139) (lf 116559171977288)) (node (node (lf 90673421238059478307651596) (lf 118757658820620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101321375) (lf 972859992816402452) (lf 15101321375) (lf 15101321375)) (lf 3162439) (lf 9371648634557661675544))) (node (node (node (lf 4764917767) (lf 117658213859356) (lf 4764917767) (lf 4764917767)) (node (lf 8389107757) (lf 1130512369261789222) (lf 8389107757) (lf 8389107757)) (node (lf 139104396091621) (lf 8707755005684329529380) (lf 139104396091621) (lf 139104396091621)) (lf 711654507528044572)) (node (node (lf 47830836387863) (lf 12080218164) (lf 47830836387863) (lf 47830836387863)) (node (lf 4899528713) (lf 1130538759688732742) (lf 4899528713) (lf 4899528713)) (lf 17114783959) (lf 12080930868)) (node (node (lf 1351843) (lf 108862054031430) (lf 1351843) (lf 1351843)) (node (lf 9076798002144061571270) (lf 8707908112678497615880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162383) (lf 138551552344140)) (node (node (lf 1071961176664260774) (lf 85221681004558) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1892581) (lf 9002839851673342902292) (lf 1892581) (lf 1892581)) (lf 3391835) (lf 7822194189957278826520))) (node (node (node (lf 10268778631) (lf 7084333437505344225310) (lf 10268778631) (lf 10268778631)) (node (lf 12953575599) (lf 138001863180336) (lf 12953575599) (lf 12953575599)) (node (lf 140203907735727) (lf 972885282792177702) (lf 140203907735727) (lf 140203907735727)) (lf 1080949679992627228)) (node (node (lf 1261038683667202056) (lf 622664) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 7449731087) (lf 639585917098639368) (lf 7449731087) (lf 7449731087)) (lf 2072827) (lf 14227767363)) (node (node (lf 126455045701766) (lf 1130511267736879112) (lf 126455045701766) (lf 126455045701766)) (node (lf 104576584825608356753915930) (lf 7231952416195958210572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3359007) (lf 1135023665269669972)) (node (node (lf 31339638579237) (lf 747682760227078164) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852564549) (lf 828744798566744086) (lf 7852564549) (lf 7852564549)) (lf 3244399) (lf 7896017195049270280216)))) (node (node (node (node (lf 1597579) (lf 83568118792216) (lf 1597579) (lf 1597579)) (node (lf 12953526453) (lf 891797948437413910) (lf 12953526453) (lf 12953526453)) (node (lf 16040927463) (lf 1044953870872936470) (lf 16040927463) (lf 16040927463)) (lf 774708756306296856)) (node (node (lf 11745222791) (lf 116559775957036) (lf 11745222791) (lf 11745222791)) (node (lf 1613893) (lf 1130531062167699512) (lf 1613893) (lf 1613893)) (node (lf 132507124990184) (lf 1062977062656868400) (lf 132507124990184) (lf 132507124990184)) (lf 1134996726899245086)) (node (node (lf 1302683) (lf 1144019866924728384) (lf 1302683) (lf 1302683)) (node (lf 51132995510293) (lf 6789149491433807593480) (lf 51132995510293) (lf 51132995510293)) (lf 8523849841) (lf 1080971125838446656)) (node (node (lf 7046832137) (lf 738675560435449868) (lf 7046832137) (lf 7046832137)) (node (lf 15101304989) (lf 9076536752677232869390) (lf 15101304989) (lf 15101304989)) (lf 3359035) (lf 1144052854756982908))) (node (node (node (lf 11074117765) (lf 94568469331996) (lf 11074117765) (lf 11074117765)) (node (lf 2056371) (lf 1062939682415673380) (lf 2056371) (lf 2056371)) (node (lf 16040960235) (lf 1107975676205858852) (lf 16040960235) (lf 16040960235)) (lf 954852741401444376)) (node (node (lf 46732801155093) (lf 11677581358) (lf 46732801155093) (lf 46732801155093)) (node (lf 98531217785703672605851654) (lf 1107993270875504708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443662517) (lf 8707908145663846449220) (lf 16443662517) (lf 16443662517)) (lf 1008900885470511148)) (node (node (lf 1286297) (lf 131948912164940) (lf 1286297) (lf 1286297)) (node (lf 9003002017000365523092) (lf 8707691939896383438856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293443) (lf 117660831105096)) (node (node (lf 1062952877763674276) (lf 1130533258238197772) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1843297) (lf 7231862348601457147924) (lf 1843297) (lf 1843297)) (lf 3342663) (lf 86871619387416))) (node (node (node (lf 11208302727) (lf 954848888547246108) (lf 11208302727) (lf 11208302727)) (node (lf 12953559197) (lf 1130531060959739942) (lf 12953559197) (lf 12953559197)) (node (lf 9298240007368016167084) (lf 1062968270321975332) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 10940022812)) (node (node (lf 711652314142883974) (lf 98961147363380) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 57729259970569) (lf 130856380489838) (lf 57729259970569) (lf 57729259970569)) (lf 16577798329) (lf 954862087988478004)) (node (node (lf 1351717) (lf 698136016694919176) (lf 1351717) (lf 1351717)) (node (lf 9076798001593970114710) (lf 6051207673089068548108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195157) (lf 123156241842254)) (node (node (lf 3288719405) (lf 1130511268139532302) (lf 3288719405) (lf 3288719405)) (node (lf 1925351) (lf 972886381095862292) (lf 1925351) (lf 1925351)) (lf 3514795) (lf 6641611576436974796824))) (node (node (node (lf 2885787659) (lf 10603823134) (lf 2885787659) (lf 2885787659)) (node (lf 17114325167) (lf 16846094384) (lf 17114325167) (lf 17114325167)) (node (lf 1144046262788374702) (lf 1071975469710950438) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 1144003926019784732)) (node (node (lf 101715094462601) (lf 15033172040) (lf 101715094462601) (lf 101715094462601)) (node (lf 7583948877) (lf 7305577260705321746440) (lf 7583948877) (lf 7583948877)) (lf 8389566573) (lf 15033983072)) (node (node (lf 2617548809) (lf 138003205914632) (lf 2617548809) (lf 2617548809)) (node (lf 1810587) (lf 8560172032700990390284) (lf 1810587) (lf 1810587)) (lf 3522847) (lf 1144030862041055299)) (node (node (lf 64325255864341) (lf 882790749048438804) (lf 64325255864341) (lf 64325255864341)) (node (lf 15638241477) (lf 7231952421693516349462) (lf 15638241477) (lf 15638241477)) (lf 3309941) (lf 10201137176))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131951596797976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002857885867424759972) (lf 1130531059751780372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443547845) (lf 8560172038198548529174) (lf 16443547845) (lf 16443547845)) (lf 3187075)) (node (node (lf 9887797121270128132100) (lf 9298023791147809767454) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953575609) (lf 130852286480432) (lf 12953575609) (lf 12953575609)) (node (lf 62129856946225) (lf 1044936275599491120) (lf 62129856946225) (lf 62129856946225)) (lf 10940039198)) (node (node (lf 101715094446217) (lf 14227767372) (lf 101715094446217) (lf 101715094446217)) (node (lf 1513271053890732108) (lf 7305586267904576503816) (lf 1513271053890732108) (lf 1513271053890732108)) (lf 1139548161054572732) (lf 107215269199936)) (node (node (lf 3825524745) (lf 1071941932593037320) (lf 3825524745) (lf 3825524745)) (node (lf 1663131) (lf 6051198666989325418510) (lf 1663131) (lf 1663131)) (lf 3227943) (lf 1135024766928781398))) (node (node (node (lf 872488965) (lf 954846689524023320) (lf 872488965) (lf 872488965)) (node (lf 94905178124558540946620442) (lf 747687708499165220) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16040911047) (lf 972868789983297572) (lf 16040911047) (lf 16040911047)) (lf 10201096216)) (node (node (lf 1171593) (lf 94563235069996) (lf 1171593) (lf 1171593)) (node (lf 97926681115941660810297348) (lf 891820488761327684) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175169768) (lf 9076680890955053170744) (lf 16175169768) (lf 16175169768)) (lf 1144021518340046878)) (node (node (lf 10478164998020038606860) (lf 9298122889031309770816) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 134704470319301) (lf 828737101985349640) (lf 134704470319301) (lf 134704470319301)) (lf 8523620417) (lf 1144021520621748288)) (node (node (lf 1417261) (lf 137998104920076) (lf 1417261) (lf 1417261)) (node (lf 6376054863) (lf 8560172033800502018062) (lf 6376054863) (lf 6376054863)) (lf 3408193) (lf 85772107743256))) (node (node (node (lf 7231862348606289805445) (lf 7084360458003596869660) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362575925) (lf 1130538757407031332) (lf 4362575925) (lf 4362575925)) (node (lf 62129722466349) (lf 9002839860469435924516) (lf 62129722466349) (lf 62129722466349)) (lf 1134996726496591896)) (node (node (lf 7822122132367603810436) (lf 95662746730542) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 126457193447558) (lf 1130531063107223622) (lf 126457193447558) (lf 126457193447558)) (node (lf 16443416757) (lf 1071975471858434118) (lf 16443416757) (lf 16443416757)) (lf 11678277678)) (node (node (lf 1581209) (lf 1135039055815114830) (lf 1581209) (lf 1581209)) (node (lf 12618104422856248672326) (lf 9002893888271801679880) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3211529) (lf 139651063988296)) (node (node (lf 26941189316623) (lf 1130538755796418572) (lf 26941189316623) (lf 26941189316623)) (node (lf 843877) (lf 972868788909555732) (lf 843877) (lf 843877)) (lf 3342673) (lf 6420241640352802766872))) (node (node (node (lf 11208417415) (lf 1144000075715428380) (lf 11208417415) (lf 11208417415)) (node (lf 16980091053) (lf 1098969578946330662) (lf 16980091053) (lf 16980091053)) (node (lf 62129856700463) (lf 882796790993518630) (lf 62129856700463) (lf 62129856700463)) (lf 85767007789084)) (node (node (lf 1253401) (lf 7896161325630509187124) (lf 1253401) (lf 1253401)) (node (lf 7315497029) (lf 1099005862830047336) (lf 7315497029) (lf 7315497029)) (lf 15638143161) (lf 12886237248)) (node (node (lf 1026919682631049378) (lf 1130493675550572552) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564384921) (lf 7305649320498383061004) (lf 14564384921) (lf 14564384921)) (lf 3424537) (lf 139646433083459)) (node (node (lf 7583703085) (lf 1062934733740933134) (lf 7583703085) (lf 7583703085)) (node (lf 1990819) (lf 6789140491931134230550) (lf 1990819) (lf 1990819)) (lf 3309929) (lf 8855220865286147522584)))) (node (node (node (node (lf 1335429) (lf 864774696439644184) (lf 1335429) (lf 1335429)) (node (lf 9002857885867424645268) (lf 1098963531162615828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7449944167) (lf 9076680872263355498518) (lf 7449944167) (lf 7449944167)) (lf 3539325)) (node (node (lf 1171471) (lf 9372026940224896368670) (lf 1171471) (lf 1171471)) (node (lf 581699) (lf 138005219033136) (lf 581699) (lf 581699)) (node (lf 925805) (lf 1071964470836232240) (lf 925805) (lf 925805)) (lf 89620801486878)) (node (node (lf 14563877001) (lf 15033172046) (lf 14563877001) (lf 14563877001)) (node (lf 5839167571) (lf 738665108900970504) (lf 5839167571) (lf 5839167571)) (lf 8523800687) (lf 107215269249088)) (node (node (lf 3288637449) (lf 1107970729612066824) (lf 3288637449) (lf 3288637449)) (node (lf 8389369941) (lf 6789140487533087719438) (lf 8389369941) (lf 8389369941)) (lf 3457325) (lf 1080987066810892384))) (node (node (node (lf 4630618117) (lf 1143997876692172824) (lf 4630618117) (lf 4630618117)) (node (lf 1548443) (lf 828752501791981604) (lf 1548443) (lf 1548443)) (node (lf 15503777959) (lf 9076545771971115532324) (lf 15503777959) (lf 15503777959)) (lf 89620398800920)) (node (node (lf 10134659219) (lf 963864884029259820) (lf 10134659219) (lf 10134659219)) (node (lf 125357547602052) (lf 1044942876092203076) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224480056519836713138) (lf 8560181070686570725444) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 94568939323436)) (node (node (lf 1302559) (lf 131948912148552) (lf 1302559) (lf 1302559)) (node (lf 134705007206597) (lf 1044909887320358920) (lf 134705007206597) (lf 134705007206597)) (lf 7584096321) (lf 10939383880)) (node (node (lf 59926403915789) (lf 1130511268005314572) (lf 59926403915789) (lf 59926403915789)) (node (lf 8523603999) (lf 6124994653782087483412) (lf 8523603999) (lf 8523603999)) (lf 3227973) (lf 702645109988229144))) (node (node (node (lf 4764803079) (lf 10469572636) (lf 4764803079) (lf 4764803079)) (node (lf 4094074925) (lf 882796796832153638) (lf 4094074925) (lf 4094074925)) (node (lf 110016824881924623227781164) (lf 9002893903664964468772) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 1143997876692082712)) (node (node (lf 1237015) (lf 1080959575597367342) (lf 1237015) (lf 1237015)) (node (lf 57729259987013) (lf 1130534361642156102) (lf 57729259987013) (lf 57729259987013)) (node (lf 1684411689229664342) (lf 9003056051943247773766) (lf 1684411689229664342) (lf 1684411689229664342)) (lf 107214061289518)) (node (node (lf 1008911880251736216) (lf 9372081014206750490710) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 119311441649815) (lf 9002902895471056437256) (lf 119311441649815) (lf 119311441649815)) (lf 3195149) (lf 117653516156995)) (node (node (lf 91277957943850287122169870) (lf 738675560569667598) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 843811) (lf 1098959680723877908) (lf 843811) (lf 843811)) (lf 3408215) (lf 774702703623634968))) (node (node (node (lf 1677795335) (lf 6420241643651337650206) (lf 1677795335) (lf 1677795335)) (node (lf 8523358271) (lf 101165472088112) (lf 8523358271) (lf 8523358271)) (node (lf 132507192090799) (lf 7231952430489609371686) (lf 132507192090799) (lf 132507192090799)) (lf 963859940924637212)) (node (node (lf 31337759285257) (lf 116561118134336) (lf 31337759285257) (lf 31337759285257)) (node (lf 100344827939107644646129676) (lf 1099009161364930670) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 134155989614776) (lf 1335374)) (node (node (lf 10847144907794593103878) (lf 137997836484616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101272217) (lf 828739301008605196) (lf 15101272217) (lf 15101272217)) (lf 3440925) (lf 963886874261880899)) (node (node (lf 11289920812058490978322) (lf 1130538755930636302) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 7047258181) (lf 8560027923010472411158) (lf 7047258181) (lf 7047258181)) (lf 3309933) (lf 810731500911099928)))) (node (node (node (node (lf 1335431) (lf 8855301930079440338968) (lf 1335431) (lf 1335431)) (node (lf 3825639449) (lf 828747553654112278) (lf 3825639449) (lf 3825639449)) (node (lf 7449927751) (lf 8781541974282720559126) (lf 7449927751) (lf 7449927751)) (lf 702645109250031640)) (node (node (lf 9961593097067773902854) (lf 810742496027377708) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1630403) (lf 1130512370469748792) (lf 1630403) (lf 1630403)) (node (lf 7584161841) (lf 127557845188656) (lf 7584161841) (lf 7584161841)) (lf 963857187447791646)) (node (node (lf 237595) (lf 1135012667535753280) (lf 237595) (lf 237595)) (node (lf 1744981) (lf 8560027915313891016712) (lf 1744981) (lf 1744981)) (lf 1148555360443547838) (lf 963875884313002048)) (node (node (lf 7046733833) (lf 698139315498287116) (lf 7046733833) (lf 7046733833)) (node (lf 8389369885) (lf 8560027918612425900046) (lf 8389369885) (lf 8389369885)) (lf 3326257) (lf 1135039058432458864))) (node (node (node (lf 10000343173) (lf 9298122867041077215256) (lf 10000343173) (lf 10000343173)) (node (lf 1564827) (lf 118758262923300) (lf 1564827) (lf 1564827)) (node (lf 16175145189) (lf 118758262046756) (lf 16175145189) (lf 16175145189)) (lf 83568118751256)) (node (node (lf 46731190509587) (lf 963864884029276204) (lf 46731190509587) (lf 46731190509587)) (node (lf 47834058006599) (lf 1071964473856475204) (lf 47834058006599) (lf 47834058006599)) (node (lf 13724904574675183108148) (lf 1062968272469459012) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 954857684640227372)) (node (node (lf 1302681) (lf 139646433083464) (lf 1302681) (lf 1302681)) (node (lf 8117540287063797563540) (lf 7305739390291907379208) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3219847) (lf 116561319460936)) (node (node (lf 90673421238059478307602444) (lf 1044920335097200652) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 17114587351) (lf 6125057704176870785044) (lf 17114587351) (lf 17114587351)) (lf 3211591) (lf 6346391613663047041048))) (node (node (node (lf 4765048839) (lf 7822284264148849655836) (lf 4765048839) (lf 4765048839)) (node (lf 8389107741) (lf 118758397141030) (lf 8389107741) (lf 8389107741)) (node (lf 132507057823917) (lf 8781541981979301953572) (lf 132507057823917) (lf 132507057823917)) (lf 774708756574732316)) (node (node (lf 47830836371475) (lf 117659824472116) (lf 47830836371475) (lf 47830836371475)) (node (lf 57729259986953) (lf 127557845606504) (lf 57729259986953) (lf 57729259986953)) (lf 16577896681) (lf 864790095440904244)) (node (node (lf 1368227) (lf 130852286586990) (lf 1368227) (lf 1368227)) (node (lf 9076798002144061571222) (lf 9003056017858387312648) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211535) (lf 139651063988300)) (node (node (lf 1071952929991475342) (lf 137998239137806) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1925349) (lf 7305793440084505690132) (lf 1925349) (lf 1925349)) (lf 3490139) (lf 7895981166252251250712))) (node (node (node (lf 10268778629) (lf 9371729702649489375262) (lf 10268778629) (lf 10268778629)) (node (lf 12953575583) (lf 108862053597232) (lf 12953575583) (lf 12953575583)) (node (lf 140203773485231) (lf 972886382303821862) (lf 140203773485231) (lf 140203773485231)) (lf 1080971123422527516)) (node (node (lf 10268893333) (lf 639048) (lf 10268893333) (lf 10268893333)) (node (lf 61028197523471) (lf 972855593964519432) (lf 61028197523471) (lf 61028197523471)) (lf 2089211) (lf 14362632278)) (node (node (lf 1035923583015338118) (lf 891797947497889800) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1827037) (lf 7305739392490930634764) (lf 1827037) (lf 1827037)) (lf 3408159) (lf 1135023662652096579)) (node (node (lf 31339638579221) (lf 1130494775867523092) (lf 31339638579221) (lf 31339638579221)) (node (lf 6778560549) (lf 882787994900496406) (lf 6778560549) (lf 6778560549)) (lf 3285391) (lf 8855247886883911794712)))) (node (node (node (node (lf 1335443) (lf 954846689523990552) (lf 1335443) (lf 1335443)) (node (lf 12416622745) (lf 1044920335768289302) (lf 12416622745) (lf 12416622745)) (node (lf 16577798375) (lf 747687701318516772) (lf 16577798375) (lf 16577798375)) (lf 774702703288090648)) (node (node (lf 11745353871) (lf 117659287601196) (lf 11745353871) (lf 11745353871)) (node (lf 46734412161093) (lf 1062950677531951160) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507124990184) (lf 7305793459875714990136) (lf 132507124990184) (lf 132507124990184)) (lf 1134993975838007326)) (node (node (lf 1269907) (lf 7896161332227578953792) (lf 1269907) (lf 1269907)) (node (lf 64327135043605) (lf 7231871349203642138632) (lf 64327135043605) (lf 64327135043605)) (lf 8523849825) (lf 1135012670153392192)) (node (node (lf 7046897673) (lf 1130493675819008012) (lf 7046897673) (lf 7046897673)) (node (lf 16980353237) (lf 747675606690611214) (lf 16980353237) (lf 16980353237)) (lf 3473723) (lf 1144052856904466556))) (node (node (node (lf 13221601413) (lf 774704902915325980) (lf 13221601413) (lf 13221601413)) (node (lf 1400987) (lf 1130533259848810532) (lf 1400987) (lf 1400987)) (node (lf 9224444023324234301610) (lf 7231952429390097743908) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 954846689523949592)) (node (node (lf 46732801187861) (lf 116559910174766) (lf 46732801187861) (lf 46732801187861)) (node (lf 98531217821732469624815622) (lf 1130538759554515012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104664576181) (lf 9003056050843736145988) (lf 139104664576181) (lf 139104664576181)) (lf 1080971124496269356)) (node (node (lf 15100780697) (lf 1135023662652096588) (lf 15100780697) (lf 15100780697)) (node (lf 9003002018649834291348) (lf 7305793433487435923464) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3318163) (lf 138549404860488)) (node (node (lf 1062944631225090188) (lf 1071941932861472780) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 794719) (lf 7305649324896429572116) (lf 794719) (lf 794719)) (lf 3457357) (lf 7084261376612771282968))) (node (node (node (lf 13355786375) (lf 954848888547278876) (lf 13355786375) (lf 13355786375)) (node (lf 16980123837) (lf 1062940781927301158) (lf 16980123837) (lf 16980123837)) (node (lf 1080994218402152620) (lf 1098997067341004836) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 10469531676)) (node (node (lf 7895918115861830975622) (lf 98961281581108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7047028745) (lf 1062977065811017832) (lf 7047028745) (lf 7047028745)) (lf 16577667257) (lf 963869287243235380)) (node (node (lf 3557138469) (lf 1130481580922486792) (lf 3557138469) (lf 3557138469)) (node (lf 123709622509781) (lf 6125057699778824273932) (lf 123709622509781) (lf 123709622509781)) (lf 3277077) (lf 131954482479182)) (node (node (lf 35737416622125) (lf 891797947900542990) (lf 35737416622125) (lf 35737416622125)) (node (lf 1892547) (lf 8560181044298291658772) (lf 1892547) (lf 1892547)) (lf 3162467) (lf 95667712540696))) (node (node (node (lf 5033271307) (lf 10603839518) (lf 5033271307) (lf 5033271307)) (node (lf 17114325151) (lf 127553751547952) (lf 17114325151) (lf 17114325151)) (node (lf 1144046262788341934) (lf 1108004266729979942) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 1144000075715338268)) (node (node (lf 119307280507017) (lf 16107044936) (lf 119307280507017) (lf 119307280507017)) (node (lf 6510207049) (lf 972858892499451912) (lf 6510207049) (lf 6510207049)) (lf 114852565098911132447113276) (lf 16107462768)) (node (node (lf 7046750245) (lf 1044920334828765192) (lf 7046750245) (lf 7046750245)) (node (lf 1827027) (lf 972886380558991372) (lf 1827027) (lf 1827027)) (lf 3227941) (lf 1144030866671910996)) (node (node (lf 64324987297813) (lf 891797948303196180) (lf 64324987297813) (lf 64324987297813)) (node (lf 15638241445) (lf 7305739397988488773654) (lf 15638241445) (lf 15638241445)) (lf 3162487) (lf 10201169944))))) (node (node (node (node (node (lf 1106053) (lf 138548666662936) (lf 1106053) (lf 1106053)) (node (lf 9002857885867424759956) (lf 1130533258775068692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443547813) (lf 8707745990788493377558) (lf 16443547813) (lf 16443547813)) (lf 3219847)) (node (node (lf 9887797121271134789636) (lf 9371810767442782191646) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12953559225) (lf 138004682096688) (lf 12953559225) (lf 12953559225)) (node (lf 7584211049) (lf 891820483057057840) (lf 7584211049) (lf 7584211049)) (lf 864780749256523806)) (node (node (lf 119307280490633) (lf 14362001484) (lf 119307280490633) (lf 119307280490633)) (node (lf 1513271053890732104) (lf 972859992011096072) (lf 1513271053890732104) (lf 1513271053890732104)) (lf 1139548160517701820) (lf 105564055633984)) (node (node (lf 7046897703) (lf 1130534357481406472) (lf 7046897703) (lf 7046897703)) (node (lf 9224371956932425629850) (lf 6051207674188580175886) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309863) (lf 1144031964036055126))) (node (node (node (lf 2483101701) (lf 1134990677303197720) (lf 2483101701) (lf 2483101701)) (node (lf 1564861) (lf 1130494776941264932) (lf 1564861) (lf 1564861)) (node (lf 16040911015) (lf 8560036937906308562980) (lf 16040911015) (lf 16040911015)) (lf 864780748853870616)) (node (node (lf 1155209) (lf 963864884029227052) (lf 1155209) (lf 1155209)) (node (lf 97926681115943859833552900) (lf 1130512371275055172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990771) (lf 972886383511781432) (lf 1990771) (lf 1990771)) (lf 783720904101576748)) (node (node (lf 85837127663780156267462668) (lf 9371909865326282195008) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117112149942421) (lf 882780298319101960) (lf 117112149942421) (lf 117112149942421)) (lf 8389533793) (lf 5100863523)) (node (node (lf 26941055082509) (lf 828747552983023628) (lf 26941055082509) (lf 26941055082509)) (node (lf 8523604055) (lf 972886380693209102) (lf 8523604055) (lf 8523604055)) (lf 3547567) (lf 7084252369413516525592))) (node (node (node (lf 1105927) (lf 810733699665920028) (lf 1105927) (lf 1105927)) (node (lf 4362575917) (lf 91269867372582) (lf 4362575917) (lf 4362575917)) (node (lf 68726792233005) (lf 7305793448880598712356) (lf 68726792233005) (lf 68726792233005)) (lf 1134990677303123992)) (node (node (lf 7822230220957885309074) (lf 1080959575597350958) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1035945575395639430) (lf 1062958374113345606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104664461493) (lf 1098997069622706246) (lf 139104664461493) (lf 139104664461493)) (lf 864786796906020910)) (node (node (lf 1843353) (lf 9298239993616737894484) (lf 1843353) (lf 1843353)) (node (lf 12617996332616565440534) (lf 972886380290555912) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3227913) (lf 13086867532)) (node (node (lf 61026184060967) (lf 698139315632504846) (lf 61026184060967) (lf 61026184060967)) (node (lf 876645) (lf 828743699055116308) (lf 876645) (lf 876645)) (lf 3375445) (lf 6641602569237720039448))) (node (node (node (lf 13355901063) (lf 7896161312436369653788) (lf 13355901063) (lf 13355901063)) (node (lf 16980091037) (lf 1130537658029604902) (lf 16980091037) (lf 16980091037)) (node (lf 69826438094895) (lf 891803990382477350) (lf 69826438094895) (lf 69826438094895)) (lf 107212853329948)) (node (node (lf 13745439023113) (lf 12885491776) (lf 13745439023113) (lf 13745439023113)) (node (lf 5167947789) (lf 1130537662458789992) (lf 5167947789) (lf 5167947789)) (lf 135256306680024) (lf 12885450816)) (node (node (lf 1026915284114751620) (lf 747682759421771784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101272277) (lf 972867688861040652) (lf 15101272277) (lf 15101272277)) (lf 3490073) (lf 139651063988302)) (node (node (lf 62126769446957) (lf 1130533258372415502) (lf 62126769446957) (lf 62126769446957)) (node (lf 8929278100447367282850) (lf 7231862349700968775702) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178861) (lf 98966247473176)))) (node (node (node (node (lf 1597573) (lf 864774696573861912) (lf 1597573) (lf 1597573)) (node (lf 1515577) (lf 738675561106538518) (lf 1515577) (lf 1515577)) (node (lf 7986815079) (lf 972886381230080022) (lf 7986815079) (lf 7986815079)) (lf 3359103)) (node (node (lf 25840603750411) (lf 9372080983420424912926) (lf 25840603750411) (lf 25840603750411)) (node (lf 614467) (lf 882806692436803640) (lf 614467) (lf 614467)) (node (lf 7584194609) (lf 118760543928368) (lf 7584194609) (lf 7584194609)) (lf 86866519416862)) (node (node (lf 14564139161) (lf 117661971955796) (lf 14564139161) (lf 14564139161)) (node (lf 14430150867) (lf 6789140484234552836104) (lf 14430150867) (lf 14430150867)) (lf 115457101795695841518534718) (lf 954868685058244672)) (node (node (lf 7046832165) (lf 1130538755527983112) (lf 7046832165) (lf 7046832165)) (node (lf 6241820701) (lf 7231862345302922264590) (lf 6241820701) (lf 6241820701)) (lf 3506479) (lf 1080987068958376032))) (node (node (node (lf 4630683653) (lf 8855392002071987912728) (lf 4630683653) (lf 4630683653)) (node (lf 2056381) (lf 882795697320525860) (lf 2056381) (lf 2056381)) (node (lf 1908841) (lf 828752495148138532) (lf 1908841) (lf 1908841)) (lf 83567716098072)) (node (node (lf 14161191059) (lf 1080958476085723180) (lf 14161191059) (lf 14161191059)) (node (lf 1026937276495052932) (lf 1130531062973005892) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007157) (lf 8707755023276515573828) (lf 2007157) (lf 2007157)) (lf 94563100622883)) (node (node (lf 10551960982613777399830) (lf 139646433067080) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 121510330671253) (lf 1062924286098276360) (lf 121510330671253) (lf 121510330671253)) (lf 3162371) (lf 5235081283)) (node (node (lf 90671650296583557193433100) (lf 891797947766325260) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15101321431) (lf 6789077440436839301140) (lf 15101321431) (lf 15101321431)) (lf 3293509) (lf 8855139800492854706200))) (node (node (node (lf 1543626759) (lf 10469605404) (lf 1543626759) (lf 1543626759)) (node (lf 4094074909) (lf 1130511269750145062) (lf 4094074909) (lf 4094074909)) (node (lf 139104396091627) (lf 972886382169604132) (lf 139104396091627) (lf 139104396091627)) (lf 1144021517937393688)) (node (node (lf 17044108140563) (lf 105565196386356) (lf 17044108140563) (lf 17044108140563)) (node (lf 40136939708425) (lf 1098987171132375110) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114783987) (lf 1108013066178445416) (lf 17114783987) (lf 17114783987)) (lf 1008901984982138926)) (node (node (lf 303139) (lf 9372081028500401651824) (lf 303139) (lf 303139)) (node (lf 135804250415255) (lf 1044953869933412360) (lf 135804250415255) (lf 135804250415255)) (lf 3244301) (lf 123156241842252)) (node (node (lf 131403384938639) (lf 747682759824424974) (lf 131403384938639) (lf 131403384938639)) (node (lf 942187) (lf 7231952420594004721684) (lf 942187) (lf 942187)) (lf 3424599) (lf 774702703892070424))) (node (node (node (lf 4899151881) (lf 7084324430306089467934) (lf 4899151881) (lf 4899151881)) (node (lf 4228243487) (lf 138001057775664) (lf 4228243487) (lf 4228243487)) (node (lf 140203907735783) (lf 8560118003799113007142) (lf 140203907735783) (lf 140203907735783)) (lf 963856087936163868)) (node (node (lf 1261021641035644936) (lf 117660629778496) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 7449731143) (lf 630578717843881992) (lf 7449731143) (lf 7449731143)) (lf 1024123) (lf 639043)) (node (node (lf 95668720124038) (lf 828747552714588168) (lf 95668720124038) (lf 95668720124038)) (node (lf 1008925627905638552) (lf 891789696731316236) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3473693) (lf 1080980466318344259)) (node (node (lf 16308936883) (lf 698140415546802196) (lf 16308936883) (lf 16308936883)) (node (lf 7315693637) (lf 6789149499130388987926) (lf 7315693637) (lf 7315693637)) (lf 3342701) (lf 810731501045317656)))) (node (node (node (node (lf 1597575) (lf 9298023787849274884120) (lf 1597575) (lf 1597575)) (node (lf 4362543129) (lf 882790749182656534) (lf 4362543129) (lf 4362543129)) (node (lf 7986798663) (lf 9002902903167637831702) (lf 7986798663) (lf 7986798663)) (lf 734173610880778264)) (node (node (lf 9961593105863866925062) (lf 7822230229749414133804) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1663171) (lf 118759605100600) (lf 1663171) (lf 1663171)) (node (lf 925745) (lf 129756868476976) (lf 925745) (lf 925745)) (lf 1008895937332641822)) (node (node (lf 253979) (lf 1144019866924712000) (lf 253979) (lf 253979)) (node (lf 64327135158341) (lf 8707601867903835865096) (lf 64327135158341) (lf 64327135158341)) (lf 1148555359906676926) (lf 1008911880586788928)) (node (node (lf 3825606665) (lf 1130484879725854732) (lf 3825606665) (lf 3825606665)) (node (lf 15101305045) (lf 8781388847497343172622) (lf 15101305045) (lf 15101305045)) (lf 3162419) (lf 1135039060579942512))) (node (node (node (lf 11074084997) (lf 9372080980121890029592) (lf 11074084997) (lf 11074084997)) (node (lf 2056383) (lf 1044925283906158628) (lf 2056383) (lf 2056383)) (node (lf 131957033582820) (lf 1044925280483147812) (lf 131957033582820) (lf 131957033582820)) (lf 107212584894488)) (node (node (lf 29139004497941) (lf 1144008871808450604) (lf 29139004497941) (lf 29139004497941)) (node (lf 98531217821735768226848834) (lf 1130534361507938372) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16980549875) (lf 1071975471724216388) (lf 16980549875) (lf 16980549875)) (lf 963864884029186092)) (node (node (lf 1581215) (lf 963886874261880904) (lf 1581215) (lf 1581215)) (node (lf 9003002018649834406036) (lf 972878683709046792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227907) (lf 117653516124195)) (node (node (lf 130303739076749) (lf 1130531059214909452) (lf 130303739076749) (lf 130303739076749)) (node (lf 17114587295) (lf 738671705970737172) (lf 17114587295) (lf 17114587295)) (lf 3227975) (lf 6420178589958019465240))) (node (node (node (lf 9597689991) (lf 7896071240443822080028) (lf 9597689991) (lf 9597689991)) (node (lf 12953559221) (lf 138003206160422) (lf 12953559221) (lf 12953559221)) (node (lf 139104396091565) (lf 9002902910864219226148) (lf 139104396091565) (lf 139104396091565)) (lf 774704902311346204)) (node (node (lf 10256524826167014998022) (lf 131953475846196) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7047028805) (lf 138004280311912) (lf 7047028805) (lf 7047028805)) (lf 16577896665) (lf 98966985834548)) (node (node (lf 1400995) (lf 698134917183275016) (lf 1400995) (lf 1400995)) (node (lf 9076770979996205891734) (lf 8781713103371979554824) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244303) (lf 116561319460942)) (node (node (lf 1071961176664260750) (lf 828747553117241358) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1876163) (lf 972885281584218132) (lf 1876163) (lf 1876163)) (lf 3539291) (lf 9297933715856727310360))) (node (node (node (lf 83572078723204) (lf 105563719991326) (lf 83572078723204) (lf 83572078723204)) (node (lf 17114341567) (lf 138001997414448) (lf 17114341567) (lf 17114341567)) (node (lf 1144046262788374758) (lf 8560181054193896308774) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 1134996726765027356)) (node (node (lf 10268893321) (lf 14227767368) (lf 10268893321) (lf 10268893321)) (node (lf 5302231113) (lf 6124985639985762959368) (lf 5302231113) (lf 5302231113)) (lf 2056435) (lf 15033720928)) (node (node (lf 3288653861) (lf 1130512367248523272) (lf 3288653861) (lf 3288653861)) (node (lf 1810643) (lf 8707691942095406694412) (lf 1810643) (lf 1810643)) (lf 3440927) (lf 1135023667417153620)) (node (node (lf 31339638464533) (lf 85222083657748) (lf 31339638464533) (lf 31339638464533)) (node (lf 15906709733) (lf 891795194289455126) (lf 15906709733) (lf 15906709733)) (lf 3309935) (lf 9371756720948718764056)))) (node (node (node (node (lf 1597587) (lf 963853888912949272) (lf 1597587) (lf 1597587)) (node (lf 105565532881048) (lf 1071941933532561430) (lf 105565532881048) (lf 105565532881048)) (node (lf 15638257863) (lf 6789149506826970382372) (lf 15638257863) (lf 15638257863)) (lf 810731499300347928)) (node (node (lf 783713206178758790) (lf 131952938975276) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97926681115943860034904130) (lf 1071957876786708536) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 132507124990184) (lf 972885284000137272) (lf 132507124990184) (lf 132507124990184)) (lf 1135014319085289502)) (node (node (lf 1269899) (lf 8855392024062220468288) (lf 1269899) (lf 1269899)) (node (lf 12544308438262509879364) (lf 972868788104249352) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8523849793) (lf 1135014321366990912)) (node (node (lf 10920940896786177097736) (lf 747682759690207244) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 14832803997) (lf 972868788506902542) (lf 14832803997) (lf 14832803997)) (lf 3506491) (lf 5829873772398985314328))) (node (node (node (lf 11074183301) (lf 8855211860285916020764) (lf 11074183301) (lf 11074183301)) (node (lf 2056363) (lf 1071946881670430756) (lf 2056363) (lf 2056363)) (node (lf 1941613) (lf 7305739405685070168100) (lf 1941613) (lf 1941613)) (lf 963853888912908312)) (node (node (lf 83418980840614172431630340) (lf 117659421818926) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 98531217821735768159698950) (lf 118760544624710) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980549861) (lf 9076843027138708570180) (lf 16980549861) (lf 16980549861)) (lf 1135001675037114412)) (node (node (lf 1581213) (lf 1144030862041055308) (lf 1581213) (lf 1581213)) (node (lf 1761367) (lf 972885280778911752) (lf 1761367) (lf 1761367)) (lf 3350935) (lf 138546787188803)) (node (node (lf 1062952877763674252) (lf 1130534357749841932) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101321433) (lf 972867689397911572) (lf 15101321433) (lf 15101321433)) (lf 3178833) (lf 711652309108768792))) (node (node (node (lf 10134610055) (lf 1080949679992700956) (lf 10134610055) (lf 10134610055)) (node (lf 12685058221) (lf 1130533259983028262) (lf 12685058221) (lf 12685058221)) (node (lf 1135037413930598572) (lf 1108004266595762212) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 864780749122306076)) (node (node (lf 963857191877664914) (lf 954862082686779444) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1663051) (lf 1130533264412213352) (lf 1663051) (lf 1663051)) (lf 16443580633) (lf 1008905283517022260)) (node (node (lf 88255274414894044026257412) (lf 698139315229851656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14564384981) (lf 738667307924226060) (lf 14564384981) (lf 14564384981)) (lf 3162391) (lf 138549404860494)) (node (node (lf 62125695688749) (lf 1130512367651176462) (lf 62125695688749) (lf 62125695688749)) (node (lf 1892515) (lf 1044953870738718740) (lf 1892515) (lf 1892515)) (lf 3195235) (lf 7084333434206809341976))) (node (node (node (lf 1155085) (lf 116558836432926) (lf 1155085) (lf 1155085)) (node (lf 1581121) (lf 138004279394352) (lf 1581121) (lf 1581121)) (node (lf 1144045712696983726) (lf 882806686598234160) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1144021518205829148)) (node (node (lf 119309428007063) (lf 16912449608) (lf 119309428007063) (lf 119309428007063)) (node (lf 6510190665) (lf 8559955857719852957704) (lf 6510190665) (lf 6510190665)) (lf 139104664527037) (lf 16912769148)) (node (node (lf 3825606695) (lf 1130531058946473992) (lf 3825606695) (lf 3825606695)) (node (lf 1826971) (lf 8560181039900245147660) (lf 1826971) (lf 1826971)) (lf 3309861) (lf 1080981565829988419)) (node (node (lf 101716973625493) (lf 1130512368053829652) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443613413) (lf 972878684648570902) (lf 16443613413) (lf 16443613413)) (lf 3252619) (lf 10201186328))))))
set_option maxRecDepth 524288 in
private def p18045 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35b61fb8d6b893210da6b4cc23187e05fc619460589be0cea07bcb9105962e3a070c6050016016407b80e09acf2e545c48183171502660288d5b0b6e155c04a809900f207145af4d6598a2308c0c18c329ac72d741738c209ac330f41738b608c0f181c62882d7188d18463088d089abf104415d4d5d98860b4461f4d15972a0b445c84b9798660b4461b4821972a0b5c5c747cd8822125415d86118c060c1a2fccc330bf2126424b88208c0b0164302460b85ce145a2fccb650bf230ca303c2d10596312a302c0f700ed17fe20082ac8bf306f462981ab0f99176e62c81991869176617882ef172d175e62782d118b1174e2e98c3702fe309a2e9c187033230722e8c42702e9170e62782cb18910cf619e816c8abb1574002416f80ca05ba2d3c05719e510f627c843c81ff121407f45a1851a3452091c115024504c608b813089fb13bc27e415f829e057a092c1150249049e08a8126853f0a2c14f42a185160a82153c28b054d04be08b812e82db05440b642bd851a0af2287c4f10a1d0ae614682b8857f0a3415f457b8b4e15ea2b8c5a70ae1159e2ed85668b2b16842ca45598b4215622a4c5a10a9116e62ec85b88aa317642a845bd8bf216f229cc60b0a71165e30885968b3b17fc2e1454d8c0e15320f6c60503d914be302852e86e7175c1b945978ba20dca29cc5d306e508962ce822483db165c0f640058a72001229bc537000914be29780049ab7106402a82f10575356621282c08b0b01442c2420d852a0832188c4f70621342602a8d0889570eac2554535852614d2161c067058517ee14985fa8beb0a4c2fa451588420cb2256c4f70959144627a851085c713d428a417182aa05c214bc29705c505a60a9816882cb054c0b2416782a6059a155c2930555141627985048a0713cc281450189e61402189c2990625058e0a981628a1313cc28442ad85260ab2154c2930551355e0328d228a0f13d42834d5580d2339267cc29319f1354e0288055171105be0aa80df013a05ba2eac48108ed0f1e2a985a883830f1c23441bd837a08ac0e0459f86e608942cf85d49aa301746794d4f884a33ca6a6cd1d0575352e2008d2a9a9300e403b459f8bb6167a2d7c05b19b116262d085888ac312a41a180d9099a16bc2b04d478072351602d80769a871fcc15a87ee8b6716cc302854301ce01c26a0c155085605c2675c5b30c0a150c0384cd982aa33aa071c42901c5172630585c8865f33641414327865e0c9a152c28b0549160614a842d0b01161e0348ce6820b04142c34d3f820201da2f4c6070bd134f60858076896b0fcc18e84b48aa718142a945f38bfe17ca07fc1ab07de0bac69740f581fe03d2083c1070b0d34061fd832b1a01166e308859b044914ee055802b0a7534ee17a8d350b0934e61fb843b093211722c2c41505ea0aea19ec585012d0ce619c83770679343e12c81b88b0f00d403b453b883201540a8828d038a343c29d85d90b0e05b2157c293055d34de15d8d35812e34ce2ab85b69a630f5423c455f8c0a157a695c2931a5503d61a780de815b03d40564d2f8872112a696c3dd07be0082695c03d0559180623b85df899e0f9a2d7c5a10c010f4630385df07a114f629e85ae8bfb18142fe4d29838e11a2693c43b08f134061498d009a4b126423c4d058ad615d22d5cd050b55348e21081729a430a4c1fd82ae9a3f0cac0624d1d8b9e16d268dc5b9086217642f2435983f602fa1abc35706fa0d6268cc06919d9345e20283291a05160e14985829a2b105c1a182bc9a2703f4688c05900ed343e02780790009343628a847e8b0b16142abc5ff0aad342e005800701b50b1600380dc85830a54160420d80c60b12104c20d04520822071c34b0581037e071801301bd16362fc858c864f0c9c1c342b185260e5c1584311862212b2684c41905770a3415d4d0782aa109c1f34d058c0e15122c9c5ff0b25180e67f85be8b97180c2e54d03852600e41574d0180820aba66fc14f19be057a151c28b05450ade14682b699ff18142d9451785160fb416b82a28a0f0edc13e85168957045c137809102610d261a483ff8a8215da065c4f30a0a141c25583ff07cd031e063800b019533f60a98037080e08040b4453580820aaa299c0050a6a14ca164c0670591159627a84cf0a2a0df425643518c061592164c29506a210a416445f587f60aa2196c3fd086d05ce0aa8172864b0c941968386858f0a5420f82c68a3313d428c45998bea1662161c295058533ee1498153008600822fdc4010551156e303855a8be318142f8453d8a7a17ea4f4c9eb13d20e1a67cc40900860ab21a6c5d90b5d0b0e1a682c299ef107c6794581869a0b1a29fc53f0b0133d614a82c299e70a541624cf1885a074a676c29519d933be27a851699db10b41624ceb885605ca0bac15502e902b605680da99d30a541644ce7852a10b41644ce582aa10b40ba4ce38b5a153e2ff854e8abb17d42ae45eb8bfe17aa670c4f30a0d173e30385aa8a8315042e74cdf8b5e17642bf451389ea144a66ec5ab0c0e178a66dc3d307aa11da66cc5a50ad7182c2b54cd7852e0a641c34cd5852a109403382c48bbb04541ca81228b071014157447d8c0a160a23dc47b07b611f2298c5310bba0f42669c30f066d182630586088ae718442b945798bb615e2307c6110c1d10f621e823d070d) (ReplayFast.packedGroup 6 0x89601682e7033d07ee2c68224833f0c0c2e085bf0b9e33fc6b740f780a216140e48d3481c3346c15d40d587b61162068cd75019d02fe1f78079005a06ac0428ce3054502661728516812b0e64280409387d2122c68d408f87d2122c218400581c2176c002808f00b6339c0498b871722014c03b8023007200cc01a8b8f16b22e141738099172a025405f84df173216bc1f9831d17360a9c68e85a0812b207c1a18095173502660298d83068633645cd4093811e016c67380050bb60384049842100ee05d40118039006600d40e1809901a20bc42c185f901ee139462740d181c20014047805b19ce176c0498077004600e4019842102ea070c04c80351036034405f84df09ca013c0e1820901aa067c5b08d611772311403c831d012e0f1c150419f842a237206acc3d01d22eea05fcc49017e16bc2708339177e317c62e8343063a24da05fc0bf188103460278c4716ca2ef407b80791a66138404b8c570aaa0c741f985cf054d02665f48be716b60bc4028807905ce35c404b4093811e016c67380050bb6038404c804f00ee008c01c8033006a024c178881b01a203540cf85af03f60ae45b48c4b18c20b9c2d084970c060c0a15cc411092a0aec67f85e109c610c41f583ed189907ee6248c5908220aec2da85cf019e2d9a0cfcc4316c2353461e40d5833203a45e040d1986e30c46a68b5e8127013c6288c4716ca2ef414580cf05ce01e405585a90b5a154c297854f0c561cdc04280d30126076c61940cf805a182a04cc05b19ce01dc01c80331b01023e0fd808f171602642728b9281332e240bf8b8c812b13645c9408f83f610bc00285db01c201ac2ac828d05e201440478be1183a029c5ae80790132067c2c585671036033c04a85550aae16dc15d82b9079a0344299802b01e5033e03c805105e20a3406780d30e6e0ae42da8533005a175c610409996ba01e402882f1051a206c0748c2506622ed2047c55905e2038400281fb1ab616ec2c48599011e24c420c8051068605b40e284db1875023e2ed80e1000a07ec2ac82f10b32029c04c8d5b0b7616242db85570b6a10640a88051051a035440f80cf02da07140478b5f0a6600b461a8561186103562ad841902a2014414680d502da07140478c2f16be30d4299802d06b10a961f982a48b33356c2db855700a20bc45f181c5012e01e40538b5a8abb033c049455983f635f46a38c4e866334046108d63005a125c6b98303019e034c2e087370a65086647c80d310f107ee6b380050bb603846bf80a703f60bc46b241fb97da013c6b28d8b03f608646138b5d183a104403c8495057616dc2ab859d012a025c18180d303b6358c1748939114e00e4614845505590866146804f02a231546ad80990b6a16ec67f80cf01a616242f0816d038a023c61b8b5f0a66360c011802b18622edc1988c3907d6124421841fb903e0d0c10c81fb1849086640f8343009e31546ad85bb0b1205b40e28c3509ba30ea0fdc4dd185903de61f80e9177902fe0748bbe800b00142ac85db017e139400285db0ab203845c380bf1afa03dc6808b851a2e2e645c88b8d041203a40fd8d42817f34546c98820800b15642ed80e10aba016c67385c500ee041c26f8023007200cc6c284e5009e08246c780bf051a0b2c5dd8c4d16c630c405580e903f601e4140861f0432166400240bf809e2d945de8c57188e01e405580e903f60c7414580be8b8b157402d8ce70bb63524303455d8ab21714272855c867b10640e2833c8abb176c2ac8d7f0b8a03840538b971a8e0b2c146804f1aba307c6108b5d1a2e0fec68080791856340c5da8209062a02ac01580e903f602fe05f861f0ab935762ac8d7f0b8a03840538b971a8e0b2c2b08d8f02fe30c22b0c2f1051a013c68b8d011aba13642b04d5d82a2013c0e2817f16c22ee403c80ab005614de29b80968ac310646178c39176e30ec07480ab0ac1351e2728d68860b0c1404b4d3385ce175c6234b9797c22f8c0bf84e517c9175e01c85d387f60ab21acc04f16be30c403c8d1707f6340404a8c391a062edc06a80d3062a00ac1ac45c59afe15640708d79009e175c62a85d31aba029c2e28b971aca01e40e2818305e2025c2ab85b7057e0d0c26e8c6098ab104c20c8c508baf308c1688c268b8b2da41688b648ab3176c2e28559172517166a38c548ab303846bd8d7f0bae2fac02780a7186a2d9c03c84db189e0bc46128c5f083207141a180971a660afa182c3050ab217126c9c03900ba01da6c8c34318bd2fb65f08bed03062f8a6c7cc3f059630f22edc0a70bb536361be83c29b17174c6218c1f030630ba6c4c31d1255361e1e282a29b0b2fa41658be68a6f155c29b4d83805a10443058d1d05793536016860b082235326c0cb5b17da2fa45f3841105e201440168d4d0c1535d62ce85ac98ab170c02e82c718920b5c62c45db821a2e4c08685db1aea03840808d8105e224c45b38beb06862efc61a8c5f0a76107462a8c249b03176c6be8c4e98ab016c0b945db821a042c2ed8c408b070bcc1788c5486630cc42c14d7f80ba33d26bec05d058d35d60398d751a4604340858d7b988230d40bf8c249aef0ec41e14d759aee01746ba4a33946228cc1c34d7997da0b445f44d7799ea35d608685d69ae701441788b5d1842358c03c80951ae315542ab85cf0b6e35be15183c50575)) (q (ReplayFast.packedGroup 6 0x6ac17488a30c0e0b2c4ba48b387e206ac0af818b031e07f44b7897d09c22622253c8b1094e112c01c803513f606ac5da818f12a22ab2253c039006a00dc0d582eb11660bac11682391a9e228c4fe82cd1406137c10584a6916700e401b80351166046441e810d0f9e02dc05c8895098a22aa4a8c039006e00d426f88b3823220f4116837b04720e0c105833b112a02f445548b192ae00e401b80351732266c0c789b51162137c4d948b1932a266c4d5822d06f608e41c189c104160cec5f5443d887a01d40cd89b5083606040b9899e8d5f047c08d809f039e16560c0899e887b01d4358843d0b2a1abc0cd89e11736073c438c18114b11abe0cd85ed155a010c2f7c18d146d17b616780be8b2b353c0cd8ac2816702cc297450985a62afa253c37b045a04641c1850906762ed444a883d116222ac25980bd141910f621e806b178206ac358822d047a06fc08e837b0706047c67d803f07fa065c2538b970676060452689f314ca0bac2a8c31d1155129e0c08a4a887b10f403a40bf85d602fa21ec41b02e501d6358800d001e08b411e81bf070a0dfc11a837b04720e0c21e807503a622cc0c6819b032e16542538a3f15c2154454f459584720e0c4cd89b5134e15461fe842119b230ea253c37b070a1ac41bf8383087a08f411a807503a622cc0c6819b032e254424281d700460034007822d037e06ac25386af0aa20bac2c48aa48aa310842a88d19154915460d5811b10e2046441e848502260fbc07f85ed0bde15441a68595054e30e467989528d5f2ab4175849f115d129e2538aad07de03fc17582cf0bcf17b41a682a2894f105414681ab087210846188a2d151e0ff41f780ff05d60f9c2f386af094e14c2618c42104720e0c6ab8cd918620ff461dc3e7172e12b2618c37f05660e0c1ad8a2f141e290c17588ad868622b24a8c00d001e08e41c18043146e254451648b3847a08d403a81d306f60dfc1c28383087a1ac4006800f047230c4459829b0896063c0c5897d12de254621083fb19b20f9c27084ac916730c44ab81ab12a208b411e81bf0d6208d403a81d71166121401181130232046c4b883ef01fe0bac2f685ef107a21c42a8834d0b2a0a9c61cc38f011a070c04281eb115201f41358249075604c42ba856b0a720c640914c31847a08d403a8c21814a075a5f5c31d03fa225a459c0a51309112e22580430072258a225c971006e28ba03acbeb00ea112c29fc9631782066c0ba8421146d112e03a8beb178206340c78175084225f203acbeb00ea266c0c78177136a2fb44cf40758d6208b411e81bf17d630845cc803900ea28bc1758891038e22cc51240758072063c0bb807505d62ab45f68a4c80eb05dc1f88035090a10e40118119107a112c2f7853f00ea22cc0af87cf016e27ca610ca3f031e05dc6104c2d813e27a2615c0b90f9d2fae358803717d626140c0819b184329845708bed884205d25f5c11f023a33ec3588037045a08f40df8beb12ae06044cf81750842066c4da4beb823e046c0d58beb05d62244459809f176d22ce448837f046a05d421585191166119c4544beb92e20604526817508422fa60cd8aac97cf06344c04b9997ce2e644dc4be7834e06ac51d4bb7976e07240e28a60976f0e141bf837b0706273c0e389e89737047c08d809e8d6308b411e81bf17362a044d18be7145206b408e811f0d620bac5db8a7097cf08b411e81bf17c3047408f8be09777267c0bb8183133615844da4b9b973608b411e81bf023a047c5dd81a903562f844cd4be385961caa5f0c16702a60f5c0104bbb845a08f40df8b9b17762ed4358c11d023e1ac4359802097832f040bb818d12cd2f06512818112c52ef65de818f030628925deca3702ee29625ddc11f023a2ede149802107b20ab25cdc22d047a06fc5cd811d023e29745db802102a62eea5dbc22d047a06fc5cd8a5d176e2eee0bb8a3a976f0f5c0b34b9b823a047c0aa802107ae2e6c4dc8bb702ce28ea5dbc2931562069c17386b297372edc5cd4bb9831e26d25dbc29303521acc5dac2e905ca26aa5cdc3d705262e6c0d586b305d6059c5174b9b82ce266a5ccc1a913352e5e1008164972b020c092422184ce0e845c88ce1096e06d6229844f07cd06c60da822103612e4e16582d916692e461338504971f0c341914b6387422d8a0d9c24703ba06ca0ecc4d3076a0b8a0eac1d9046607520d9c1a103652e262398b88971b0ec45c4c27b19dd2e1e1cc8ce0970b0ddc1aa4579898608120e6c5790399163e20181648af315e42c741df8342077c0d94b69888e0e4427e4b6384ce33825b0c4c30a092d7622a845107cd229e13288a696b710041574b5984ca0e64282493981820cda453c399114d24de2138170926301840eb48dd82f631aa453c45719c110a621482c0904302dc091481f888e21aa40dc03700ed158e2b585628f9b01042ff473787fa0592315c3fd006e059a30fc27d076e0b8a305c3b105c5181e0318d4e854b0c74152435980c20d622e2c03f0b89180e0328172868b17341a245f9807a0aaa2edc40900860aba2e8c3fb1a5517161fe859983fe05a22c5c06719ed16260318cf68b071054026802505de33ac15d456786ea0d522b0c3fd02cd156e17887cc8ab310240b445178812059a0b1c03702c50f1e02e8cf686b3073c2e843319b222faa15cc4970605) (ReplayFast.packedGroup 6 0x15240388d5701660bbc28a8499125e02d2059c497033d012e026811f023a33ec0128a8f0302292c02585450b8201c405985ad0a9e0fc44eb8359153e036624482ef060502ce072811f023a33ec547811b05460a841e28315057a169c19f89f901ba039c50a404b8b9e153415183f1078a275c15d835905de2a7a024c02500ea0114249807d01020fdc0d281a7009215142a185470b9e33fc2ce804b016634e408f811d19f62f8401f80d909120c0c1778a93154a27f45cb82a5159d036655a80b5153e0a945cb8aec81670e141bf837b070628cc0268bc11aae336450785a11485012e0cb8074809301d4249807d010202cc026804b009229446ab8a1a81af065c54940b380ea069c012849300fa02040388181032e02cc5288a311526355c2e28a1b01ce27f2059c07503ca065c0c081a7092601f40408045023a047c06b83030b7e33fc15d840b082a02cc1498cfb144a28fc4af8a2c81af01d40f281970302069c08e811f05de0bc40598cfb144a28fc29f81cf139902ce03a81a7034a124c03e8081008a34e405980b5947e2a7c2e28a08816702c408c8859125a02e424c80b315b5020608e8119023e046c4da897d15860094169828d009a035c06c81a7146e054c67d8aad10b21c9c3958081004200fc50180b50a8a01c407280e7116502d62e78533016a0a8206cc9b512fa2b0c06b804d05a6009408e8119023e063451b815319f62ab442c88a30e56008401f81611406236c05b80bd00e216ac15040d7823a047c17388b1155901f668c887080f7012405580e700e215142a185470b9e15342af859305460a84042808701b2035c0f583c907960c6c18c80bd00fa01ec09083a904d607b42cf495f82aa25461fb8239070610ec1f384e109b612b2497c0e7143d24ae0d388a290e333dc24988708213047408c803f03fe042406148d3832e2a62459cd0b143922c667d85ee90e325f443880749157267c5308a5101ee273a253c3f7045a0dec21b83db094d2256012802913551ac60c681971459181e55f82cf1551009e0138025133516ce20d8476892716cc24986b105a2181c4ba46b185ba124a2d9c075033616cc30280748b67124c03a823d023a08d408f8cfb0b6625c416689750d62075c0c18ce512cd1ac611e8235023e046c04f8cf10419124e03a819b0925181e30380a881ef01e417a80f68927255c358897112f201d424983ed019e173c2f184310816103c208898d12ea0d2c67446b180ea047408f8cfb0c0b063c4b145b3833601d215ec04d0579169e08e8119007e03122c0c43b1a0d10f60ca8a2880eb01d453e89a3023629e421e858114ea10442d3896b007200dc5388a29059a064c0be8a6d148e04442d780cf1a162a2c2d48a1319fe014c1a182bc8b4f06540ce82d5031228a45368a47007e33644fb8a8b021e0134011811b1a16284c2d985a08b0301d453e85810b4e25aa2c0c43d00ea29f401b8a2902fa16022d3c1890b0333b4523457f809a012c53a8d19148d15f60ce819514da1664514443d80ea29f408e811f087a00840a981550aa328a40be8a46887b01d453e89a3052629c416b82e70e5501d64d1811d023e01d421e802105260a545388a7505ce2f8a253c45909be141221eca7902a628a40aa8a4709ca10f2225c4c10a0910f60bc8a6c869b047408f8d2c80eb01d453c415f87ee10da081c1cb148d01d6081896b00ea29c402282d913460b9c1bf82350152057c6b684d9150a33bc54581658a1a24ba0afc23d046a047c08d841b0842074c04f410380ea29e4538803714520fd401a822d047a06e44d182e702be0574116823909ca080c46940b386f60e0c302892a80eb010c01c8a2912d60644036ca6d09ca29e2022c6b100ea0114538803912d6010c514819502f629f46918a46808b01d44d18a810d6208b411e81bf07de0bac02281ad145229e401f89f7006e25ac14d802302320dec1c1806d01660a8c2d8854902ca101c544833b063a238442e80b7020502ce16d82cf069a29f2036c03712d600fc116823900da0b6c53e84e50896081a036c03f13ee00dc4b5828b0046046415185a90b621524081872710b201b404080b2820701c4026804b009229d452385811425011603a89a315020bac358822d047a06fc0228037007e25ac081843d14da067453e844b89be29e221ec103080e2e5a081c9f705360dec1c18a8906761542022c29b00ea268c54082eb07de1ac4116823d037e057c4b58045020625ac514819114d90d3667b8a748207040c17587cf00de228a0afca29023220f4011803513ee057c0fb80b714da042c3e7415f845a046411c889502be080c2bf810b069a129c15340758d6208b411e81bf00ea26e421e8ab10896260401b8b990afa2b1c17382cb114515f66a780750d62112c4c08037147608f411a8177031e297456e842102ea169c0eb444b80ea112c226c19b15b9112e0c08d2314b910f6021803917ce28ea03ac6b1045a08f40df843d00ea113422544a7985620f2226c38306f600e401a8335006e22c40d5844d05d622ac5008119107a08b411c80b9017a1f3c44a810b0405113601c8aa8889710f403a897887e301e40424075845a08f40df86b100ea10f445881ab0046129c24782e901522544225897107e201044af88a30c0e22cc4ba857d05a217ac4be844d0bea0ca427d898892a3))) (q (q (ReplayFast.packedGroup 6 0x2b0a0cfc9e10306273a025c17505e204640258a030fc6210c05c88c882eb0b442ad415b94fa274c5238a7505e20b44308412186fe0dec08ec3c300e7008408c811b015201cc0a641138042126402b806101ea01ea07bc11d0232347a07ac0f5148e066c52c40f58302062453e40b58042001c0c0818d033628dc52c89b515ba145c030806917d227842f68ac2810f0084003808100c202a203ec197149501ee010800712d601f44ad806100f608b411e808700f6008403e895b00c6018402f896712d608f411a817f12de03644c281d3038e136c05a40d9802a005c20d895081a30fdc20d8d6a80f7008403e895b00c2259c03d896a816b25844ba837f070626341ad8343117d02ce2728978810f06fc040c561178101f604680a880f7060c4be407589a60d4a010c0490042109c0b9402785e21cc2010c027009208f411a8021006e0d34043402180ea009c02480b300fa0554010823d045a06e4676807b1152020417380d081032ab40c78a2e80f701ec04082e711460b2c16b8ac281032a941778ab480fb069403e803717c101f60aa8021010201f416b89b5034e28da03ec155016a33b403e40b58042020405a80d19772266a05ac1a705ce28dc51f80d101b102ce0138049047a08d42108087984205d2040c0811355000e173800280fb0e141bf837b070626bc0d38a32809727840e28a58809301d40258049177a0e141bf837b070633dc03e4021823a047c1498039004101f652881771465012e02480750096267c0bb899a809708d411e804b03a201f411680490372009c03a8045010e02d405982e7125628946a989cd08320bc403c81c51a6d02d611a823d03a2021c08e811f00720084356872d034e0bc44e64087823a047c16580b300720d3401083e3010e34945db86a70d96069c2ec40b3945e276452681a705e207144494087845a08e41688b5b146e2b54194832b034e2b94501820b03fa1aa203ec04b00f902060d38a2e80fb08b411e8049037201141498075046a074403e8081176e34e45de4049804e01d4022823d023a08d408f815319f600dc1a680210092012c0e8807d01022edc69384810932021c52c89cf149a0b4417880510449021e0e2818313c1020636486cd05ce0bc44ec407d933e264417881c50d99012e052802680930a540138075135e2a9417380a5052a294411e823503a227740e286c8804f02cc013804900ea124c03e8081008a02d404380f505ce26bc025807a81eb2a9417782f1156a276421d8499083611e40e781811499021e0598027016a01d4249807d010201141c2823d023a08b41bf837b0706047c67d81b91a72021c177818d147d01ee03d89ae804f047408f802719f6225205ac0b300fa02d44d782d300ea124c04080f5082a26f435780a881eb013415d8181031a065c2dd899f1336269c2a485c51aae01c44ca80e7133102d6059804900ea124c03e8081008a0b9c05a8aa505a603dc69c8181031a065c52680f5145d03de03a849300fa020402482e7016a03dc0598aa505a6011411e822d037224cc24c8181032e293407aca8f0b8a355c07a40f7892e01d205ac0b300ea0124249807d0102011411e811d045a047c67d81b9023e047467d838506fe0dec1c180871a7208d41bf8cef023e047467d811905a622940d38083147e21942868bc119b2290a059c04900ea124c03e8081008a08f408e822d06fe08d408f811b12ae25d4173897119f606e44b18d39034e261417780a919de027c45b81d30a1a33644c64049808a01d4249807d0102047408f804912ae02cc4b18cfb12e203dc05a4003859600b418182250b82000c2a6808481ef106c24c843b02a625d423c80f705e2256c0e78967092e1d444a8817f12dd03de24c8497127502d64ba82cb005a047c08d898509120bbc20a80f701b2256c2e085bf013e173c2f881c303820a8a059c0750092255c03e897509260204022823d045a0dfc1c1815b034e06e40c58bc112de05542108d5719b225841ad898d06861ae44a888b505de2612024c07500fa0e1408e837f06f60e0c08f804905a60b645528cfb010f0634519404980ea0114249807d0102047408f8049135e01340c0818d133e266c67d8515112a26ac2408499033e01ee17789bc80970bc43578990809301d40c6804900ea124c03e8081070a08f4116837f06f60e0c02581b914662f046ab8cd9141e0d6c4568a428097012403a849300fa0204025811f023a33ec5528953004a044c0c0819714a22a4c21081751aae171428a81c3143627f4240807a8097047c08e8cfb0092009403a849300fa0204026804b0b6a16dc2dd85cf0a9a16742a483f1010e01c40c0819701ca0ae417780b305420c5405c85a7016902ce55a80b313b102d605a89f306b2271a025c04900ea124c03e8081008a065c02540b386b22932025c04d023e047467d8025009602cc09081e51a120aec6c38a4c83cb0dfc11a82ef05e2079421d841b09b60b8c24c847683cb0e1411e837f046a0dec1c1811f0236074c61641218b8a013408f811d19f60094089842102ea355c28a81c30902126407a822505de02d450f895500f503d655a89fb142e039c2c140b38b8a013408f811d19f616c42a48071030203d46ab8cd90166285c2d08aba81eb039408e811b13e6039c5088a5501ea0374534833f082e0af2059c04d0b62) (ReplayFast.packedGroup 6 0x1a4023804900be016401080f500c2019411e837f046a0e0c036819b158628744f0807b004a03dc0eb8ae106b62ba40e4811c80f70bc4561406d808e012407a805f00b20084030806514ea274c178806c80bf017c21e8a7c80bf066c2f74049808e012403d896b12fa016430240258876011c11c838301ea109c02f860300da066c0c68ac313c2287451b828d009a100c02c8021136a005c003802500f2341c0b481ff0402280c25680ab1a82070c04b85550aae14cc2db83cd010233e4556406d808e07945098a7514fa15fc0ca841114520aec20180590b7600844d18549000e0094038857d01ce27da02fc05f033a066c536405f91a629f2023c3f700da054c02c8021002e02cc20e804708761264300404780da0164024807b016a011c5428197153d011e024806d00b201ec05a802100fa01a406b80b301b2018402f82f5008d035e06b8a7481b31364284405f93ae065c4e94047882a0124036805900f602d406c80250042011c15d85bb0a92017c03840d99346065c4d3405f80da0164024807b016a02cc02f84d9152e065c0758a12816b136c059c06d00b20084024807b01662a2c0cb8181154629a406c84210201017e024806d00b201ec010806500ce017c03e80d903da03e40378103016a29d40c08a508207274c0c089ce816b008402f823500ca08f40e882f5016a2edc08140f983da008402380f90302268c4e981cb00f234ec53a40f99156291a059c37f046a02cc20d851900da0fdc02c8021000e05a4024807b084201f410085c5083607b420f837b0706139419b8b5b0c0e143448040b380da016401080070ac20fdc0b4801702a608e41c180f9040202ca080c23d046a01840eb817081f30fdc03680590042001c0b48017009201ec0a9823d046a08e41c1807d00c205c40eb843b07ce12ec256407d81f201f452340f98302061453640b3895a0f9c228815e80b300ec02c406d809201b44b589630092062c059896e80db01b451486b109ca28d2036c191031a01b207bc23d046a35044988cd881a32f045238a2902f625aa039c53d0969016620181b702cd01260248059021101260cf811b02da040401a804903d603dc083805700ba034405380730382275c5258a93151e0b2c07c411b833e0fdc024815b03d6043403b805700b6017406880a70542340c086822d023208d408d828906ce0532150c073038227e44eb8a4b1526269c29d8a14838307040bf8a4d059622aa0f5c049152e029c010805b14f205fc52a41c194a205fc53a419f833e012454c816d14fa05fc52c419f809205b40cf8a47030e29b20cfc1990306292a0b6c05b0211012608580488097072c17a88ba809308f411a837b07060124084800700ae016c02e805903a2284450989c91436060c0bb81c5143a283c06c85c519fa287c02589ef14460cec17a8a17063a2322024c04902b7001c0198020823f03141054109814e0082024c04900ee033411e837f046a0e0c02b805b00ba074408480d909b60d6c002811f02ee2edc4e78a5114d2070408e411f86fe03341c1835b046a08f40e889d314ea291c5428a8b0382072c08ec343119504265de855114f90126201816902ce17fc024404b86f60e0c5ad84e5066d01260db81ff19fa100c0a9837b07060cec02480730042017402d8057009501ce010805700ba274c4d18a7114ea0bc408f404b846a08f40e88021008e067c03983bb009501ce10d807280930dec1c1833b0042017402d8057008e005c0d280cd06fe08e406c84db06b612b408484810092114413f814b07ce0dbc2058a55023a2edc0f5859108fa05b208ec02100ae01744e989a314e229d40e0811e82130dfc1bd84a704360472040c2cf057501160408045014e26e207cc23d046a023417881c503a2230a040c9811502020407c84e515b103e60cb8a9c810311344c0404580fe01144f280f9010226040c08a8081f329740308020810301144f2807f0101011603f80f9130204241788ac700ba0112084c10914ba023403f823d045a046411a81bf150207440e28843118a020c449411f85ce0b2c494410981f2260403f805b008903e6046807f00d602a205ac0f90fc5026e1b182c0809301240848481047a08b411a8021037e001c02380a900e6016c02e83bb03a2026c4d189d3150229d40ad82e905e2175c49482cb14e1026e5dd81190136279452e8ac700f2071417883051126020c421409b85d206ac45081e111210126024809b0041021e1d681308093042411e822d010206fc024408180ae0112024c04906b2042403d8021000e0204523817b1452158407a408180f6021c05a4049821208f4116811f009206fc24f800700ae018c2b0807b05720a840408a80857316544d142a185d20a845cc81ad14510a8624f822d047a06fc04388a905722a1208fc11f0236018404f41138862337406741098212044c010805700f6018c150810f0a110a8608981090042018402b82a100f50af611a8cee85730bbc53a42a186fe08f411a81d319de24040f688b908ce23d20f6ca85030229820f2ca7d05aa29d2090c12103830bcc1788aca82430e141bf837b070627a417789dc82270dfc1bd811d0212043e27284a28213120411e8235093200840238113024202a4039810f00b601741dd81d102b60dec1c18bbd19fa042467c833b033e012e0258a510306)) (q (ReplayFast.packedGroup 6 0x6fc1ac8a4f14e606041f5c0a112e50c1e02b8aaf07fa010c0a98a73060e102c20d8421156e293c21c8d28860f13e427b82b78e620f9a084c057155e0ff4021815313b60bc415b85b7021229ca15bc4f909ee34242c28a4f156e1cc4683410985e213e427b84f309ea16742f9830702122adc20d83e702df1d8c28e876680af010c208805713b610242dc85e514e6010c0cc819b092a2a444b98cfd07d610c202bc4b90822010c53981990336060c24a8a9112e6293c02b8cfd19b20fac55e84310bc233fc15b811b067e286455580fd02dd140e286893489730bbc1788ab713b60d6425aca4f030629ca204c05105e2357a126c3ed07e62b9a11dc0a71375072617282e7140e01644cb40e19306066c54140b389f213cc126404b93ce2acc02883ed01c100fe01f85988087010c67c804b05a60b2c4b9404b808633e4204897705b22a9a021c04300ae102402d801709f208fc27b823702a6074467c84b90096277c5298a77158a07141fe83e7083612d4566404b8086102467c84b900b6015c00b84f909ee054c05983fd07ce10cc11b823f03a213d423d81c913aa29240258a86839313d423d823b13a2298c17884890392233211dc4f508f608ec4f58489038e0bbc466423b838a0bc445d40b385962aba021c03700ee08bc11d85030166145c0214503806e01dc204810d0a0502ce01b807708120de41c08503008602cc2ed450395560b2c56044098a0e14f428c853f006e017403b8409021a140a204c5070a7a146429f803700ba01dc117823b02a61024021842d0a2e150c52b45179a2e145a2a1c187030629bc0888a7a8a7f00dc02e80770a12054c5578409085a296c53f817f02162a6a29ec5070a1214f4557850902a6102421684488a7b141c0cd81890a7a3464527453d82a610242168a488a33054c2838973081210b44b485090a3225fa283c2d70a0d14ee4b48519830625b228bc1070222081a283c5090a0e25fc02e803700ee043456b450982a60ff40f945079a32112652d818114fd10b627c84f7052a10b20e0c5e9038211220f9c4f909ee0a540f9450385ae2aaa25cc2d105ae2a9a25ac2f311750fae1f683eb1571124e0d48b66880b101424243f584c20e645b042eb87ea124a07fc2eb005a179c07f44b191f2134c48044a7872e3634199449399be0a9a1bfc01306fd12161cb835d19a511f617a8d05025d06460c88d0501ad11c620f82c0869b02441a6417580a205d207bc25101ed0b5616a83b7967e0b5c5a741cb83962e7c5d581c71741072e1db81cb18d111b6008800701150c0e1818c6d03022cca181c197060511a65938c65030a31fa232c26b01ad10b621683e6883310645a78183163d11361e98ce8815f02bc06242db82a60b6a18cc1891491067618c819c85ab0b5465982cf19810b6e0ab81ba85ab0b5416d8caa8897100c22f443d99f20aa429a8405041110660c0819b18f10f4612881e301ed0f3661a8c6902f62caa18cc319079a060c0cc8b1a879b0c64590817f16710f2e1e58b1f02ee2c4a1e5c18d030230921e4c2ad001a0f9a1e2c3d907c6117a1cfc68905fe1a320f5c40103d50e161c2839e833b0f146318c6b033a2c621e2c3c5165a061c59243c58312061464243bb848e092c35f43b78392071463d41cb839632621cfc87303b621ba1cecb71035a30d21c2c1e103c621b20efc39d03bd06c60418445036205b207cc083088a03e219cc2ad06710dbe1cf83348623087c0858328835f07e40fb8bcc824f0e74199411d822a04740d7812684a709740fd424d88061162111c36f0f2107ee1ce844a83eb097428241f3883e0f9a0efc4c10a0106be0fb81f503f606ba08ec24d023903e60ef825301f104762b4856f0b36163411181f3035d00ee0dd803b02390a9625c831084ab0ff40de4123849e0e3c05e81228087010c2ac4081872a0954152808087071244596437f800e031211cc2390a050dee1d68271025d021e138808686df1c5c28f879286cb336c0b34363964a039c5f940f18aee0d4407840d98752036211cc205080608e21adc03501890d3623281cc8693094c0d74193832631aa152c571054906c62b7858d03610cf62b180f286570e3c1954329865230dc46e8b2c86530ca40c4819518390cbe1c78249065702e40914329961a05f458c431b87ba0f8423b4319832e066c0c08c6e860705fc58e42f584aa177206cc30d01b10ae61b28356854b183427e42a18986040203dc50708d601ea0d9c1b304a716342b74073895201ca11ec30d016907be1e98d3082b707bc256407380e6056a11cc205040e00fc0b342258f1a1e3c1f341ff83fe0f9c294878c83ff14a43c741cd895609bc0e641ed8ae604c2030c1d303ae01840b941eb807a0aba0f2c57b0169070625883d0836f11b423883e6833f0b2c112405580aa0cf20c8c24f104105b612880f881030954040415b805e0a92092c25316d104761fe816881c70a54071411b80a61682084c2f5090a10540e4843908d1040e12e8b8682030e845c840f987262e5207bc393065e2e5207ac38d0172095409140d9869204ba06bc3a901a604ba05ac2e107160dca059c4c5127102061ca812480fb13442ef407b84fa0edc28382e308de177a036cb8b173a05ec5794065800e33ca02fc0a30041012606d8354808f0114012c047009203d402f80590042) (ReplayFast.packedGroup 6 0xb2c2e1817702e631ca04cc1a71705023e047871b0a4a1e62047c52d011d024e2608092806300c4175409385260a64093408f8a421c92039c3b500e501fe3ae87670a461c3203ac295052601d459f82cb168d01d614a829305a60b646554073852a0a6403a40698ada172c19040598782015e27a83b119ad0136181846880970c74153404387a60f6c22e403f8eb61a5c04886ce805333845b183990299009e1cc81f480070bc417789ea800333e40018d190002000c284807f0891000e0018027158a00fc00040278002000c55380290086054c1fe802715920fbc17282a30b5a17ac02681a500ae012c5664057890634ba026c003154e009c56482e5000200a402183ef054616a41fe828b09f213dc0a987370ac2003c1f384210126294c568818504022a52000c003008608fc117815300020ff42848aa712ee18ac0138ac9037e0b940258acd12520284038404b89f213dc20d872b07cd009e0018509154e0ff402184f909ee13d40a98059009626c456682e70e560f9c20e816515a50006001800112ee000c5628a77009a000c0218aa7158a009c5648a7700ae26c40348acd093e02840b3807185e6277a034c003158a009c1ac84a500e1015e1f680ff017e0134566835913bd009e0018aa707da010c02c80b3004e26c453b8481034a00b417380cf0b5a173c2a785e307e2277c0268359159a1034218400182a6000402b80691306100c216853a80d301cc034823b00e6023c03484f915d610941f684f5019e173c2f185d5008610c42098d1914bd01a614a84f909ee054c201842d07ce1094034408f852a13e427b815315662adc201842507cd01ce0a980731566100c21684b480e7010c206848707da10c42f185cf019e054c11d8059080610b4039405780020a5402184f9047e13dc11b815315be2abc02c8403136e10b41f38a7f05ce296c2128ae303a6071c46040018086015c000808f155e02944f180a714fe02fc4db408f811e346425a408f9a320b9401b8295008613e427b815300d210941f38407011e295c533805d06f20e0408389f506763622047c05d0306061c5378a7b022201da034ca6303062a1a000c057052a010c27c84f702a625fc4c3897307d2122c212828b05ca0f9c203898b01c2023c2f185e10b9e17f404c829f000225ec0e083cf0a7610940348ce9067e0d2c266898e81c325fc209840f12d2263c0348cd880af03844b680e112e60b942418461087e08fc11b8057093e231c68c81d281c3120c230843f00860384089849f0212120c230823f046e046c05081d71aaa060c527411b887e08fc11781bf135a0ba40d588ae8227010c2418461087e29cc24f810985ca24b2070c483087e2abc17284610086127c49640938816106c20e8421159a2b4c529843909520544298407f83360c6202bc1c3038e35544b4404d8306294a01fc19b14ed009e27c84f30895000e02b804309f213dc0a98003007e0ff420d83e7001e1584025823f045e06fc01382e50e55009e541802706b2297c0c080a11305009e01389e6809713e4279849908b100fe02b803f05ca0b9c0258adf00b226da025c00300ae00fc17384f909ee13cc27a81130096016420189a500e6264c683817505e205ba025c00300ae00fc173811308220b9403f848100860134178804a80ff02cc56f811300e100fe021803f016601fc56f819914fd01fe01f80b30006010c11f822f09ea01c4089807f037e024c01b836481270424070407189f208fc11b84f508ee11ec21381d0807f000c02b8043090200fc2528059136e01c40898992809b104402189e7009a2754213819b12ba16bc30189ed1396024c08d411386b201cc0898a49033602844b441138312060c050896c80e726940c189a080e30fb42088d1b081100fe25280570902014401680030086100c0398a7f007e278c1ac8a5a807f015c021837909e613d41c0818102fe25fc54d8cfd007e0934573833b140a0a8c18e85ad127e24f42ce851d0611014602882f1033d01364f189d503062742001c057008613e4279815300060724240804d15d60164201845f137e0b9c0388ae300e710441f6811280e313dc395843316b90136001805700860fbc1728073130e013401482a30b62173c2a485e3056e2a1c0cb818100e22a8453185c51aae282c0738a20856f2b8c208808e80e7015c172843f0392000c24f8043047e08bc315892905e201cc4f541c98006015c02180b315d60b945438199891e24b2084c48b125901ce05081be8007015c08482ef0006010c0b380b315be121c499400380ae0424177804309f213dc279815309020adc201845f00061cc45ae400380ae0bbc02c84f909e6100c22f81a50006010c15d82e7134a06640cd8183135225644d0803f19fa00dc21581c9138605a44e281f100e50aee17780431251000e00189b6856f015c24d810985de010c27c84f702a60ff415b83fd05de13e42798421086611640b3823f046e074c084416785ca120c49d410994be2a0c24481c71199015e02184f909ee13cc27a815300ae2abc1fe81091566116424c8ab705de1cc41f3841d0a062af2084c057155e13e427a81090902120c2d98ab68213059c55b82ef02ce2adc20a8109008624a418382e90bee26b42dc82bb009a0faa0b3c109087e015c55783fd09f208fc27b822f02a6106c1f3800f02ce)))) (q (q (q (ReplayFast.packedGroup 6 0x2ec0a581390e061a2411ac213024d08b611682d305b22f52116cafb05962be20dac0f106ce0d841b681b502721a420dac76b0db618ec1d480d30282052c334870f016e06d2078c1410da6003400e8147018608b411b80f1046a052c38782370c7609ac1cc83c3075e1dac0c883930e9108d611a80bd07320f7c00a814b0246189c2b4826b0ae60f0c1d183af026218cc67482f117b508d61cc814b046a08e61d783c2846b02f40aa8bc502a62efc127812d002a007406e8bb301a61c54109823481e300740068147018608dc11686d301e219a211bc399047103c6309814b0cbe084c1cc80bb07860e8c1d780f101a619b2116c22d02721942116c01d001a051c06186d3027208b412783990c2e02dc11b8691047313046c68336846f185c0aa8153177e2f1411ac17b02e508b609c86170426052c34342298662313a110c2110dc90816383829d0e05080e325851f0c890806006801d02b2054c1028203098a03120fdc15902a615e436941f599e60d5a0f4c6a90c3602dc32a41e587622e220ecc6450dc2084c38e41d789a2133c07081de839b084414141c989de0e3429c41c1838215a20dac21301e1035e5c781b501ad071e1da851081e309ac078812e838315cc25541b787620e64171818719dd036606980d8836b172c2bb41ad9062204428f8832810b06ac04241a584c2130c11c41878846338421d80a282cb07ec0ef8229044e1594289846f01c1000e00183c880f7000c03d407d800601f20a6c0030b0104ae0018b5c8243000c0db410980060882070c0030369032e0018d068147000c06540a180060f9a049ccf307b60a5a047c3b509a6144203fc07f17560bc4662407f85de0bcc5d3405980720aaa000c00100b228ac4d281ad150501d6000818f0306289a039c18f02ee296a02fc00112ca06a44c140598002017c02c8a3c80bf06a40d389ba80b306ac4ce405782ee06344b4405180022924515817b12d9007e187835d0665006e0f181e9115d005e00582c4801f003c17482e516f1003e5c182e71969000e0c3800306da01ca001c1c70006059437d807307820efc02b40038006003c1af800301c201cc37d814d021204ac0fd80a0801f000c070801706ce003a00bc0e100e6003e37d814d0772024c0504003830e01d402c83e107ae01cc1e083bf00ae003c66b84f3002e000c25080a308bd000e02c8002802f0384386808f0ecd003e03983c1077e015c00f800f0282031403a8481052a005c149801b00fe017c09087670cce023c31b87570172229c4e389fd13f6022c0288994811f147c3b1407f803e003c06280e1052a18a438886610e1a02e40e482ef13f9015e02c805680eb016403a818700e60f041df8057857a015a03ac01f001e023c039814107820efc06281a500fe01d40e081cd0172148c3b841cd8a46190a03fc0e1052a07240e68cd700fe27f20e6c0e1052a27fc03fc2ef00fd072602c81c8834b007c00780c501c2016431487110cc2069405c81c99412282c66b408f81c2023c37d41c18c9e02e43be41b9876214420d2c0e10e361c94231870c811302240dc419984e2035a0c9cd8b0326062c0c7817718dd064e0cc8179032501c616882dd1679000e0018059052a01c4566412180b20a54090405982ca1bec0a08058834706340bb818f1641016602c80e182ca069202cc0590e121c3417b870480b3059437d807300b2071c0d180e106c20d9c0e084f10a3e1a7c3a986490eee1e14088876283831d543c5877d0c9e1a943ce876709de0442051c0730782028c0e041c782ca04e437d41c1802e008466b822f047e00040dc40e182ca1bec03983bf0782038400b800f003613cc4538cd7011600820d1c165028e1bea02cc0e102ca1bec1d8807300b208d402382e3087e1364252419f983e30bc0c08b0e8333318c0be8c84814302843ce852b0e49028629280a081c307040cf831b0332061c0708399034608b467041c1833e0f841eb845c81c313d41d883c107c20f5c22d8cd7008a03843cb86c1088a1d4a0d2c14b0df5068e1cc8056833f061c18d819907c20f7423c81a304f6067c05181d10762005c66c82e2833f0ec427a801700420f0466b40f984a203e20ccc073030f059437d418581da2eca0bac2a1029905ce19580b9067905be13e81d882d31354252416582ca1d1c17e872a82cf086c144416585fe0be439840f380de03ca093c46501a603c208dc1dd0233068404881cc8227051403b41118756045c18681e508c90426149829906dd024e27981190742335a03ac6750a4619fa039c07500e6052c382407380ea1cc403a80730e8a09b428f874107320fd404983c30db21cd41d783b30e761a2c08481410cc504261c78191021101ce03a83b107861cac1c4839907360e5c17087410cc61cd4277811500e61cec1d2830d0b2e15a407a8109828e18c207fc3991aed03860708751088e1af2070c44108861aca067c18f02ee31e2059cc93186606b45b740a18a3a1c7a03ac07507ba0f5c14a8017001e01dc0508169016608740678ca702e605fc63a40cf801e005c03a8077014202cc1eb8169043a0b2c1ee80170526327c0b9817f18e502fe05f8c8e81670a5414980b3191d028614a80a1191e0a540508c4f07ba0a5400b817702e631d205fcc95059a3222050c0a1052602ce1658c888143005c1ee82950526) (ReplayFast.packedGroup 6 0xc104821d041e02c437280f10122092c14185a30ae61a14232862281231a6c093864480db031401fc049044a08240aa801502a6006408280570416034404f806d007e0244295814881231b44048875e818b0f7c00a8ce9044a05540a9819302f208ec062821b048103161ef83d9086e08fc06280d10482085c100820284831c0c38582b50e2903160aa801502a6006404f806d018a0bc4385423b8476082211fc00d002a051c03b423b81ba08de00680151a7d089609c822482f305540a98c3318ce05e464042358e2e1c0c17e870a845f000c02b420982a60554104832903260c440aa8153032608740644223818a1b92104c1530446139426f82090006089610d86e4844705540a98c3518d205ec0bc8b2b1906003400a8d3c8443055c0a98d0f0001086e37b852b0dfd082e343869b0a561a5a062c1410189080606c813d018907fe10e81a483f714b437b41f584220f42024c3e307be0f641f280490e2e07fc3c841f18ce21aec07b874e8367020c0d9816c833f1aac32f80830e0d01260cf852b0091067e38e852d0f29017e10b862280af088c02b805f0e4103760aa8153033e04dc06e41e9894610ec25241d98156013c29741d7809e01e429b41d387220b841b941b587f20fdc2804191806e35120b2c1d7098205920b7cbd101ce2cda025c02f009504fe130813e813b0e5c04e401f872e007a08ec251023905a606286ce823f099408f416782ae056427a82770481052636380910e150226131808880e70eec0a482a100e5052612382490ca904fe0ac81530af104de0aa8153033e05dc0c68b1a804b0094000411f88ae0b6a068c15502ae0342089c2210da503661fa800281a309ec06840c5818a0d8406c8147018a1bfc08980db802a00740b7802181b600841ab4111970a0f0a06cc0c509a604da062c6ff018a14a437e40c5826e0ec409c80f100061bfc277800d003a054c0a38111044e097c17180d906ce031409f40d9802a0f7c67484cb028e0ec41ec800d003a054c1e183c5072e0ac406281690412136c03b82d50c5a1ce434480d90e6504460a3800307620f7c1ec800d002a00740ac81530402047c1e183970562031410584e119d201dc16a862d0e721a24396873302221ca208fc201001a00740ac815306ce138c08f413f89ba135c10441378dfe044e28f870081e709a407880750d8903c6135868481a311cc0e9409d875e0d741e1407582aa055c13c809c80e7091412386a880bf147438e40578a5614943cd40498a4e1c62000c001009209dc38081f1044e086c0fd86ff0a3a1bdc0a48143040101260018049000209dc028c7010a3a1bda024c00104ea1a14000804904e61b12024c0490ad61bfc36982530de2048c09f865a809315d425586ec8003034402484f309ea000c00086bf0d86147435d4001809205540a98073087e0004053805100ae017c0c08a2680e70124068800301e201cc26d807509e613d40a981130f361e4437085210a1a0574079879482270124068800301e201cc26d807509ea1c041f183df07b20f940a9851d0a36143436f822502ba03ce51e8499148103c6024822f05110346024822f02cd01d60aa8153151a29140bb8a6a80e705540a9807314fe28ac0be8a4880e705540a9807500e628e2024c049001a0054089404981a2095c02486d281af05540a98b6b15de05ec5af40d182aa055c0ac815301a2090204ec09d03a1030e612818318b10126143825b04ae003400e8145026e030c06b804881bb2c940bd8c628093005400e80db0091035e0aa815301ae067c0bf81971615035e00e800d018605540ae8177031a07a457b40498c4608541b180488193003400a8076804b055c0ac825905b60094120404982aa054c10a819f178e05dc5e1402187be00546794003828e050400180210476188a010c003028e05040a58021009218ec1cb83671aee080c31340498042012405b86db0daa1b841cb83671aee03c2024c0210cd2197c33b839706ce147c6bb867a8007051c31181470282052c09c80c9003a003406180490cd20d9c00182348093051c0a0814b0272032400e800d0186008406b86e502720124348869b072e0d9c28f8d770d41012609c8147002a0074024877306ce000c3c080dd01a62eca001c39707c60f7c1ec83e5061e000c19a404984d604e40a3851f072a064402487870ed60ec41cb83670785012600a801d075e0d841e18377072e1de4269804881af008436d86d50d061b841cb836705ea15a42b9846504721b72064c6230042007400680c307be005406486590cbe194433b826b071a12cc06b851f0cda19ec1b084d301b607d2064c0c90da503c628f86e281930084091856d06a2032425981d901e61cf2064c3d907ca008418a84c90dca084c10f8bd280430f7c1ec800d002a0074078836d06ce0d8406482af19d206d411b80210c42050430980bd00ee08b2010c0f106da0d9c1b081b5046e00541ef8ce907b20034157801d019200840358141047608b2010c237002a0f7c67483d9001a0abc1f2801d062603241cc84f302a605041df814b0272037411d822d014e02940028021070e0b7c11a8115071e08fc36e86d50d060c3419783a901a615a44f88596847f0e3c127812302e615b410981f90b962e3c38a42358cb219b432f82350ca108ee05c80bb0cb108de36b862d0e72)) (q (ReplayFast.packedGroup 6 0x12e1f9804a821709a4136826b10e9042608488f305fa240a084c2ff05f223d2082c0b911b103d61fb825480f701ec61a8c6902fa325201dc03b037d03561e980d481e7128c0f4847e81e32f2c64180e917f1038647688e9053a239a06ec1c701b733541a940d98bb606f206bc0390bfd03461bb85668123024445a402980520762067c02903ad0316014852e818700a429940c18a52147c4a540ad816e02e447240a3817211f2048c15d11c5023e26881b8811713a427584a1096e10cc00e40298dde00a417e86e8805300a437c407d80722d6a014c02902961b9a014c1470c4a050401481390d1e199403e80910e9a02743a54089896e0092014c141005101ce1608cf507a6001c15640298112030c01480a280cf0ab400f402980e60ec4045802907860ddc04784d308de0d541a9806719e5022e04481390182051c014807301fe142c05680db011618bc17b8634818301cc01483b107360f0a044c073076200a41cb83c280e700a4044807301630e5c1e1837d0982077c25387cd066d01ce03980b105ee147c3b040b18a3e1cfa044c139018602240a080a3828e0342044c07301121a4c06c83ad022e13c4148828f0726165c2b4816d0d6a229c28f8774811301cc0a0838b05220a2c278828f0112045c1d685970b8e0c7c25785690186051c051851f01ad028e048865c8113051c05640738e860bdc3b2402981120d84014878900e619f405186a300fa033a051c0290112028c039c361011200a43c4807306d2193403e80c480e70224014877b01220302014c36104fe0a2c14783b10282037403988a706da0d9c09c80ad016203841c9808302da15bc2de82ed087e00a404a822709ae0b8a070c66f00fa1852058c6b70c3a01f43404073828e05041b08367016213bc1c880730eda18fc048866e80e70d9c0a08291051a0384056861f099603c430a8635022a0e94039834481e3197404886f2815b194c056861881c301f431240dd81860d843bf81470272190403e869881b7191c3c1807d0d3903660a0866a81a3036c33940c985560aa4003844c8113022428f80d106c2036409c80c881b313c4148828f022a0e4c0b685690272165c1d3869481a30d9c1b680c301b2034406d88a702721a0206dc64101221dba06cc1410161034606180d10ce604cc34c40d1914e1a040998656811313c41d6851f01120d9c068807d06c21db2044c11701860a2c148828f0716165c2b485c7063e12bc1b6836101ae01f4044878281af190432388a7020218740b6861481a30db431e40cf827a193203ec3a900fa0ffc23240c98282194a062c1390d45030e375830105f61cba060c1470c99014613d8050816319e43ba80910c8d02b60488692814704cc33e40a187320f0a048c28b052201a61c780b900d20cba045c4ef022e0a44147809101161db4337838d01ea15a42cb83ab0eb1022e277811705220a3c1d4808b0cd60e542cb85690141022e1d4811705220a3c0e4808a812313bc1cd814307860e8c1d8877b0f121c8c1c680d304d60242050c65d01ea1bca048c11705220a3c1b9857b025d022e2e6807c81130a2c148831f064212bc05c81010cdd01f6148828d01a60d1a03dc0cf018501d61b0823880e70a3c148853880db018c163405f80be01b43d480bd103901b605b80bb10b5017e42387eb0172237a000c00102c9015e000818680a300040db404d800207ca024c00100f5011e000807c807f0004095402580020482010c0010211007600080e080330004051401580020282001c7f90f9207743ee4001802a000c06c81fb00021bf200ac0150032000c06c82348033000c2798221004a0a1405380dd027e1b4c10a8622802b05140a38234801b119c08c40018032003400a8077021a000c08f8001003a008400a8019001a01dc01f83d9055e1c3c355815903fe1b540ae870302a6312414e8706807f0f6400684c106d60ce2010c2370031007600a800d0032008403b8003023e05640d280d9003a0004089810d1905008600c810b0192006200ec1e30039006600c8003023e000406c8021007e189c024804703b61b1c03a8175043d0126000800302b2069406e82150da900fe001811f00320364010815502a6078c194803f000605640d280dd042e0844310404782a60554194803f89ca05540a983cc804300040aa81530d56007430d8329042e037435684e500de2caa00cc147004204ec00c80d702b2000c08f81ff015204d4046803f041e00040cf807301e60a0c0f885a3073e0ef40f6403f8006047c000811301b900660068003023e006404540218006047c0a3801d03c6000c08f800102aa05640a981ff0daa057401f817f0302060c09b8021162900fe0aa81531616065c0cd8137184e008627283ca803b000435586bb03c2149435380d10d85000e001800104b20b6c21f804702ce00740a58002803b014437f40038006088c02b80d10091000e001815702a61b940f181e10d4e1b44044852b02d1000e026806d003a00fc269800306c2087406d401d803a013410e822e803b05540a9801d01920ca200ec04d00da089400a801d09b61394010404d84120f640aa800d0122015c156823f009a037402f800304020304102870e812301b41128209001a0054048805f00ee0372048c01507be33cc26980ad0571017e02f86e480db1bd4062822500da) (ReplayFast.packedGroup 6 0x1d4258890106ee06e406d80d08147042c0a0884d02b2239c0968879027e1fec13580f911fe028c47b8397023a0d9c6bb8900825b04e408540f991e6042c096815b11fa079445c88a7113204e443c8141109a03e447a415b91ea0bec479412d82b2239c085813910f204b448041598296042a0abc4bf012904b6096811d027f051c085411d8216047446883f5027d047643c87fb0216147c47f808f014223dc08e88f8827f147c47f4137855a10141554109821212442468c9a82630acc098834305a2306a098cccf05a23322023c047027e2d1a048c13105ae0b4460040818122034c43e4067826e241a028c399000500c618e81fd034e00c200fc01f00cd010604080511089007e00f80410909047e46b80b7023d05565ed8bdf059a2f5a050c3af06c202820a9c523111d052628d89168287050c63b817b18a1050e0ca8189184504fe1688b4e808f0b74023413b98ea31f41a18bf08247005c689407182460b5c038413198220b2c602412f99460b9c5bb4127842e23a2092c0af1115048e09182d905962d22091cb4105a632b2071c0e31ab206e2090c2c1085210940dc411f91ae02ec43440d98bf6036208ec2130176049a01dc03b17fd046641e844310c1045e41f811910bd0456069888082270fec20084a481ab03540af4109891e122424a8cd081470ea406980a280030424000410d82120c12085c10911f50416442851b110503de492851b1245038613d860a819b051c001c109000502d61db82dd05b232ca058c0e1025e32aa057c5290a3e2232002c0a50009027e47582fb11d102665f78bf302ee2f92040c0bd020a014605b80bb10a90126024839d0356124a024cc5b0132325a023c2d3198100fe4a180b910c500ee0c28b06804b064c0b1819c803b163c39b849c802b0104156400d8012027a001c909121a0bdc47d40018002052c40140019006014400080030ff2009428f81e51011000e3fe8003101e0bdc4054003900601440008003114e147c4034003828200340a4801d000500360a08809000600343ee400380061284252846b086a011c00a860b0462089c11982a5037600ec0b084bb02b602bc1bb820709ca35da006c02508aa1144023800d037100964538806803b115402487ba801b092c404845108aa10fc27a83b10006011c686803f04621ffc1c884ef022e0b841d584ab0aea182429c84fd061612bc25640019006014400081e5003a2034414800d003a20340f28139024205043d58025011e2092012c3f50fda1f3c12381230ad616940f181cc803b04e40f2801d0f961ef408b80b1102e0e4422381410f4e05b4041856f0ae202042de8025101d02c60f2881902721ef41d6811709e20e640a087a700ea05b44098571011e203c11e8810803b079400e87d90162147c3eb40b1803a05043d0839907ea01d43e387d50162023c3e940b183ca1f6409c87b5075a045c278830d024615c405a87d0810f17ec2fa84a4803b050400e80b10a3e09b427881390f621f0408a816d075a15a42b885730c1e0dec04380cd02160ddc1ba8397106220ac05a830d106a0d841aa84cb01ed042e09c87c1075a1ec41c9811509e201d441a882b05c20dcc1a080f785e6143a058c141003a09b409c839907ea01d4058879f03ea1ee2058c3f504da13c408b83ad0f4a0e4c0b6857103ea1fbc3f982e1011e0dcc18687f0811f0d9c058401d827207943d987c3022a0e4c0b680830ade15c42de860d003a20dc2238125105a009625782e107560bb4086829b062e06b41b384a6803b07943d9816d0ad215cc09c87c304d60e6441683ab0262023400e81f50fed0076130850519c2131c25e8025003a128c21081d4801b147c413400388de023a000c803000204e43fe87dd0282000c0a087c9088e06cc3d240038f9604ec3de4001900604e44018051100e00040a08003101a1f3c3f087bf105207740a9400387ea000c3de87b50f861e7c3db87b9021606840ee814280070fd400187df0f8a1e8c3ed826b03e9000e1fa80030fee1fa43e381dd001a1fba001c13f03c2091413782110506168c2d285730ad612ac089400187ea050400087fd0f761f743f387f9000609bc3d287c9072609140d0811d02da03dc08f83710ada07e40fb85cb064620020a9c00d1045050e278811c827f1f2c09dc7a702da15a42b984ab101d047e041834902d904761c98083023a03da07cc1c102d90146401814b027e0144402811f02761f2c40687df01f205043d3413b8ffa1f2408f814103ce04ec07c81a10f5a0d3409c879e82770bec3f1411f823e203417d880e823f1ff40a0811f03ce1f2208fc7c902721eec12383f5073209ac08f8283041e04ec5c6827b08ea182c02384bf036a13b41b380c7048e09ac14187a50fce06bc0d8413b8a460bec416411f8b4a15ac08f4051827e01440a188150fca09a40f083f516b213043fa882f0422091414185a50ad6048c09d414982721f0a0a1c1430ff90146402813f04ca01440a1880d0a4620a205ec7a7102202f43f4409f800e027a0a2cc7f05ce2db20a1c2fb0ffd04fe401814b027b201c3fc8529100904ee0a087ae826f034c43d4135826a212405d885c826b02dc05c88e0825f23ac15a88e68257034c43b40ad815a212c05d8866824309b41358888823f05b43d24119888a207a089c7ad02da1f42086c4ef03a5))) (q (q (ReplayFast.packedGroup 6 0x59c09f806d019a051c0148ba316f2300c655807905e200b4639805b03222fb46a28c490386008c01a814f019e02ac5eb402d85e20152014c0e5014e059c09f806d019a00040a3848100422e9c5be8c0f00f200b4173804f00522f6c01a8d4518ea05440e2810d00fe126408c80850a96154c2ae80c480530394053816700422df4173802d00da2e9c0a3813f019a000421780e9028a00a40a4819109c2313c01880d8805302ac03c80e5014e059c09f806d028e05440e28029019e152c03f808502c103960668001028e052c072847082cf051c03680a9019a00040728d7c80db03340008147014a052c072806c82c3126408c41478276026402e816081cb05b40b380e5028e136c0b440e5883e083c27482c9078e048410780e502de00ea0a3c3c7028d05be1bf8cf282db13540b4c58b0039059e04e84708017002c1ad4165837a012444f416380be21ea0b0cd4f094505765ec80bb15f1056e0ad80d1004233320adccb1017e32f20accc8b017e321a0abc0bf1809055658180d11611054e5aa80d116890536032809d00e501962fa82a900b20aac1e98065008d052e0a58b3f00422d1a0a5c0cb00ea32aa0a4cc79078e31d2077c0ef0a52052208ec11d031a05dc5914147993e01d459b41418282247a0a2cca70042327a0a0c05f121504fe6478021191104ee09d8cab017e32ca09dc02101a23302070c021189d000e0708002804b00940014137826e000a00fc01f0005007600e80028033006400140e381c6000a02bc057000504e60dc8002804f009c001409b8136000a09ac3af000504ce1b3800282630d84001412f872e000a096c3b1000504a60998002824f0f0c00141258782000a091c36d0005027e04f890b011e246204ec09d000504860a080028207301465f8343195902be0578102823b2c5c0c08c28823700845824069861a01a2077c9150a46250205ec38f01720c341d380d3033215d42bb85c906a2150419080ef017a0d1a08cc3c7196a00846614117822e03440108cca822f32ec05f8cae822713ec47840e1837203840f741119a322c7a07bc015091e120c64680751661005600a802101962d0a00accaf00ea2d2a008c015064e0f4c07b801119e5043e57f80bf15f5042e03a8c04820b2d440658cc2815f02bc0a981248207041444340ff80ea2d4a07dc075196903e659d8075194503c60788cb101962d12078c07501e101c609782e900e103de1ea829681e7045c41d844502310226044883a810f04d40438095023d01ee04c881b00f503c60108b4c818304a41bf40ad818203dc29180ac81832534060892681bb044c66d40db8296000a06cccc7004232e203ac2d900e9034616b807481970b4c03a40bf85a201d205ec2cf00e902ee16e8074816f03ec0484041808202f205ac5f901b1015e02b812081670fec68140b187ea000a056c0c1129102861fd801480af000c1b083b500ad023e17b807480770284047803a814305bc01d407780ee01d2028c05104ca141204cc0b500e902561808074811f03a40758afc81170ad403a404181ca0102044c0b70172225a040c0b301022d940d48b808103069c0d58c5280ef2e4c59982d31939004e09c80028017002c009807680df01bc03a4047808e01d2038c12f05ca2dca030c07100e9017e14e807480af009426980dd06a900961bb8d8c803b0ebc0884019855217ec0ab40058006051c00183f5004a052c10f81410732028409c80df114e001425084a30116007421f8453089e10cc047842900020aa400c80c7044e090c11580f100c20e146a0805f042e02c44774025800a043c0018399000a009428284df0945009600284a300060fd41b38267018e09741158243044e028409c80df114e001421a84330e6e137c04a8001055210fc0308171004a11b402b8081028a0e1402fc05f0432034c03788ef01762352012c00309b210cc1138005045601840b88367086a0aa400083f5114e1cdc12e8267014204e406f82c7004a020603381270131017e5f2817717dd00960128057842e08544674025818e037c02b802500e9015e6528bcf193a2fec1a180ac804b2e4c17382cb014e2dd2010c2cb00e900160018025000a0e64010808909fe015c22984b7029a02040a3800102820f0c1d980a107ea023c6ac82a9018e0244065805f015a02fc098813b03063302065c15500e9024600b8d108113009404080a5000a03fc1cc850509ce089c11584230b5e07440794081804a051c0008141000a0e641e183b301420fd40478d59018e011c02f80df04322eca010c4a5000b126404a808909c200941cc84d5126e10cc04783c30bea040c01080a11ab20fd44538737076611840a380c70002037c0788091000a02b41148177027500161c2822d000a032c069808111de227408d88be8197062c5d7409187ea031c02f80d1175e05fc5d64025804a126426f8094804b02846ac807506ce009404a85fb06da0284038813902460db41b38025012a17ec09c83f50202031c00080a10196024405640cb81962f741658bd881970b4406540d18272086205dc0d110762104427885103ba0a7405d8bc881a305cc482889b036622f2048c09101a6019c17b887c81970b5c5ea4025896e12fc27188a707ea07a40658024814702540014089897e022203ac10b014623e41d7815911ce04b409f811d06c2) (ReplayFast.packedGroup 6 0x48c09980071afe00a40088032800f001c01e811f00220e0a003c06b00ea02ec0ae8011191500160098009026235fc002812302620024099800716b6036c012800309ca00ec0718022800f04c40038cf480130014004800309ca018409985fa80130014000813300fa004c00184e5006604c405b8017092e00da002c00309ba04cc004801d0006139400080050012007c271813102b6045c00984fb016e222c4a480d3002d002600281330006139403085db001a17e409080b5003e227c079801b121500160988d7f0262000409980c90012123400184e309ca002c05d815309f6000c272813100ae0b0c002803a80170024246800309c613940988057058600ec00284fb197a01d40a940059292034c06d8013015d000609180008007002c09880030b0e00140ce4037822a2442005c1310015008e01f80ac801711c40014005800604c46bf40038072000c012802300923004045800b09be302c022804701b6001401b80a30226301a002c4d90006303426f8c0b01b6001447884fb180e126409c8c090a1a246a024c00b004a000c0118045008e136426f80db026601240108497182e30640a0800511e213ec609849902723054286892100be245a024c02117ed011e1408bf700422fd201cc003004a008c02280390246000406d8131026600c40238281121e241c02f8bf4808f0484489891d10ae017c05c8bb0808b2ff40108bfa8063048409181330099008e0918001000604c40998031024201140098047004601ac4298049009b0dfc0834049849201240748281179101260b9890e808f04cc069887f00d220e2022c0130262011409180010266019c02f890e808b048c000813301a6004c0b1887e8047008c03b40318026048c00080db0256036c09888ee8017009400180170006048401880610246000409980e9001600a200bc01702ae3002021c123026602c408080c6806f0fdc06a843700a2010a012c1230262004c06f40238502008a001c123026600b400080590bea10f429a8025006e021c0948002803f1244246801e807f04f406980ae807b2be40688afe807300e406580751801005e06880211821000e0988123002e04cc6908002806f009401b80e701da032c5fe4037804a00dc0748b09017e2c12012c10f004a032c5ee40258176043a001c03f02660b0c012803d055e01146a5834f0005009600980cd1a16037c1a78024807f010401f40458026033406f404181fa004c0988090807f0b0c030403b82aa02ec085403982362c0a01bcb35017e2ce201acd59094500ce0ac802101a23242018c031004203446544031994202fc64e40238046008403a8b2880472c9c0658c86803f125c64d401580423242008c041023e079c04440098012003600a800d003e176c0658c53031a324a006c009002a00445a581050ba20334090801301522cbc24b8d011602007c2ed8d21001a04740e78b5709420bbc011401f801204cc0824011801200445a580bf16a5004605d80cb19950026008800901a203fa008c4710262003a004c033006e00c402280091976107c2c580fb013600d4000400980e604d400881370012001c679809307a60aa4192801e806f2b7c55983fb009900d660380fb01d6139407c4033817600c65a1800f005b04c40164011802214d2016c133019100a601480bf01a22f52014cbdd00422f62012c01d01520abc5ad83d3041a000a00ec0390166340c5ad83d31aa2000e252800319b6003c06680db002604840928001003a029c012800f07f60fe40da80f7002a04cc09880f1015e02b427d8947129e02f44354025803a029c030800f026617e200ec00f024a048406d8cdb003a00941fd81b509ca00a404a80ee8053033400080db121601c410b809e804b06f400781330212242c44f801b011e218a00eccdb19f20ff420381170212056c051890b011e13ec4a2401b8102020c01080bf01962bc402c8b7a801f003c00d8039003a33e403282ad01ae04bc05384a5024e04b406e801d0212059200ec00f0bae006e007801b015200f40a685d3008d006e007801b008e00742fa4023807e000200ec09d0036011c0668001001e028400983fb055a005c01d82a9025e009427083368037006c59580631a3233dc20c401b819a01bc000400f8036003c00e80a5078e00b200ec00f003a2e8c03a8af4803b006c2c4814a8037006c04c400f803a006c00e83c7004600a4196800f027e00c40bb8c48806304fc0118029065a003c0bb80e08053003c0b5808d0046107c20d813f03aa072c03f88cd091233140108cb6803b023400e80cd0132052c0548029013a030467b4029813211c40a5401d819a000404c814b083e00a401d84db003a0b02014c0990b16052a00dc0cd02760174007816b00f5003e007801b01a200a468c8c788053003c00d8075078e044200dc00f1a3231ca007c0230276052c09f80cd005231cc28a84211a8a10dc0af80db006603d40078049003500a60a580cd027e04ec011802118ea14542108d45086e057c06d803301ea003c040801b80362282011c06d01ca029c0b3802d0052008c0a3842f0062355c0a4403180da03940538167005a00a401181470042355c639402d974600845d3402981ca029c0b3802d00f200a2016cb7900422df2014c0e5014e059c09f8023019a00b40bb8d11006e313a011c0e5014e)) (q (ReplayFast.packedGroup 3 0x13940038009002a0562004c005000613940308041002e00c4014800709c6056c098812302660024010802f063a02ac05280a700262ea45bf887f009e01e4173804b0b5203143b480d30c71002600184e5000a018401880290082005c055800709ba04c46568cbf0206105c02980db014a029c5d28b7b05e201e401582bf0b6a16dc06185570e26078404b4007817e000c2728005024603440308159031e060c623819118e10016099800309ca0004002802d0bb6128c25281eb01520d6419481a3000e2c4405f8b14800f032c0a1400580fa1292000c133000a006400184e3000a040402180510162009c00084e50262) (ReplayFast.packedGroup 0 0x3c00184e50262000401a80050006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18045 : (runProg 6 (evenMask 217) (s18045,get4 s18045 0) p18045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h20 h27 h40 h44 h64 h72 h80 h88 h91 h100 h102 h103 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s18045 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4995 u27 27) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1348,(R Z6206 u44 44),Z1348,Z1348⟩,⟨(R u113 Z2554 113),Z7353,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3857⟩,⟨⟨Z255,(R (R Z5254 u27 27) u91 91),Z255,Z255⟩,⟨(R u64 Z1624 64),(R Z6474 u88 88),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2840,(R Z7634 u88 88),Z2840,Z2840⟩,Z4195⟩,⟨⟨(R u80 Z602 80),(R (R (R Z5671 u27 27) u91 91) u100 100),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u40 Z2042 40),Z6759,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R Z3205 u128 128),(R (R Z4510 u27 27) u91 91)⟩,⟨⟨(R u20 Z995 20),Z6010,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u109 Z2323 109),Z7004,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3496,Z4686⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5017 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1470 29),Z6280,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2605 113),Z7491,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4070⟩,⟨⟨(R u72 Z380 72),(R Z5455 u102 102),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1734,Z6520,Z1734,Z1734⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z7691,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,Z4250⟩,⟨⟨Z688,Z5737,Z688,Z688⟩,⟨(R Z2158 u44 44),Z6812,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u64 Z3272 64),Z4550⟩,⟨⟨(R u29 Z1044 29),Z6052,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2365 109),(R (R Z7111 u44 44) u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3613,Z4906⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5103 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1499 93),Z6388,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2748,(R Z7515 u44 44),Z2748,Z2748⟩,Z4107⟩,⟨⟨Z501,(R (R Z5542 u100 100) u102 102),Z501,Z501⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6576 u44 44),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u124 Z2984 124),(R Z7776 u44 44),(R u124 Z2984 124),(R u124 Z2984 124)⟩,Z4364⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5816 u102 102),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z2205,Z6842,Z2205,Z2205⟩,Z3333,(R Z4584 u100 100)⟩,⟨⟨(R Z1147 u88 88),Z6090,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u80 Z2474 80),Z7209,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3690,Z4935⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5163 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1533 93),Z6434,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2787,Z7555,Z2787,Z2787⟩,Z4148⟩,⟨⟨(R Z562 u91 91),(R Z5618 u102 102),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u45 Z1873 45),Z6658,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u124 Z3093 124),Z4462⟩,⟨⟨Z926,Z5966,Z926,Z926⟩,⟨(R u124 Z2274 124),Z6948,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3430,(R Z4643 u103 103)⟩,⟨⟨(R u20 Z1206 20),Z6146,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u113 Z2516 113),Z7307,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3793,(R Z4970 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5001 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1357,Z6218,Z1357,Z1357⟩,⟨(R u113 Z2558 113),Z7358,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3874⟩,⟨⟨(R u72 Z287 72),(R Z5284 u102 102),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6482 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u40 Z2850 40),(R (R Z7645 u44 44) u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩,(R Z4214 u100 100)⟩,⟨⟨Z607,(R (R (R Z5675 u27 27) u91 91) u102 102),Z607,Z607⟩,⟨(R u40 (R Z2056 u8 8) 40),Z6773,(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,Z3209,(R Z4520 u102 102)⟩,⟨⟨(R u20 Z999 20),Z6018,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2329,Z7082,Z2329,Z2329⟩,Z3506,Z4691⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5028 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1485 93),(R Z6354 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2615 113),Z7496,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4080⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z5473 u102 102) u103 103),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6542 u44 44),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2895 49),Z7699,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4318⟩,⟨⟨(R u80 Z708 80),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z2176,(R Z6820 u88 88),Z2176,Z2176⟩,(R u64 Z3279 64),(R (R Z4554 u100 100) u102 102)⟩,⟨⟨Z1108,Z6060,Z1108,Z1108⟩,⟨(R u45 Z2395 45),Z7139,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3632,(R Z4911 u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5118 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1503 29),(R Z6404 u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2755,(R Z7524 u44 44),Z2755,Z2755⟩,Z4116⟩,⟨⟨Z509,(R Z5559 u103 103),Z509,Z509⟩,⟨(R Z1817 u103 103),Z6584,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2997,(R Z7780 u44 44),Z2997,Z2997⟩,(R Z4388 u102 102)⟩,⟨⟨(R u80 Z822 80),Z5858,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R Z2212 u44 44),Z6850,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3359,(R Z4594 u102 102)⟩,⟨⟨Z1158,Z6106,Z1158,Z1158⟩,⟨(R u49 Z2492 49),(R Z7228 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3708,(R (R Z4954 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5174,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1555 29),Z6442,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2810,(R (R Z7571 u44 44) u88 88),Z2810,Z2810⟩,Z4162⟩,⟨⟨Z568,(R (R (R Z5654 u27 27) u91 91) u102 102),Z568,Z568⟩,⟨(R u40 Z1940 40),Z6666,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R (R u124 Z3101 124) u128 128),(R (R (R Z4475 u27 27) u91 91) u100 100)⟩,⟨⟨(R Z933 u84 84),Z5980,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2281,Z6953,Z2281,Z2281⟩,Z3451,Z4649⟩,⟨⟨(R u20 Z1219 20),Z6154,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u49 Z2523 49),Z7311,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3811,Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5005,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1424 20),Z6242,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u49 Z2578 49),Z7364,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3881⟩,⟨⟨Z320,(R Z5422 u102 102),Z320,Z320⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6496,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u64 (R u40 Z2857 40) 64),(R Z7654 u88 88),(R u64 (R u40 Z2857 40) 64),(R u64 (R u40 Z2857 40) 64)⟩,Z4226⟩,⟨⟨Z611,(R (R Z5694 u27 27) u91 91),Z611,Z611⟩,⟨(R u109 Z2115 109),Z6797,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3258 u128 128),Z4528⟩,⟨⟨(R u20 Z1003 20),Z6030,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u45 Z2337 45),Z7086,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3545,Z4702⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5040,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1489 93),Z6366,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2649 u60 60),(R Z7502 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,(R Z4084 u100 100)⟩,⟨⟨Z459,(R Z5479 u102 102),Z459,Z459⟩,⟨(R Z1763 u102 102),Z6550,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2952,Z7738,Z2952,Z2952⟩,(R Z4334 u102 102)⟩,⟨⟨(R Z748 u16 16),(R (R Z5762 u100 100) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2182,(R Z6825 u88 88),Z2182,Z2182⟩,Z3318,(R (R Z4560 u100 100) u103 103)⟩,⟨⟨Z1118,Z6068,Z1118,Z1118⟩,⟨(R u109 Z2411 109),Z7178,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3641,Z4919⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5131 u27 27) u91 91),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1508 29),Z6414,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2764,Z7533,Z2764,Z2764⟩,Z4122⟩,⟨⟨Z516,(R (R (R Z5588 u27 27) u91 91) u100 100),Z516,Z516⟩,⟨(R u40 Z1824 40),Z6592,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u124 Z3030 124),Z7833,(R u124 Z3030 124),(R u124 Z3030 124)⟩,Z4414⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5875,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2235,(R Z6864 u44 44),Z2235,Z2235⟩,Z3378,(R Z4608 u102 102)⟩,⟨⟨(R Z1195 u88 88),Z6120,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u49 Z2505 49),(R Z7241 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3733,(R Z4958 u103 103)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5213 u102 102),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u29 Z1569 29),(R Z6454 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2820,Z7588,Z2820,Z2820⟩,Z4170⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5661 u27 27) u91 91),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u40 Z1984 40),Z6725,(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z4486 u27 27) u91 91)⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z5990,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u45 Z2307 45),(R (R Z6975 u44 44) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3458,Z4660⟩,⟨⟨Z1307,Z6171,Z1307,Z1307⟩,⟨(R u49 Z2529 49),(R Z7325 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3818,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5011,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1436 u27 27) u60 60),Z6256,(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,⟨(R u49 Z2591 49),Z7368,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4055⟩,⟨⟨(R Z325 u8 8),(R (R (R Z5444 u27 27) u91 91) u100 100),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6510,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2867,(R (R Z7669 u44 44) u88 88),Z2867,Z2867⟩,Z4239⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5728 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z2145,(R Z6806 u88 88),Z2145,Z2145⟩,Z3263,Z4538⟩,⟨⟨(R u20 Z1007 20),Z6038,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u109 Z2358 109),Z7092,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3585,Z4720⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5061 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1494 93),Z6380,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2682 49),(R Z7509 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4093⟩,⟨⟨Z472,(R (R (R Z5522 u27 27) u91 91) u100 100),Z472,Z472⟩,⟨Z1787,Z6560,Z1787,Z1787⟩,⟨(R u124 Z2975 124),(R Z7751 u44 44),(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4348⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5775 u100 100),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z2186,Z6833,Z2186,Z2186⟩,Z3323,(R Z4566 u100 100)⟩,⟨⟨(R Z1142 u88 88),Z6082,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2433 u103 103),Z7204,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3649,Z4924⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5148 u100 100) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1528 93),Z6426,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2781 u102 102),(R Z7546 u44 44),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z4138⟩,⟨⟨(R Z536 u27 27),Z5601,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u40 Z1831 40),(R Z6634 u44 44),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u124 Z3086 124),(R Z4432 u100 100)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5956,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2240,Z6887,Z2240,Z2240⟩,Z3390,(R Z4627 u103 103)⟩,⟨⟨(R Z1199 u88 88),Z6130,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u113 Z2510 113),Z7251,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3756,Z4965⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5248 u27 27) u91 91) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1593 93),(R (R Z6466 u44 44) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2836 u103 103),(R Z7612 u44 44),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4183⟩,⟨⟨(R u80 Z597 80),(R (R (R Z5666 u27 27) u91 91) u100 100),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u40 Z2032 40),Z6754,(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4495 u27 27) u91 91)⟩,⟨⟨(R u20 Z991 20),(R Z6002 u44 44),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u109 Z2316 109),(R Z6994 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3465,Z4670⟩,⟨⟨Z1322,Z6190,Z1322,Z1322⟩,⟨(R u113 Z2550 113),(R (R Z7336 u44 44) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3830,(R (R Z4991 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4997 u27 27) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1354,Z6210,Z1354,Z1354⟩,⟨(R u113 Z2555 113),(R Z7355 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3861⟩,⟨⟨Z267,Z5264,Z267,Z267⟩,⟨(R Z1627 u16 16),(R Z6476 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u40 Z2843 40),(R (R Z7636 u44 44) u88 88),(R u40 Z2843 40),(R u40 Z2843 40)⟩,Z4202⟩,⟨⟨(R u80 Z603 80),(R (R (R (R Z5672 u27 27) u91 91) u102 102) u103 103),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u40 (R Z2053 u8 8) 40),Z6769,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,(R Z3206 u128 128),(R Z4514 u100 100)⟩,⟨⟨(R u20 Z996 20),Z6012,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u109 Z2324 109),(R Z7017 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3498,Z4687⟩⟩,⟨⟨⟨Z35,(R (R Z5021 u102 102) u103 103),Z35,Z35⟩,⟨(R u29 Z1477 29),Z6282,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2612 113),Z7492,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4074 u27 27) u91 91)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5464 u100 100) u102 102),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1735,Z6526,Z1735,Z1735⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z7692,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,Z4251⟩,⟨⟨(R Z694 u16 16),Z5739,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z2159 u44 44),Z6813,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u64 Z3273 64),Z4551⟩,⟨⟨(R u93 Z1070 93),(R Z6054 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2382,(R Z7130 u44 44),Z2382,Z2382⟩,Z3614,Z4907⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5107 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1500,Z6394,Z1500,Z1500⟩,⟨Z2749,Z7516,Z2749,Z2749⟩,Z4108⟩,⟨⟨Z506,(R (R Z5543 u100 100) u103 103),Z506,Z506⟩,⟨(R (R Z1813 u100 100) u103 103),Z6578,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u124 Z2985 124),(R Z7777 u44 44),(R u124 Z2985 124),(R u124 Z2985 124)⟩,Z4366⟩,⟨⟨(R u80 Z819 80),(R Z5819 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z2209,Z6843,Z2209,Z2209⟩,Z3351,(R Z4587 u100 100)⟩,⟨⟨Z1148,Z6092,Z1148,Z1148⟩,⟨(R (R Z2482 u104 104) u128 128),Z7216,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3691,Z4936⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5168 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1534 93),Z6436,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2795,(R Z7567 u88 88),Z2795,Z2795⟩,(R Z4152 u100 100)⟩,⟨⟨(R Z563 u91 91),(R Z5626 u103 103),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6660,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R u124 Z3094 124),Z4466⟩,⟨⟨(R Z930 u84 84),Z5974,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2275,Z6949,Z2275,Z2275⟩,Z3433,(R Z4644 u103 103)⟩,⟨⟨(R u20 Z1212 20),Z6148,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u113 Z2517 113),(R Z7308 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3794,(R Z4971 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5002 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1358,Z6220,Z1358,Z1358⟩,⟨Z2575,Z7359,Z2575,Z2575⟩,Z3875⟩,⟨⟨(R Z298 u102 102),Z5308,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6486 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u40 Z2852 40),(R Z7646 u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩,(R Z4216 u100 100)⟩,⟨⟨(R u80 Z608 80),(R (R (R Z5676 u27 27) u91 91) u102 102),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z2083,Z6793,Z2083,Z2083⟩,Z3211,(R Z4522 u103 103)⟩,⟨⟨(R u20 Z1000 20),Z6020,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u45 Z2334 45),(R Z7083 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3514,Z4692⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5034 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1486 93),(R Z6356 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2616 113),Z7498,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4081 u100 100)⟩,⟨⟨(R u1 Z408 1),(R Z5474 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6544 u44 44),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2921 113),(R Z7734 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4326⟩,⟨⟨(R u80 Z709 80),(R (R Z5754 u100 100) u102 102),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z2177,(R (R Z6822 u44 44) u88 88),Z2177,Z2177⟩,(R u64 Z3280 64),(R (R Z4556 u100 100) u102 102)⟩,⟨⟨Z1111,Z6062,Z1111,Z1111⟩,⟨(R u45 Z2397 45),(R Z7154 u44 44),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3633,(R Z4912 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5121,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1504 29),Z6406,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2757,Z7525,Z2757,Z2757⟩,Z4118⟩,⟨⟨Z511,(R Z5560 u103 103),Z511,Z511⟩,⟨(R u40 Z1819 40),Z6586,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2999,Z7782,Z2999,Z2999⟩,(R Z4390 u103 103)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5859,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z2223,Z6851,Z2223,Z2223⟩,Z3372,(R Z4595 u102 102)⟩,⟨⟨Z1167,Z6108,Z1167,Z1167⟩,⟨(R u49 Z2494 49),(R (R Z7231 u44 44) u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3710,Z4955⟩⟩,⟨⟨⟨Z141,Z5188,Z141,Z141⟩,⟨(R u29 Z1556 29),Z6444,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2815,(R Z7572 u88 88),Z2815,Z2815⟩,Z4163⟩,⟨⟨Z573,(R (R (R Z5655 u27 27) u91 91) u103 103),Z573,Z573⟩,⟨Z1943,Z6676,Z1943,Z1943⟩,(R (R u124 Z3103 124) u128 128),(R (R (R Z4479 u27 27) u91 91) u102 102)⟩,⟨⟨Z936,(R Z5982 u88 88),Z936,Z936⟩,⟨(R u124 Z2284 124),(R Z6959 u88 88),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3452,Z4650⟩,⟨⟨(R Z1225 u8 8),Z6156,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u49 Z2524 49),(R Z7313 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3813,(R Z4981 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5006,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1425,(R Z6246 u88 88),Z1425,Z1425⟩,⟨(R u49 Z2579 49),Z7365,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4050⟩,⟨⟨(R Z321 u8 8),(R Z5423 u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6498,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u64 Z2858 64),(R Z7655 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩,Z4227⟩,⟨⟨Z618,(R Z5719 u102 102),Z618,Z618⟩,⟨Z2133,(R Z6799 u44 44),Z2133,Z2133⟩,(R Z3259 u128 128),Z4529⟩,⟨⟨(R u20 Z1004 20),Z6032,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u45 Z2338 45),(R Z7088 u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3547,Z4706⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5041,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1490 93),Z6368,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2659 124),(R Z7503 u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩,(R Z4090 u103 103)⟩,⟨⟨Z460,(R Z5480 u102 102),Z460,Z460⟩,⟨Z1765,Z6552,Z1765,Z1765⟩,⟨Z2965,(R Z7748 u44 44),Z2965,Z2965⟩,(R Z4336 u102 102)⟩,⟨⟨(R u80 Z807 80),(R (R Z5764 u100 100) u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z2183,Z6829,Z2183,Z2183⟩,Z3319,(R Z4562 u100 100)⟩,⟨⟨Z1119,(R Z6074 u44 44),Z1119,Z1119⟩,⟨(R u109 Z2412 109),(R Z7181 u44 44),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3642,Z4920⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5132 u27 27) u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1509 29),Z6416,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2771,Z7534,Z2771,Z2771⟩,Z4123⟩,⟨⟨Z519,(R (R (R Z5589 u27 27) u91 91) u102 102),Z519,Z519⟩,⟨(R u40 Z1825 40),Z6596,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u124 Z3031 124),(R (R Z4422 u27 27) u91 91)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5919,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2236,Z6869,Z2236,Z2236⟩,Z3382,(R Z4616 u102 102)⟩,⟨⟨(R Z1196 u88 88),(R Z6122 u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u113 Z2506 113),Z7245,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3735,Z4959⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5224,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u93 Z1581 93),(R Z6456 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2822,(R Z7590 u44 44),Z2822,Z2822⟩,Z4175⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R (R (R Z5663 u27 27) u91 91) u100 100) u102 102),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u40 Z1987 40),(R Z6736 u88 88),(R u40 Z1987 40),(R u40 Z1987 40)⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z4487 u27 27) u91 91)⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z5992,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u45 Z2312 45),Z6982,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3460,Z4666⟩,⟨⟨Z1309,Z6182,Z1309,Z1309⟩,⟨(R u49 Z2530 49),(R Z7332 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3821,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5013 u100 100) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u124 Z1452 124),Z6258,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2602 113),(R Z7377 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4062⟩,⟨⟨(R u72 Z332 72),(R (R Z5447 u27 27) u91 91),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1712,Z6512,Z1712,Z1712⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7673 u88 88),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,Z4246⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5731 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z2154,Z6807,Z2154,Z2154⟩,(R u64 Z3266 64),Z4540⟩,⟨⟨(R u20 Z1008 20),Z6046,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u109 Z2359 109),Z7093,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3589,Z4730⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5090 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1495 93),Z6382,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2708 113),(R Z7510 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4094⟩,⟨⟨Z475,(R (R (R Z5524 u27 27) u91 91) u103 103),Z475,Z475⟩,⟨Z1788,Z6562,Z1788,Z1788⟩,⟨(R u124 Z2976 124),Z7754,(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4350⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R (R Z5792 u102 102) u103 103),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z2187,Z6834,Z2187,Z2187⟩,Z3325,(R Z4568 u100 100)⟩,⟨⟨(R Z1143 u88 88),Z6084,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2435,Z7205,Z2435,Z2435⟩,Z3651,(R (R Z4925 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5150 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1529 93),Z6428,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2782,(R Z7547 u44 44),Z2782,Z2782⟩,(R (R Z4142 u27 27) u91 91)⟩,⟨⟨(R Z559 u91 91),(R (R Z5608 u100 100) u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1834,(R Z6638 u44 44),Z1834,Z1834⟩,(R u124 Z3087 124),Z4442⟩,⟨⟨Z883,Z5958,Z883,Z883⟩,⟨Z2241,Z6918,Z2241,Z2241⟩,Z3413,(R Z4630 u103 103)⟩,⟨⟨(R u20 Z1202 20),Z6132,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u113 Z2511 113),(R Z7258 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3763,Z4966⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5249 u27 27) u91 91) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1594 93),(R (R Z6468 u44 44) u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2837 u103 103),(R Z7614 u44 44),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z4186⟩,⟨⟨Z599,(R (R (R Z5667 u27 27) u91 91) u100 100),Z599,Z599⟩,⟨(R u40 Z2033 40),Z6755,(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u64 Z3169 64),(R (R Z4496 u27 27) u91 91)⟩,⟨⟨(R u20 Z992 20),(R Z6004 u44 44),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u109 Z2317 109),Z6995,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3467,Z4671⟩,⟨⟨Z1323,Z6194,Z1323,Z1323⟩,⟨(R u113 Z2551 113),Z7343,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3848,(R (R (R Z4992 u27 27) u91 91) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4998 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1355,Z6212,Z1355,Z1355⟩,⟨(R u113 Z2556 113),Z7356,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3866⟩,⟨⟨(R Z270 u8 8),Z5266,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u80 Z1638 80),(R Z6478 u88 88),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2844,(R Z7637 u88 88),Z2844,Z2844⟩,(R (R Z4206 u27 27) u91 91)⟩,⟨⟨Z605,(R (R (R Z5673 u27 27) u91 91) u102 102),Z605,Z605⟩,⟨(R u40 (R Z2054 u8 8) 40),Z6770,(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,(R Z3207 u128 128),(R Z4516 u100 100)⟩,⟨⟨(R u20 Z997 20),Z6014,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u109 Z2326 109),Z7039,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3501,Z4688⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5022 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1483 29),Z6350,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2613 113),(R Z7494 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4075 u27 27) u91 91)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5465 u100 100) u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1736,Z6534,Z1736,Z1736⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z7695,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,Z4252⟩,⟨⟨(R Z695 u16 16),Z5741,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z2170,(R Z6818 u88 88),Z2170,Z2170⟩,(R u64 Z3274 64),Z4552⟩,⟨⟨Z1095,(R Z6056 u88 88),Z1095,Z1095⟩,⟨(R u45 Z2393 45),Z7131,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3615,(R (R Z4909 u27 27) u91 91)⟩⟩,⟨⟨⟨Z87,Z5116,Z87,Z87⟩,⟨(R u29 Z1501 29),Z6396,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2750,Z7519,Z2750,Z2750⟩,Z4114⟩,⟨⟨Z507,(R (R Z5551 u102 102) u103 103),Z507,Z507⟩,⟨(R (R Z1814 u100 100) u103 103),Z6580,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u124 Z2988 124),(R Z7778 u44 44),(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R (R Z4374 u27 27) u91 91)⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z5833 u103 103),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R Z2210 u44 44),Z6845,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3352,(R Z4588 u100 100)⟩,⟨⟨Z1154,Z6096,Z1154,Z1154⟩,⟨(R u49 Z2490 49),(R Z7220 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3696,Z4952⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5171 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1535 93),Z6438,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2797,(R Z7568 u88 88),Z2797,Z2797⟩,(R Z4155 u102 102)⟩,⟨⟨Z565,Z5632,Z565,Z565⟩,⟨(R u40 Z1936 40),Z6662,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u124 Z3098 124),(R (R Z4470 u27 27) u91 91)⟩,⟨⟨(R Z931 u84 84),Z5976,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u124 Z2278 124),Z6950,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3434,(R Z4647 u103 103)⟩,⟨⟨(R u20 Z1214 20),Z6150,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u113 Z2519 113),Z7309,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3799,Z4975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5003 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1359,Z6222,Z1359,Z1359⟩,⟨(R u49 Z2576 49),Z7360,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3879⟩,⟨⟨Z300,Z5309,Z300,Z300⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6488 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u64 (R u40 Z2854 40) 64),(R Z7648 u88 88),(R u64 (R u40 Z2854 40) 64),(R u64 (R u40 Z2854 40) 64)⟩,(R Z4218 u102 102)⟩,⟨⟨(R u80 Z609 80),(R (R (R Z5682 u27 27) u91 91) u103 103),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u45 Z2084 45),(R Z6794 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u64 Z3216 64),(R Z4524 u103 103)⟩,⟨⟨(R u20 Z1001 20),Z6022,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u45 Z2335 45),Z7084,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3531,Z4694⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5035 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1487 93),Z6358,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2617 113),Z7499,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4082 u100 100)⟩,⟨⟨(R u65 Z434 65),(R Z5475 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6546,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2942,Z7735,Z2942,Z2942⟩,(R Z4330 u100 100)⟩,⟨⟨Z724,(R (R Z5757 u100 100) u102 102),Z724,Z724⟩,⟨Z2179,(R Z6823 u88 88),Z2179,Z2179⟩,(R u64 Z3284 64),(R (R Z4558 u100 100) u103 103)⟩,⟨⟨Z1114,Z6064,Z1114,Z1114⟩,⟨(R u45 Z2398 45),Z7175,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3635,(R Z4913 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5128 u27 27) u91 91) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1505 29),Z6410,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2760,Z7528,Z2760,Z2760⟩,Z4119⟩,⟨⟨Z512,(R Z5562 u103 103),Z512,Z512⟩,⟨Z1821,Z6588,Z1821,Z1821⟩,⟨(R (R Z3023 u27 27) u60 60),Z7784,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩,(R Z4392 u103 103)⟩,⟨⟨(R u80 Z826 80),Z5862,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z2224,Z6853,Z2224,Z2224⟩,Z3373,(R Z4599 u102 102)⟩,⟨⟨Z1172,Z6114,Z1172,Z1172⟩,⟨(R u49 Z2498 49),(R Z7235 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3718,(R Z4956 u100 100)⟩⟩,⟨⟨⟨(R u20 Z149 20),Z5208,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u29 Z1557 29),(R Z6450 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2817,Z7578,Z2817,Z2817⟩,Z4166⟩,⟨⟨Z579,(R (R Z5656 u27 27) u91 91),Z579,Z579⟩,⟨Z1949,Z6690,Z1949,Z1949⟩,(R (R u124 Z3104 124) u128 128),(R (R (R Z4482 u27 27) u91 91) u103 103)⟩,⟨⟨(R Z962 u27 27),(R Z5984 u88 88),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u124 Z2287 124),(R Z6971 u88 88),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3454,Z4651⟩,⟨⟨(R Z1278 u27 27),Z6164,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u49 Z2525 49),Z7314,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3816,(R Z4982 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5008,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1427 20),Z6250,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u49 Z2587 49),Z7366,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4051⟩,⟨⟨(R Z322 u8 8),(R Z5434 u102 102),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6500,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u40 Z2859 40),(R (R Z7667 u44 44) u88 88),(R u40 Z2859 40),(R u40 Z2859 40)⟩,Z4231⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5723 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z2136,Z6800,Z2136,Z2136⟩,(R Z3260 u128 128),Z4530⟩,⟨⟨(R u20 Z1005 20),Z6034,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u45 Z2339 45),Z7089,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3551,Z4714⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5045,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1491 93),(R Z6374 u44 44),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2665 124),(R (R Z7505 u44 44) u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩,(R Z4091 u103 103)⟩,⟨⟨Z466,(R Z5482 u103 103),Z466,Z466⟩,⟨Z1770,Z6554,Z1770,Z1770⟩,⟨(R Z2970 u60 60),(R Z7749 u44 44),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4343⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z5767 u100 100) u103 103),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z2184,Z6830,Z2184,Z2184⟩,Z3320,(R Z4564 u100 100)⟩,⟨⟨Z1121,Z6078,Z1121,Z1121⟩,⟨(R u109 Z2420 109),Z7202,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3644,Z4922⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5141,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1510 29),(R Z6422 u44 44),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2773,Z7535,Z2773,Z2773⟩,Z4130⟩,⟨⟨Z525,(R (R Z5592 u27 27) u91 91),Z525,Z525⟩,⟨Z1828,(R Z6630 u44 44),Z1828,Z1828⟩,(R u124 Z3080 124),Z4426⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5939,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2238,Z6871,Z2238,Z2238⟩,Z3384,(R Z4620 u102 102)⟩,⟨⟨(R Z1197 u88 88),(R Z6124 u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u113 Z2507 113),Z7248,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3739,Z4960⟩⟩,⟨⟨⟨(R u72 Z178 72),Z5234,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u93 Z1582 93),(R Z6458 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2828,(R Z7598 u44 44),Z2828,Z2828⟩,Z4176⟩,⟨⟨(R u80 Z592 80),(R (R (R (R Z5664 u27 27) u91 91) u100 100) u103 103),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1996,(R Z6741 u44 44),Z1996,Z1996⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4490 u27 27) u91 91)⟩,⟨⟨(R Z988 u91 91),Z5994,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u109 Z2313 109),Z6983,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3462,Z4667⟩,⟨⟨Z1310,Z6184,Z1310,Z1310⟩,⟨(R u49 Z2532 49),(R Z7333 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3823,Z4987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5014 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u124 Z1455 124),Z6270,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2603 113),(R Z7489 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4063⟩,⟨⟨(R u72 Z334 72),(R (R Z5448 u27 27) u91 91),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1723,Z6514,Z1723,Z1723⟩,⟨(R (R Z2888 u88 88) u128 128),Z7688,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,Z4247⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5732,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z2156,Z6808,Z2156,Z2156⟩,(R u64 Z3267 64),Z4546⟩,⟨⟨(R u20 Z1009 20),Z6048,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z2361 109),(R Z7095 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3594,Z4732⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5093 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1496 93),Z6384,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2731,Z7512,Z2731,Z2731⟩,Z4095⟩,⟨⟨Z478,(R (R Z5525 u27 27) u91 91),Z478,Z478⟩,⟨Z1789,Z6564,Z1789,Z1789⟩,⟨Z2979,Z7756,Z2979,Z2979⟩,Z4356⟩,⟨⟨(R u80 Z816 80),(R Z5800 u102 102),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z2188,Z6839,Z2188,Z2188⟩,Z3326,(R Z4582 u100 100)⟩,⟨⟨(R Z1144 u88 88),Z6086,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u64 (R u40 Z2443 40) 64),Z7206,(R u64 (R u40 Z2443 40) 64),(R u64 (R u40 Z2443 40) 64)⟩,Z3675,Z4926⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5158 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1530 93),Z6430,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2783 u102 102),(R Z7549 u44 44),(R Z2783 u102 102),(R Z2783 u102 102)⟩,(R (R Z4143 u27 27) u91 91)⟩,⟨⟨Z560,(R (R Z5609 u100 100) u103 103),Z560,Z560⟩,⟨(R u40 Z1837 40),Z6654,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u124 Z3088 124),Z4446⟩,⟨⟨(R u20 Z894 20),Z5960,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z2269,Z6946,Z2269,Z2269⟩,Z3417,(R Z4636 u103 103)⟩,⟨⟨Z1203,Z6134,Z1203,Z1203⟩,⟨(R u113 Z2513 113),Z7259,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3765,(R (R Z4967 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5250 u27 27) u91 91) u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1595 93),(R Z6470 u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2838 u103 103),(R Z7616 u44 44),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4187⟩,⟨⟨Z600,(R (R (R Z5668 u27 27) u91 91) u100 100),Z600,Z600⟩,⟨(R u40 Z2035 40),(R Z6757 u44 44),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z3183,(R (R Z4498 u27 27) u91 91)⟩,⟨⟨(R u20 Z993 20),Z6006,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u109 Z2318 109),(R Z7002 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3491,Z4672⟩,⟨⟨Z1327,Z6198,Z1327,Z1327⟩,⟨(R u113 Z2552 113),Z7344,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3850,(R (R (R Z4993 u27 27) u91 91) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5000 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1356,Z6216,Z1356,Z1356⟩,⟨(R u113 Z2557 113),Z7357,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3868⟩,⟨⟨(R Z273 u8 8),Z5267,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u80 Z1644 80),(R Z6480 u88 88),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u40 Z2846 40),(R Z7643 u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩,Z4210⟩,⟨⟨Z606,(R (R (R Z5674 u27 27) u91 91) u102 102),Z606,Z606⟩,⟨(R u40 (R Z2055 u8 8) 40),(R Z6772 u44 44),(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,(R Z3208 u128 128),(R Z4518 u102 102)⟩,⟨⟨(R u20 Z998 20),Z6016,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u109 Z2328 109),Z7054,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3505,Z4690⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5027 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1484 93),Z6352,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2614 113),Z7495,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4078⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5467 u100 100),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1737,Z6536,Z1737,Z1737⟩,⟨Z2893,(R Z7698 u44 44),Z2893,Z2893⟩,Z4314⟩,⟨⟨Z696,Z5742,Z696,Z696⟩,⟨Z2171,(R Z6819 u88 88),Z2171,Z2171⟩,(R u64 Z3278 64),(R (R Z4553 u100 100) u102 102)⟩,⟨⟨Z1107,Z6058,Z1107,Z1107⟩,⟨(R u45 Z2394 45),(R Z7138 u44 44),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3620,Z4910⟩⟩,⟨⟨⟨Z88,(R Z5117 u100 100),Z88,Z88⟩,⟨(R u29 Z1502 29),(R Z6402 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2754,Z7522,Z2754,Z2754⟩,Z4115⟩,⟨⟨Z508,(R Z5555 u102 102),Z508,Z508⟩,⟨(R Z1815 u100 100),Z6582,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2990,(R Z7779 u44 44),Z2990,Z2990⟩,Z4378⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5848,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R Z2211 u44 44),(R Z6849 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3353,(R (R Z4592 u102 102) u103 103)⟩,⟨⟨Z1155,Z6102,Z1155,Z1155⟩,⟨(R u49 Z2491 49),(R Z7227 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3707,Z4953⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5172,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1536 93),Z6440,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2807,(R Z7569 u88 88),Z2807,Z2807⟩,(R Z4160 u103 103)⟩,⟨⟨Z567,(R (R (R Z5653 u27 27) u91 91) u100 100),Z567,Z567⟩,⟨(R u40 Z1937 40),Z6664,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R (R u124 Z3099 124) u128 128),(R (R Z4471 u27 27) u91 91)⟩,⟨⟨(R Z932 u84 84),Z5978,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u124 Z2280 124),(R Z6952 u44 44),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3437,(R Z4648 u103 103)⟩,⟨⟨Z1216,Z6152,Z1216,Z1216⟩,⟨(R u113 Z2521 113),Z7310,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3810,(R (R Z4979 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5004 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1413,Z6238,Z1413,Z1413⟩,⟨(R u49 Z2577 49),(R Z7363 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3880⟩,⟨⟨Z314,Z5312,Z314,Z314⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6494,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u40 Z2856 40),(R (R Z7653 u44 44) u88 88),(R u40 Z2856 40),(R u40 Z2856 40)⟩,(R Z4219 u102 102)⟩,⟨⟨(R u80 Z610 80),(R (R Z5687 u27 27) u91 91),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u109 Z2110 109),Z6795,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3237,Z4526⟩,⟨⟨(R u20 Z1002 20),Z6024,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u45 Z2336 45),Z7085,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3542,Z4696⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5038,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1488 93),Z6362,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2628,(R Z7501 u88 88),Z2628,Z2628⟩,(R Z4083 u100 100)⟩,⟨⟨(R u65 Z441 65),(R Z5477 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1762 u100 100),Z6548,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2946,Z7736,Z2946,Z2946⟩,(R Z4333 u102 102)⟩,⟨⟨(R Z747 u16 16),(R (R Z5760 u100 100) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2180,(R Z6824 u88 88),Z2180,Z2180⟩,Z3317,(R (R Z4559 u100 100) u103 103)⟩,⟨⟨Z1116,Z6066,Z1116,Z1116⟩,⟨(R u109 Z2409 109),Z7177,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3639,Z4917⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5129 u27 27) u91 91) u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1506 29),Z6412,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2762,(R Z7532 u44 44),Z2762,Z2762⟩,Z4120⟩,⟨⟨Z513,(R (R Z5587 u27 27) u91 91),Z513,Z513⟩,⟨Z1822,Z6590,Z1822,Z1822⟩,⟨(R u124 Z3026 124),(R Z7821 u44 44),(R u124 Z3026 124),(R u124 Z3026 124)⟩,Z4402⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5871,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2225,(R Z6863 u44 44),Z2225,Z2225⟩,Z3375,(R Z4602 u102 102)⟩,⟨⟨Z1193,Z6118,Z1193,Z1193⟩,⟨(R u49 Z2499 49),Z7238,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3719,(R Z4957 u102 102)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5211,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u29 Z1567 29),(R Z6452 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2818,Z7582,Z2818,Z2818⟩,Z4167⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5657 u27 27) u91 91),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u40 Z1983 40),(R Z6719 u88 88),(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R u45 (R u29 Z3115 29) 45),(R (R (R Z4483 u27 27) u91 91) u103 103)⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z5986,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R Z2290 u100 100),(R Z6973 u88 88),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3455,Z4659⟩,⟨⟨(R u93 Z1287 93),Z6170,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u49 Z2528 49),Z7321,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3817,(R Z4983 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5010,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1430 20),Z6254,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u49 Z2589 49),Z7367,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4054⟩,⟨⟨(R Z323 u8 8),Z5436,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6506 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u64 (R u40 Z2860 40) 64),(R (R Z7668 u44 44) u88 88),(R u64 (R u40 Z2860 40) 64),(R u64 (R u40 Z2860 40) 64)⟩,Z4234⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5724 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z2144,Z6801,Z2144,Z2144⟩,(R Z3261 u128 128),Z4534⟩,⟨⟨(R u20 Z1006 20),Z6036,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u109 Z2356 109),Z7091,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3553,Z4716⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5056,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1492 93),Z6378,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z7506 u88 88),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,(R Z4092 u103 103)⟩,⟨⟨Z471,(R Z5487 u103 103),Z471,Z471⟩,⟨Z1786,Z6556,Z1786,Z1786⟩,⟨(R u124 Z2973 124),(R Z7750 u44 44),(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4347⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5768 u100 100),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z2185,(R Z6832 u44 44),Z2185,Z2185⟩,Z3321,(R Z4565 u100 100)⟩,⟨⟨Z1140,Z6080,Z1140,Z1140⟩,⟨(R u109 Z2424 109),(R Z7203 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3645,Z4923⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5142,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1527 93),(R Z6424 u44 44),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2775,Z7536,Z2775,Z2775⟩,Z4131⟩,⟨⟨(R Z533 u27 27),(R (R Z5594 u27 27) u91 91),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u40 Z1830 40),(R Z6632 u44 44),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u124 Z3081 124),(R Z4430 u100 100)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5954,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2239,Z6874,Z2239,Z2239⟩,Z3385,(R Z4624 u103 103)⟩,⟨⟨(R Z1198 u88 88),Z6126,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u113 Z2509 113),(R Z7250 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3741,Z4964⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5247 u27 27) u91 91),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u93 Z1583 93),(R Z6460 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2834 u103 103),Z7599,(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4182⟩,⟨⟨(R u80 Z596 80),(R (R (R Z5665 u27 27) u91 91) u100 100),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u40 Z2031 40),Z6751,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4494 u27 27) u91 91)⟩,⟨⟨(R u20 Z990 20),Z5996,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u109 Z2314 109),Z6987,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3463,Z4668⟩,⟨⟨Z1321,(R Z6186 u88 88),Z1321,Z1321⟩,⟨(R u113 Z2549 113),(R Z7334 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3824,Z4990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5015 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1460 u84 84) u91 91),Z6278,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u113 Z2604 113),Z7490,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4069⟩,⟨⟨(R Z352 u103 103),(R (R Z5450 u27 27) u91 91),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1733,Z6518,Z1733,Z1733⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7690 u44 44),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,Z4248⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5734,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z2157 u44 44),(R Z6811 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u64 Z3268 64),Z4548⟩,⟨⟨(R u20 Z1013 20),Z6050,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u109 Z2362 109),(R Z7100 u44 44),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3595,Z4904⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5098,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1497 93),Z6386,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2734,Z7513,Z2734,Z2734⟩,Z4099⟩,⟨⟨Z483,(R (R Z5526 u27 27) u91 91),Z483,Z483⟩,⟨Z1791,(R Z6574 u44 44),Z1791,Z1791⟩,⟨(R u124 Z2983 124),Z7757,(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4362⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5801 u102 102),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z2189,(R Z6841 u44 44),Z2189,Z2189⟩,Z3328,(R Z4583 u100 100)⟩,⟨⟨(R Z1145 u88 88),Z6088,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u80 Z2468 80),(R Z7208 u44 44),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3689,(R Z4928 u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5161 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1531 93),Z6432,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2785 u102 102),(R Z7550 u44 44),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z4146⟩,⟨⟨(R Z561 u91 91),(R Z5610 u100 100),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1871,Z6656,Z1871,Z1871⟩,(R u124 Z3092 124),Z4450⟩,⟨⟨Z908,Z5962,Z908,Z908⟩,⟨(R u124 Z2271 124),(R Z6947 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3422,(R Z4642 u103 103)⟩,⟨⟨Z1205,Z6136,Z1205,Z1205⟩,⟨(R u113 Z2514 113),(R Z7272 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3767,Z4968⟩⟩,⟨⟨⟨Z247,(R (R Z5251 u27 27) u91 91),Z247,Z247⟩,⟨Z1606,(R Z6472 u88 88),Z1606,Z1606⟩,⟨(R Z2839 u103 103),(R Z7633 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4188⟩,⟨⟨Z601,(R (R (R Z5670 u27 27) u91 91) u100 100),Z601,Z601⟩,⟨(R u40 Z2041 40),Z6758,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3202,(R (R Z4506 u27 27) u91 91)⟩,⟨⟨(R u20 Z994 20),Z6008,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u109 Z2321 109),Z7003,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3495,Z4679⟩,⟨⟨Z1347,Z6200,Z1347,Z1347⟩,⟨(R u113 Z2553 113),(R Z7346 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3854,(R (R (R Z4994 u27 27) u91 91) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18045 ok18045)
