import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s24617 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918821190502998046) (lf 57349) (lf 57349)) (node (lf 11611185285) (lf 9371756731943835041836) (lf 11611185285) (lf 11611185285)) (node (lf 565315) (lf 138000520904752) (lf 565315) (lf 565315)) (lf 13798700558169410289718)) (node (node (lf 40133315338247) (lf 13087719478) (lf 40133315338247) (lf 40133315338247)) (node (lf 103915728511141) (lf 139650057355316) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978771065159878) (lf 7674728314962298044424) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 3162383)) (node (node (lf 87420906365063) (lf 7527055287578597376016) (lf 87420906365063) (lf 87420906365063)) (node (lf 92487031301390908245950482) (lf 738675560167014408) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 876611) (lf 130853024677926) (lf 876611) (lf 876611)) (lf 3440961)) (node (node (lf 810733704834072708) (lf 112160655638556) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564827) (lf 882790749182656534) (lf 1564827) (lf 1564827)) (node (lf 197919140266056) (lf 140749299974192) (lf 197919140266056) (lf 197919140266056)) (lf 3482023))) (node (node (node (lf 1335435) (lf 810742495423397932) (lf 1335435) (lf 1335435)) (node (lf 12282355879) (lf 112161729380396) (lf 12282355879) (lf 12282355879)) (node (lf 1026932878448541828) (lf 138005219033144) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2105589)) (node (node (lf 1155085) (lf 112155823800387) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 12214599734) (lf 61026184060967) (lf 61026184060967)) (node (lf 133055068520594) (lf 90169483231246) (lf 133055068520594) (lf 133055068520594)) (lf 3522845)) (node (node (lf 26939175854093) (lf 864770299735310352) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864341) (lf 698139315498287116) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929278100447367282850) (lf 15972810808) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244363)) (node (node (lf 10134659209) (lf 9371720695450234617886) (lf 10134659209) (lf 10134659209)) (node (lf 499765) (lf 13153894427) (lf 499765) (lf 499765)) (node (lf 59930162339885) (lf 8560226107782356140102) (lf 59930162339885) (lf 59930162339885)) (lf 3506557))) (node (node (node (lf 9463472261) (lf 864786796906020910) (lf 9463472261) (lf 9463472261)) (node (lf 15637717129) (lf 100067235512366) (lf 15637717129) (lf 15637717129)) (node (lf 7181279307) (lf 1071965573368102982) (lf 7181279307) (lf 7181279307)) (lf 140204310388927)) (node (node (lf 95117487743115) (lf 139646433132611) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971431) (lf 1144019866924793920) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810635) (lf 135249863294996) (lf 1810635) (lf 1810635)) (lf 3260711)) (node (node (lf 114908697059465) (lf 7084261378811794538524) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508519) (lf 1098963530625744908) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443613413) (lf 17181491270) (lf 16443613413) (lf 16443613413)) (lf 3359067)) (node (node (lf 1279055281468424204) (lf 819742000042917918) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4228309023) (lf 16846340214) (lf 4228309023) (lf 4228309023)) (lf 140203773485231) (lf 864780748316999696))) (node (node (node (lf 2617368583) (lf 98961684193332) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 1144009971320143918) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 140754334580840) (lf 130306155323589) (lf 130306155323589)) (lf 3318163)) (node (node (lf 7526974222789667537028) (lf 85771570872336) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702701) (lf 786516) (lf 11879702701) (lf 11879702701)) (node (lf 6510338079) (lf 1153018271696814102) (lf 6510338079) (lf 6510338079)) (lf 3277107)) (node (node (lf 12013723795) (lf 9371729701549977747484) (lf 12013723795) (lf 12013723795)) (node (lf 171527639580724) (lf 1071941932995690510) (lf 171527639580724) (lf 171527639580724)) (node (lf 6912794663) (lf 1153018272636338212) (lf 6912794663) (lf 6912794663)) (lf 3211625)) (node (node (lf 8191210140077751713934) (lf 10603905054) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 1130500274633703462) (lf 1581121) (lf 1581121)) (lf 7852679221) (lf 107212853395484)))) (node (node (node (node (lf 548871) (lf 86867190243358) (lf 548871) (lf 548871)) (node (lf 15369281669) (lf 819749696624312364) (lf 15369281669) (lf 15369281669)) (node (lf 1614019) (lf 1044931880975925296) (lf 1614019) (lf 1614019)) (lf 17114783927)) (node (node (lf 1188989885118226438) (lf 105564055797824) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 130304007577741) (lf 864791190456238134) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978771065127054) (lf 90169349013516) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 3408145)) (node (node (lf 10671497359) (lf 9371729694952907980816) (lf 10671497359) (lf 10671497359)) (node (lf 12282388627) (lf 882790748243132424) (lf 12282388627) (lf 12282388627)) (node (lf 1925349) (lf 11811618864) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 47830836371463) (lf 1144000075715477532) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056371) (lf 1044920335768289302) (lf 2056371) (lf 2056371)) (node (lf 7449976939) (lf 1153051258790969392) (lf 7449976939) (lf 7449976939)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 94568939323436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 94564443144236) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821732469624815622) (lf 1044942876092203076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056435)) (node (node (lf 15944059559941) (lf 13690830883) (lf 15944059559941) (lf 15944059559941)) (node (lf 61026049810447) (lf 12885491776) (lf 61026049810447) (lf 61026049810447)) (node (lf 1531270608053633044) (lf 127552879132686) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3473695)) (node (node (lf 44533509398543) (lf 79170609152016) (lf 44533509398543) (lf 44533509398543)) (node (lf 846776247694688404) (lf 738675560435449868) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7047258181) (lf 108864805060676) (lf 7047258181) (lf 7047258181)) (lf 3457357)) (node (node (lf 10067542152) (lf 783713203023888414) (lf 10067542152) (lf 10067542152)) (node (lf 12953559221) (lf 16845946950) (lf 12953559221) (lf 12953559221)) (node (lf 130307497500845) (lf 1153035867104346182) (lf 130307497500845) (lf 130307497500845)) (lf 3408255))) (node (node (node (lf 10000375941) (lf 95668451065902) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881714614408) (lf 864786792409727022) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663115) (lf 1044949473161969744) (lf 1663115) (lf 1663115)) (lf 9445881521099197104318)) (node (node (lf 112711552835723) (lf 1597526) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 13690830920) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 2056415) (lf 1153018271562596372) (lf 2056415) (lf 2056415)) (lf 3375405)) (node (node (lf 792713258540826760) (lf 6641602571436743295004) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 65424633159703) (lf 10403037198) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443547813) (lf 129757942218856) (lf 16443547813) (lf 16443547813)) (lf 3375457)) (node (node (lf 990895282651873428) (lf 864777995645616158) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341855) (lf 747687708499165220) (lf 8523341855) (lf 8523341855)) (lf 17114718383) (lf 89619862126608))) (node (node (node (lf 4765048839) (lf 12080930868) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964965) (lf 100067638165556) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 7305586267904576503816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3482023)) (node (node (lf 7527046286980976582788) (lf 7084261372214724771856) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702673) (lf 139646433230934) (lf 11879702673) (lf 11879702673)) (node (lf 2089183) (lf 108862657576996) (lf 2089183) (lf 2089183)) (lf 3178809)) (node (node (lf 29139004465171) (lf 819740899725983772) (lf 29139004465171) (lf 29139004465171)) (node (lf 516147) (lf 1130494775867523092) (lf 516147) (lf 516147)) (node (lf 15638257831) (lf 1153018272770555942) (lf 15638257831) (lf 15638257831)) (lf 3342697)) (node (node (lf 352291) (lf 139648580960286) (lf 352291) (lf 352291)) (node (lf 1441187619047702576) (lf 891803996086911014) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7852433461) (lf 1144021518205829148)))) (node (node (node (node (lf 1138821) (lf 10940039198) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 864785692898099244) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 107762541953080) (lf 1613893) (lf 1613893)) (lf 1144050111280365750)) (node (node (lf 9731907717) (lf 12885450816) (lf 9731907717) (lf 9731907717)) (node (lf 8707655931444491223180) (lf 918834385179476022) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395921) (lf 107761535320076) (lf 53331750395921) (lf 53331750395921)) (lf 3211543)) (node (node (lf 11745222795) (lf 9371756716550672252944) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579237) (lf 936833943771676680) (lf 31339638579237) (lf 31339638579237)) (node (lf 1990887) (lf 129754184122416) (lf 1990887) (lf 1990887)) (lf 3260741)) (node (node (lf 10671546515) (lf 10469769244) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150015983770) (lf 11007123492) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906726091) (lf 1044949469739221048) (lf 15906726091) (lf 15906726091)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 94563637682220) (lf 2483101701) (lf 2483101701)) (node (lf 11879637157) (lf 1144008871808598060) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 1071964473856475204) (lf 40136939708425) (lf 40136939708425)) (lf 25502253116)) (node (node (lf 42334217707533) (lf 1144026468625399884) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169894) (lf 112163071557696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12618104422856248672326) (lf 135249460641806) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195173)) (node (node (lf 44533509398537) (lf 9371864802941729341456) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002857884217955877012) (lf 85221546852364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7315693605) (lf 135253084520516) (lf 7315693605) (lf 7315693605)) (lf 3375445)) (node (node (lf 1286299) (lf 810734800117071902) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 16846225512) (lf 12685058205) (lf 12685058205)) (node (lf 130307833036972) (lf 9003074071839315427408) (lf 130307833036972) (lf 130307833036972)) (lf 3539327))) (node (node (node (lf 13221666949) (lf 11678277678) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 918829987938271278) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 1062977065811017832) (lf 59928820162629) (lf 59928820162629)) (lf 3162371)) (node (node (lf 95118293082253) (lf 786499) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715618958) (lf 13690896460) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 2056395) (lf 108861718052886) (lf 2056395) (lf 2056395)) (lf 3359023)) (node (node (lf 936845489248256136) (lf 774704903586414620) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 135801968418967) (lf 1130494775464869902) (lf 135801968418967) (lf 135801968418967)) (node (lf 7986815079) (lf 135255768875116) (lf 7986815079) (lf 7986815079)) (lf 3514795)) (node (node (lf 10551816850382935736334) (lf 10603790366) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114341567) (lf 891802896575283236) (lf 17114341567) (lf 17114341567)) (lf 7986896947) (lf 13087408144))) (node (node (node (lf 10134610055) (lf 107214598111286) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 105565196386356) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854107422429315212) (lf 108860778528776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3211529)) (node (node (lf 25840603766799) (lf 6420241635954756255760) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751766673) (lf 698134917183275016) (lf 106114751766673) (lf 106114751766673)) (node (lf 193520556818512) (lf 135250937036836) (lf 193520556818512) (lf 193520556818512)) (lf 3359035)) (node (node (lf 10182981059645083369476) (lf 7527136358968959959068) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11584834534455200006170) (lf 936833944576983060) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 16577781959) (lf 7674728331454972461094) (lf 16577781959) (lf 16577781959)) (lf 3309933)) (node (node (lf 1400995) (lf 783720898799976492) (lf 1400995) (lf 1400995)) (node (lf 141300197728433) (lf 1044926383417786406) (lf 141300197728433) (lf 141300197728433)) (lf 134706416615604) (lf 783715955963707422)))) (node (node (node (node (lf 1138823) (lf 783720904101576748) (lf 1138823) (lf 1138823)) (node (lf 10847144912193109418018) (lf 94563637723180) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115941660810297348) (lf 114359611818040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 17249001705)) (node (node (lf 1006739467) (lf 1335368) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 100062001266742) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 135249326424076) (lf 14027432081) (lf 14027432081)) (lf 3391773)) (node (node (lf 11745353871) (lf 819734302656217104) (lf 11745353871) (lf 11745353871)) (node (lf 64324987412517) (lf 1071941932593037320) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925315) (lf 13153894456) (lf 1925315) (lf 1925315)) (lf 3211591)) (node (node (lf 12282159239) (lf 7084324430306089467934) (lf 12282159239) (lf 12282159239)) (node (lf 4362575901) (lf 11812429872) (lf 4362575901) (lf 4362575901)) (node (lf 7315742765) (lf 8707800059272789360708) (lf 7315742765) (lf 7315742765)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 1144021519279570988) (lf 4630618117) (lf 4630618117)) (node (lf 15637815463) (lf 819750794525327406) (lf 15637815463) (lf 15637815463)) (node (lf 57729796874309) (lf 936857584546742342) (lf 57729796874309) (lf 57729796874309)) (lf 1720444884026638398)) (node (node (lf 42334217805837) (lf 13087014996) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 12885590080) (lf 97318524477583) (lf 97318524477583)) (node (lf 680011) (lf 107762072190996) (lf 680011) (lf 680011)) (lf 3326245)) (node (node (lf 79724190736521) (lf 9664462864) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796951) (lf 1044920335097200652) (lf 31339772796951) (lf 31339772796951)) (node (lf 15906709733) (lf 129755660517446) (lf 15906709733) (lf 15906709733)) (lf 3359063)) (node (node (lf 1286173) (lf 7084369466302363254814) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 16846274670) (lf 4362592303) (lf 4362592303)) (lf 69826438324271) (lf 774708755769425936))) (node (node (node (lf 1543577607) (lf 864790095440904244) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 11677630510) (lf 11611234443) (lf 11611234443)) (node (lf 12248998395249496195084) (lf 1099005862830047336) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3227907)) (node (node (lf 112710479093893) (lf 17047249022) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941189365777) (lf 1144026463994642508) (lf 26941189365777) (lf 26941189365777)) (node (lf 14832730268) (lf 7305658333195195957270) (lf 14832730268) (lf 14832730268)) (lf 3211569)) (node (node (lf 3422740499) (lf 783712102706954268) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974220161174) (lf 936833944174329870) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7449927751) (lf 135256305746036) (lf 7449927751) (lf 7449927751)) (lf 3228003)) (node (node (lf 855771350710796430) (lf 9371864810638310735902) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 1071946881670430756) (lf 12819226783) (lf 12819226783)) (lf 16577880243) (lf 819744752848519196))) (node (node (node (lf 13355901063) (lf 100066497658934) (lf 13355901063) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 12080283700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845521) (lf 747672308692598792) (lf 16040845521) (lf 16040845521)) (lf 3326217)) (node (node (lf 9961448974183116652550) (lf 774698306382430224) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 698139315229851656) (lf 3691421747) (lf 3691421747)) (node (lf 843877) (lf 107763280150566) (lf 843877) (lf 843877)) (lf 3522875)) (node (node (lf 10537312389) (lf 105563585773596) (lf 10537312389) (lf 10537312389)) (node (lf 1548443) (lf 16845553686) (lf 1548443) (lf 1548443)) (node (lf 1908841) (lf 9076734924254977064998) (lf 1908841) (lf 1908841)) (lf 3260783)) (node (node (lf 10773348927599370608674) (lf 7084360466799689891884) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1153027620231151792) (lf 1071947981182058534) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 69826975162455) (lf 878301993499017246))))) (node (node (node (node (node (lf 90117) (lf 918841536971112478) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 7084369473998944649260) (lf 15369347237) (lf 15369347237)) (node (lf 581699) (lf 882802294390292528) (lf 581699) (lf 581699)) (lf 17114783987)) (node (node (lf 1188959098322862084) (lf 1144021519950659638) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390243469) (lf 7527136373262611120182) (lf 97318390243469) (lf 97318390243469)) (node (lf 999913480043151502) (lf 7674737322161552801800) (lf 999913480043151502) (lf 999913480043151502)) (lf 3244303)) (node (node (lf 96216999387271) (lf 783705505637187600) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282405043) (lf 1130494775062216712) (lf 12282405043) (lf 12282405043)) (node (lf 942147) (lf 134151559610406) (lf 942147) (lf 942147)) (lf 3473729)) (node (node (lf 1237015) (lf 9371864809538799108124) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 1130511268676403222) (lf 2056383) (lf 2056383)) (node (lf 197919140249672) (lf 1153029268558086192) (lf 197919140249672) (lf 197919140249672)) (lf 3539315))) (node (node (node (lf 1597579) (lf 878300894926897196) (lf 1597579) (lf 1597579)) (node (lf 11745419399) (lf 94563772039212) (lf 11745419399) (lf 11745419399)) (node (lf 125357547602052) (lf 891820488761327684) (lf 125357547602052) (lf 125357547602052)) (lf 2007273)) (node (node (lf 15944059559947) (lf 112161125564492) (lf 15944059559947) (lf 15944059559947)) (node (lf 61027123601455) (lf 1144014369366736950) (lf 61027123601455) (lf 61027123601455)) (node (lf 64327135158293) (lf 91268994875406) (lf 64327135158293) (lf 64327135158293)) (lf 3359007)) (node (node (lf 44531361898509) (lf 105562780467216) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987297813) (lf 698140415009931276) (lf 64324987297813) (lf 64324987297813)) (node (lf 1876069) (lf 16375513144) (lf 1876069) (lf 1876069)) (lf 3293515)) (node (node (lf 1237141) (lf 7084333437505344225310) (lf 1237141) (lf 1237141)) (node (lf 4094009373) (lf 13154607172) (lf 4094009373) (lf 4094009373)) (node (lf 7315497005) (lf 8707800060372300988486) (lf 7315497005) (lf 7315497005)) (lf 3539325))) (node (node (node (lf 10000343173) (lf 878307492130979886) (lf 10000343173) (lf 10000343173)) (node (lf 15637815433) (lf 9371765740242601426990) (lf 15637815433) (lf 15637815433)) (node (lf 5167996939) (lf 1130538759688732742) (lf 5167996939) (lf 5167996939)) (lf 9445881521099734106334)) (node (node (lf 112709673787531) (lf 704547) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384971407) (lf 12885688384) (lf 131403384971407) (lf 131403384971407)) (node (lf 2056413) (lf 17181081620) (lf 2056413) (lf 2056413)) (lf 3309863)) (node (node (lf 114910844559503) (lf 711654509474201628) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424767508503) (lf 1107970729880502284) (lf 65424767508503) (lf 65424767508503)) (node (lf 15906676933) (lf 127557308317776) (lf 15906676933) (lf 15906676933)) (lf 3391835)) (node (node (lf 103914386137229) (lf 100066161770526) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341879) (lf 2097179) (lf 8523341879) (lf 8523341879)) (lf 16040943791) (lf 89619861930000))) (node (node (node (lf 4764852231) (lf 98966986031156) (lf 4764852231) (lf 4764852231)) (node (lf 26941055131685) (lf 11677728814) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 1071986464089030764) (lf 114912724033677) (lf 114912724033677)) (lf 3350935)) (node (node (lf 7527046280383705464964) (lf 9371648630159615164432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 139646433230932) (lf 106114751783085) (lf 106114751783085)) (node (lf 8523604055) (lf 8560226081394077073430) (lf 8523604055) (lf 8523604055)) (lf 3309875)) (node (node (lf 14161207443) (lf 810733701276532764) (lf 14161207443) (lf 14161207443)) (node (lf 171528109367350) (lf 1130534357884059662) (lf 171528109367350) (lf 171528109367350)) (node (lf 16040927463) (lf 792724797640802342) (lf 16040927463) (lf 16040927463)) (lf 3228009)) (node (node (lf 1335331) (lf 1144001175227121694) (lf 1335331) (lf 1335331)) (node (lf 11806208975238779568176) (lf 137999849816102) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 64329148440629) (lf 10940022812)))) (node (node (node (node (lf 548883) (lf 107212987613214) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 100067101294636) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 1130531061630828592) (lf 1630403) (lf 1630403)) (lf 16577781943)) (node (node (lf 1188989885118226436) (lf 105559559266368) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 130303739076749) (lf 105565330604086) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978770662473870) (lf 91268860657676) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3457297)) (node (node (lf 11745239183) (lf 7084360451406527102992) (lf 11745239183) (lf 11745239183)) (node (lf 16308953267) (lf 1130511267736879112) (lf 16308953267) (lf 16308953267)) (node (lf 1876163) (lf 107763951239216) (lf 1876163) (lf 1876163)) (lf 3178821)) (node (node (lf 47832447049751) (lf 85768350122012) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 1130531059885998102) (lf 1400987) (lf 1400987)) (node (lf 7315742763) (lf 1153055656837546032) (lf 7315742763) (lf 7315742763)) (lf 3277175))) (node (node (node (lf 1089541) (lf 107213927022636) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 11543429164) (lf 100617059360903) (lf 100617059360903)) (node (lf 126457193447558) (lf 1130531062973005892) (lf 126457193447558) (lf 126457193447558)) (lf 2056427)) (node (node (lf 24740152582149) (lf 13691543628) (lf 24740152582149) (lf 24740152582149)) (node (lf 34637770711055) (lf 918839882737614912) (lf 34637770711055) (lf 34637770711055)) (node (lf 1531287650685304852) (lf 129751902421006) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3490079)) (node (node (lf 26939175837705) (lf 9664266256) (lf 26939175837705) (lf 26939175837705)) (node (lf 1098981675319574692) (lf 747682759690207244) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 7047258149) (lf 114362363281476) (lf 7047258149) (lf 7047258149)) (lf 3490125)) (node (node (lf 1269787) (lf 95668115193886) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 13959913552) (lf 12953559213) (lf 12953559213)) (node (lf 130307833233612) (lf 8707908152260916215888) (lf 130307833233612) (lf 130307833233612)) (lf 3441023))) (node (node (node (lf 11074117765) (lf 107214061355054) (lf 11074117765) (lf 11074117765)) (node (lf 127554490237064) (lf 105564793733166) (lf 127554490237064) (lf 127554490237064)) (node (lf 1679437) (lf 1130531063778312272) (lf 1679437) (lf 1679437)) (lf 9408965512754617893054)) (node (node (lf 86321394720901) (lf 139651063988310) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959783715651750) (lf 6443139144) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1826971) (lf 8707800032884510294036) (lf 1826971) (lf 1826971)) (lf 3391789)) (node (node (lf 936828446616682632) (lf 6715389547731715719196) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93694038668630720082395158) (lf 16845488142) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15369543845) (lf 135255500439656) (lf 15369543845) (lf 15369543845)) (lf 3408225)) (node (node (lf 990895282651873420) (lf 864777996316704798) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575607) (lf 792723704772952100) (lf 12953575607) (lf 12953575607)) (lf 1144045712696983726) (lf 107212048171024))) (node (node (node (lf 9597689991) (lf 13087703092) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 7527136372163099492404) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117504253868195217548) (lf 90169080578056) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3514795)) (node (node (lf 1171471) (lf 711647911599128592) (lf 1171471) (lf 1171471)) (node (lf 106114751783057) (lf 17046683734) (lf 106114751783057) (lf 106114751783057)) (node (lf 1826975) (lf 114360215797796) (lf 1826975) (lf 1826975)) (lf 3211577)) (node (node (lf 46731190509587) (lf 819740900531290140) (lf 46731190509587) (lf 46731190509587)) (node (lf 516139) (lf 137998641856532) (lf 516139) (lf 516139)) (node (lf 16577847527) (lf 882796790993584166) (lf 16577847527) (lf 16577847527)) (lf 3178861)) (node (node (lf 417827) (lf 6641611587432091074604) (lf 417827) (lf 417827)) (node (lf 1441187619047669808) (lf 1130512369261789222) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 13724904574675183108148) (lf 774708756708950046)))) (node (node (node (node (lf 1204357) (lf 13087522846) (lf 1204357) (lf 1204357)) (node (lf 30239724199943) (lf 105564659515436) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412161093) (lf 138001863180344) (lf 46734412161093) (lf 46734412161093)) (lf 17249001717)) (node (node (lf 9731907717) (lf 1144019869408149568) (lf 9731907717) (lf 9731907717)) (node (lf 8707709976289488486540) (lf 918834385984782390) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750363153) (lf 127552744914956) (lf 53331750363153) (lf 53331750363153)) (lf 3227927)) (node (node (lf 96217938911367) (lf 7084369458605781860368) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579221) (lf 1130517864806744072) (lf 31339638579221) (lf 31339638579221)) (node (lf 1892547) (lf 134152230699056) (lf 1892547) (lf 1892547)) (lf 3293509)) (node (node (lf 12282159251) (lf 1144000075715575836) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 16845668388) (lf 1548349) (lf 1548349)) (node (lf 9224444023324234301610) (lf 1062963868517138488) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 94564442988588) (lf 4630585349) (lf 4630585349)) (node (lf 11208532105) (lf 139649520484396) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874311) (lf 1098986071620747332) (lf 57729796874311) (lf 57729796874311)) (lf 208914994790460)) (node (node (lf 24740957888517) (lf 10939449428) (lf 24740957888517) (lf 24740957888517)) (node (lf 91277957880799342247591950) (lf 9371864829330008408128) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12617996332616565440534) (lf 17181032462) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3227941)) (node (node (lf 10035244958226898321416) (lf 9664364560) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1098981675319459988) (lf 882790748511567884) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 7852564549) (lf 17181474884) (lf 7852564549) (lf 7852564549)) (lf 3391829)) (node (node (lf 1302683) (lf 810734800788160542) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 15838961772) (lf 12684992669) (lf 12684992669)) (node (lf 1067481769849749676) (lf 1153051260938453072) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 107214463729699))) (node (node (node (lf 13221798021) (lf 13087653934) (lf 13221798021) (lf 13221798021)) (node (lf 3154485291) (lf 112161863598126) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 1130533264412213352) (lf 44535388872717) (lf 44535388872717)) (lf 3187075)) (node (node (lf 112710479126669) (lf 1597536) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959233624260750) (lf 1144026463994544204) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663131) (lf 127553416003606) (lf 1663131) (lf 1663131)) (lf 3457327)) (node (node (lf 936845489248239752) (lf 94568469331996) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135801968320663) (lf 792718756098211854) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047274567) (lf 17181802604) (lf 7047274567) (lf 7047274567)) (lf 3539297)) (node (node (lf 10551960982613777399830) (lf 918821191039942686) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 1130512369127571492) (lf 12819292335) (lf 12819292335)) (lf 13651122103080490516530) (lf 1144003925214478352))) (node (node (node (lf 11208351879) (lf 100066497560630) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 9371810779537410097204) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 127552476479496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3227913)) (node (node (lf 25840603750411) (lf 6641602564839673528336) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953460881) (lf 1130480481410842632) (lf 12953460881) (lf 12953460881)) (node (lf 23623114846) (lf 17181212708) (lf 23623114846) (lf 23623114846)) (lf 3391803)) (node (node (lf 10537312403) (lf 864776895999770652) (lf 10537312403) (lf 10537312403)) (node (lf 1564861) (lf 1044920335634071572) (lf 1564861) (lf 1564861)) (node (lf 16577781927) (lf 7674737338654227218470) (lf 16577781927) (lf 16577781927)) (lf 3162479)) (node (node (lf 1466531) (lf 783720898934194220) (lf 1466531) (lf 1466531)) (node (lf 106115624304816) (lf 1130531060959739942) (lf 106115624304816) (lf 106115624304816)) (lf 2023543) (lf 810737553727979550)))) (node (node (node (node (lf 1335431) (lf 878297596391964716) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 94563771940908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115943859833552900) (lf 138004279394360) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 2105591)) (node (node (lf 5033287691) (lf 1597512) (lf 5033287691) (lf 5033287691)) (node (lf 26941189349415) (lf 12214501430) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027423888) (lf 17181016076) (lf 14027423888) (lf 14027423888)) (lf 3440925)) (node (node (lf 6420178585566483398790) (lf 819734303461523472) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987412501) (lf 1130538755527983112) (lf 64324987412501) (lf 64324987412501)) (node (lf 1925283) (lf 13288128568) (lf 1925283) (lf 1925283)) (lf 3227975)) (node (node (lf 100615985488019) (lf 774706002963824670) (lf 100615985488019) (lf 100615985488019)) (node (lf 532541) (lf 16845766704) (lf 532541) (lf 532541)) (node (lf 59930564993069) (lf 9002947964452679057476) (lf 59930564993069) (lf 59930564993069)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 810743601377476654) (lf 2483200005) (lf 2483200005)) (node (lf 15637733513) (lf 819750795330633774) (lf 15637733513) (lf 15637733513)) (node (lf 44535120437257) (lf 1044943975603830854) (lf 44535120437257) (lf 44535120437257)) (lf 141304358953151)) (node (node (lf 80999653353768227677749252) (lf 688163) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403519221927) (lf 1144019866924777536) (lf 131403519221927) (lf 131403519221927)) (node (lf 1558297153620230170) (lf 108861583835156) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3162407)) (node (node (lf 97316511015053) (lf 1143993478645809168) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508531) (lf 1130531059214909452) (lf 65424767508531) (lf 65424767508531)) (node (lf 16443580645) (lf 130855172161606) (lf 16443580645) (lf 16443580645)) (lf 3408215)) (node (node (lf 10478020865789331144716) (lf 7527091324072197799966) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592287) (lf 16375513115) (lf 4362592287) (lf 4362592287)) (lf 69826438291503) (lf 783715955024183312))) (node (node (node (lf 2617319431) (lf 864790088998453300) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 1144009971320127534) (lf 15772000427) (lf 15772000427)) (node (lf 12249124497688531386380) (lf 1130537662458789992) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3260675)) (node (node (lf 112711552835717) (lf 7084252365015470014480) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622097) (lf 139651667968076) (lf 35737416622097) (lf 35737416622097)) (node (lf 1826911) (lf 7674593214670058078230) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 10134659219) (lf 783712102841171996) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 1044920335231418382) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7449927719) (lf 17181868148) (lf 7449927719) (lf 7449927719)) (lf 3260771)) (node (node (lf 999886538786652302) (lf 86867190644766) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325167) (lf 1098968479434702884) (lf 17114325167) (lf 17114325167)) (lf 9224480056519836713138) (lf 878301993364799516))) (node (node (node (lf 13356032135) (lf 12214255651) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238057828838834188) (lf 12080300084) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966988943) (lf 7305658325498614562824) (lf 14966988943) (lf 14966988943)) (lf 3178765)) (node (node (lf 87420906365067) (lf 774698307187736592) (lf 87420906365067) (lf 87420906365067)) (node (lf 7717953587) (lf 1130485978969063432) (lf 7717953587) (lf 7717953587)) (node (lf 827459) (lf 108862791794726) (lf 827459) (lf 827459)) (lf 3350935)) (node (node (lf 12147990677) (lf 9371810766343270563868) (lf 12147990677) (lf 12147990677)) (node (lf 2056381) (lf 1130494776001740822) (lf 2056381) (lf 2056381)) (node (lf 197919140266084) (lf 1153035864956862502) (lf 197919140266084) (lf 197919140266084)) (lf 3285391)) (node (node (lf 10773348923200854310916) (lf 7527082324569524437036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140750441922736) (lf 1130534359494672422) (lf 140750441922736) (lf 140750441922736)) (lf 69826975162423) (lf 864780749256523806))))) (node (node (node (node (node (lf 90119) (lf 89620801552414) (lf 90119) (lf 90119)) (node (lf 12148056197) (lf 819749695819005996) (lf 12148056197) (lf 12148056197)) (node (lf 614467) (lf 891809493645049904) (lf 614467) (lf 614467)) (lf 16577880247)) (node (node (lf 9740205138888510980100) (lf 107215269199936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577765) (lf 864791189650931766) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074081079438) (lf 8560226073697495678984) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 3293455)) (node (node (lf 9731956871) (lf 783705506442493968) (lf 9731956871) (lf 9731956871)) (node (lf 12148170899) (lf 792718755695558664) (lf 12148170899) (lf 12148170899)) (node (lf 106994141370981130044981282) (lf 135251071254566) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506497)) (node (node (lf 30238650327059) (lf 85767679016988) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466539) (lf 891797948437413910) (lf 1466539) (lf 1466539)) (node (lf 1908967) (lf 1153035865627951152) (lf 1908967) (lf 1908967)) (lf 3277173))) (node (node (node (lf 1335443) (lf 819749701120606252) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 11543412780) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 1130512371275055172) (lf 1630279) (lf 1630279)) (lf 2105577)) (node (node (lf 24740957888523) (lf 112156629106755) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026184060943) (lf 139650191573046) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135043605) (lf 9529917454) (lf 64327135043605) (lf 64327135043605)) (lf 3408159)) (node (node (lf 26939175854089) (lf 9371810759746200797200) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025198314593337364) (lf 10403020812) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7315726437) (lf 16509747256) (lf 7315726437) (lf 7315726437)) (lf 3375437)) (node (node (lf 1237129) (lf 783713202218582046) (lf 1237129) (lf 1237129)) (node (lf 499757) (lf 16845930564) (lf 499757) (lf 499757)) (node (lf 13429720636300764741676) (lf 9002947965552190685254) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3359103))) (node (node (node (lf 11074084997) (lf 107214061240366) (lf 11074084997) (lf 11074084997)) (node (lf 96768164659336) (lf 864786791604420654) (lf 96768164659336) (lf 96768164659336)) (node (lf 12175328511995280900106) (lf 140750777180230) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 9445881521099734106302)) (node (node (lf 95118293049483) (lf 1335382) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 1144019866924875840) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810587) (lf 7674593213570546450452) (lf 1810587) (lf 1810587)) (lf 3326247)) (node (node (lf 114908697043081) (lf 86871887822876) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633258023) (lf 1130538755796418572) (lf 65424633258023) (lf 65424633258023)) (node (lf 15906676901) (lf 135253889826896) (lf 15906676901) (lf 15906676901)) (lf 3440987)) (node (node (lf 846763051944411276) (lf 9371765731446508404766) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228243487) (lf 2097307) (lf 4228243487) (lf 4228243487)) (lf 17114718439) (lf 107212047974416))) (node (node (node (lf 2617434119) (lf 98962489499700) (lf 2617434119) (lf 2617434119)) (node (lf 26941055131661) (lf 1144009971320225838) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 1130538762775740532) (lf 130306155323533) (lf 130306155323533)) (lf 3416479)) (node (node (lf 7527046286980976582794) (lf 6346391609265000529936) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318524526737) (lf 17046683732) (lf 97318524526737) (lf 97318524526737)) (node (lf 6376054815) (lf 96768029491236) (lf 6376054815) (lf 6376054815)) (lf 3424565)) (node (node (lf 7748434236364146507923) (lf 98966515908636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 171528109367348) (lf 738675560972320788) (lf 171528109367348) (lf 171528109367348)) (node (lf 16577798375) (lf 8707655927592038826022) (lf 16577798375) (lf 16577798375)) (lf 3260777)) (node (node (lf 303139) (lf 10603986974) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 882796796832153638) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7852564565) (lf 10469531676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620801650718) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 864785692092792876) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 1062946279485440048) (lf 1663171) (lf 1663171)) (lf 140204310421687)) (node (node (lf 9731907719) (lf 12885426211) (lf 9731907719) (lf 9731907719)) (node (lf 6936768500368374268044) (lf 9371810780636921724982) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 96766418878476) (lf 1712209) (lf 1712209)) (lf 3522833)) (node (node (lf 96217938911371) (lf 810727103401459728) (lf 96217938911371) (lf 96217938911371)) (node (lf 8929043885775664726162) (lf 891797947497889800) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1876131) (lf 108863462883376) (lf 1876131) (lf 1876131)) (lf 3195205)) (node (node (lf 10256632915856606773254) (lf 10469687324) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056363) (lf 1130534358420930582) (lf 2056363) (lf 2056363)) (node (lf 7449960523) (lf 1153056756349190192) (lf 7449960523) (lf 7449960523)) (lf 3309943))) (node (node (node (lf 872488965) (lf 918828892922937388) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 1144008871808516140) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 1062957274601717828) (lf 44535120453701) (lf 44535120453701)) (lf 208914994790460)) (node (node (lf 24740957921293) (lf 13690830915) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 918839882871832640) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426781003799) (lf 130851414065166) (lf 65426781003799) (lf 65426781003799)) (lf 3522847)) (node (node (lf 44531361882121) (lf 918813495263854608) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675319574676) (lf 1130494775330652172) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7852630117) (lf 127556503011396) (lf 7852630117) (lf 7852630117)) (lf 3178833)) (node (node (lf 237595) (lf 7084360459103108497438) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 16846028880) (lf 12953559197) (lf 12953559197)) (node (lf 130307833233580) (lf 9076843033735778336848) (lf 130307833233580) (lf 130307833233580)) (lf 3473791))) (node (node (node (lf 13221601413) (lf 95668451147822) (lf 13221601413) (lf 13221601413)) (node (lf 127555161342088) (lf 11677532206) (lf 127555161342088) (lf 127555161342088)) (node (lf 44535388921925) (lf 1062963871671484496) (lf 44535388921925) (lf 44535388921925)) (lf 17249067201)) (node (node (lf 95117487743109) (lf 786467) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781442908838841073806) (lf 688200) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 2056403) (lf 10066788374) (lf 2056403) (lf 2056403)) (lf 3457325)) (node (node (lf 7674638247921714299016) (lf 7084324429206577840156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93696104730989123407855654) (lf 738675560569667598) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892455) (lf 17181769832) (lf 1892455) (lf 1892455)) (lf 3473761)) (node (node (lf 8117414155484147122316) (lf 105563719991326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 90170355810340) (lf 12953575599) (lf 12953575599)) (lf 1990771) (lf 10939924496))) (node (node (node (lf 11208302727) (lf 1144013272338382900) (lf 11208302727) (lf 11208302727)) (node (lf 26941055082509) (lf 864790090273521716) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 9127264264) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3547567)) (node (node (lf 17043571204107) (lf 86871082516496) (lf 17043571204107) (lf 17043571204107)) (node (lf 12953460909) (lf 17046683744) (lf 12953460909) (lf 12953460909)) (node (lf 17114587295) (lf 129753378816036) (lf 17114587295) (lf 17114587295)) (lf 3277113)) (node (node (lf 46731190509573) (lf 100066027552796) (lf 46731190509573) (lf 46731190509573)) (node (lf 516123) (lf 882790749048438804) (lf 516123) (lf 516123)) (node (lf 16040911047) (lf 936839987327336486) (lf 16040911047) (lf 16040911047)) (lf 3195245)) (node (node (lf 1351843) (lf 6715398563727063498796) (lf 1351843) (lf 1351843)) (node (lf 1441187618913452080) (lf 936839992360697894) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16443662517) (lf 774706001822973982)))) (node (node (node (node (lf 1335429) (lf 1144003926154002462) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 9371810775139363586092) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412128261) (lf 108862053597240) (lf 46734412128261) (lf 46734412128261)) (lf 16577896681)) (node (node (lf 1122437) (lf 112163272884296) (lf 1122437) (lf 1122437)) (node (lf 8707709974640019669132) (lf 112162400469046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632368042000) (lf 129751768203276) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3293463)) (node (node (lf 10671480967) (lf 819734301850910736) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864371) (lf 1130531058946473992) (lf 64325255864371) (lf 64325255864371)) (node (lf 1892515) (lf 135251742343216) (lf 1892515) (lf 1892515)) (lf 3342661)) (node (node (lf 10671546503) (lf 139648446742556) (lf 10671546503) (lf 10671546503)) (node (lf 4362575925) (lf 11141341222) (lf 4362575925) (lf 4362575925)) (node (lf 1941613) (lf 7674737355146901635140) (lf 1941613) (lf 1941613)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 11544059948) (lf 1409392645) (lf 1409392645)) (node (lf 15637733541) (lf 810743596881182766) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453641) (lf 1130537660042870852) (lf 44535120453641) (lf 44535120453641)) (lf 2089087)) (node (node (lf 42333143932933) (lf 10939531348) (lf 42333143932933) (lf 42333143932933)) (node (lf 91277957943850287122169870) (lf 105558888316992) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104422856248672278) (lf 1153035863346249742) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260709)) (node (node (lf 10035389090457605750796) (lf 1143993478645710864) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1499191) (lf 891797947766325260) (lf 1499191) (lf 1499191)) (node (lf 7852564517) (lf 114362497499206) (lf 7852564517) (lf 7852564517)) (lf 3424597)) (node (node (lf 1269907) (lf 98966650126366) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 16846258284) (lf 1564735) (lf 1564735)) (node (lf 130307430383788) (lf 1153056758496673872) (lf 130307430383788) (lf 130307430383788)) (lf 1597475))) (node (node (node (lf 1105927) (lf 1144009973803499566) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 95663283666990) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162573) (lf 1071984265065775208) (lf 59928820162573) (lf 59928820162573)) (lf 3195139)) (node (node (lf 112711552868493) (lf 139646433230915) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 13690912844) (lf 1450033) (lf 1450033)) (node (lf 9224371956932425629850) (lf 135249997512726) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3506479)) (node (node (lf 1543675923) (lf 9371720694350722990108) (lf 1543675923) (lf 1543675923)) (node (lf 855784546461073558) (lf 882790748645785614) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7047274535) (lf 135255903092846) (lf 7047274535) (lf 7047274535)) (lf 3162467)) (node (node (lf 10551960982613777399822) (lf 918821191174160414) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 1044925283906158628) (lf 12819292319) (lf 12819292319)) (lf 16577896691) (lf 878288799225069596))) (node (node (node (lf 13355835527) (lf 100061195821110) (lf 13355835527) (lf 13355835527)) (node (lf 90671650296583557193433100) (lf 12080185396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16040730823) (lf 135249057988616) (lf 16040730823) (lf 16040730823)) (lf 3260681)) (node (node (lf 25840603750407) (lf 774698305577123856) (lf 25840603750407) (lf 25840603750407)) (node (lf 864788446912544912) (lf 698136016694919176) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 193520556818512) (lf 96768163708966) (lf 193520556818512) (lf 193520556818512)) (lf 3473723)) (node (node (lf 12147925139) (lf 864776896133988380) (lf 12147925139) (lf 12147925139)) (node (lf 1548467) (lf 1098963531162615828) (lf 1548467) (lf 1548467)) (node (lf 15503777959) (lf 8560226090190170095654) (lf 15503777959) (lf 15503777959)) (lf 3211631)) (node (node (lf 1351717) (lf 783720899605282860) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151792) (lf 1062940781927301158) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 69826975260759) (lf 810734798842003486)))) (node (node (node (node (lf 1597575) (lf 810742494416699427) (lf 1597575) (lf 1597575)) (node (lf 10847144912192639614982) (lf 918828887621337132) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125358017388738) (lf 138004547862584) (lf 125358017388738) (lf 125358017388738)) (lf 2023657)) (node (node (lf 9597722763) (lf 139651063988296) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 1144014369366638646) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839167571) (lf 9002749775282748817420) (lf 5839167571) (lf 5839167571)) (lf 3473693)) (node (node (lf 1187857) (lf 100065222246416) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 140754333794312) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990851) (lf 15570108472) (lf 1990851) (lf 1990851)) (lf 3293511)) (node (node (lf 100615985488007) (lf 774706003098042398) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 458779) (lf 4094074925) (lf 4094074925)) (node (lf 7315693645) (lf 9076734940747651481668) (lf 7315693645) (lf 7315693645)) (lf 3441021))) (node (node (node (lf 4630683653) (lf 819750800632234030) (lf 4630683653) (lf 4630683653)) (node (lf 11879620745) (lf 819750795464851502) (lf 11879620745) (lf 11879620745)) (node (lf 57729259970569) (lf 1130531063107223622) (lf 57729259970569) (lf 57729259970569)) (lf 141304358887615)) (node (node (lf 81000834017446539126980612) (lf 1335380) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 105559559422016) (lf 131404458762415) (lf 131404458762415)) (node (lf 1827037) (lf 127553281785876) (lf 1827037) (lf 1827037)) (lf 3211559)) (node (node (lf 114908697059469) (lf 139647641436176) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638441930791) (lf 1062934733606715404) (lf 34638441930791) (lf 34638441930791)) (node (lf 15638241477) (lf 134153707094086) (lf 15638241477) (lf 15638241477)) (lf 3424599)) (node (node (lf 1279038238836817932) (lf 819741999237611550) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8523358271) (lf 16375832692) (lf 8523358271) (lf 8523358271)) (lf 1648378493627318318) (lf 810727102260609040))) (node (node (node (lf 4764803079) (lf 918833290969448500) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 95663954772014) (lf 11745452171) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 1108013062084804712) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3285391)) (node (node (lf 112711552966797) (lf 702640711539064848) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605713) (lf 704596) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510338135) (lf 792716001547780118) (lf 6510338135) (lf 6510338135)) (lf 3309873)) (node (node (lf 12013707411) (lf 783712103512260636) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 1130531059349127182) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7986798663) (lf 17181884534) (lf 7986798663) (lf 7986798663)) (lf 3309923)) (node (node (lf 999903581552459926) (lf 10603888670) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 140748495478820) (lf 17114325151) (lf 17114325151)) (lf 2007157) (lf 864780749122306076))) (node (node (node (lf 7305658333200028598407) (lf 12215148598) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292645) (lf 12080382004) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730767) (lf 7674593206973476683784) (lf 16040730767) (lf 16040730767)) (lf 3195149)) (node (node (lf 96216999387275) (lf 94567664025616) (lf 96216999387275) (lf 96216999387275)) (node (lf 3691405331) (lf 10402988040) (lf 3691405331) (lf 3691405331)) (node (lf 876647) (lf 114360350015526) (lf 876647) (lf 876647)) (lf 3375425)) (node (node (lf 12147925125) (lf 10469572636) (lf 12147925125) (lf 12147925125)) (node (lf 1564851) (lf 1130500273559961622) (lf 1564851) (lf 1564851)) (node (lf 1621353597059760200) (lf 1062946276330897456) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3309935)) (node (node (lf 10773348927598900822020) (lf 810742496564248620) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140750441906352) (lf 1130537658029604902) (lf 140750441906352) (lf 140750441906352)) (lf 69826975031351) (lf 878307491057238046))))) (node (node (node (node (node (lf 286727) (lf 86867056287774) (lf 286727) (lf 286727)) (node (lf 15369412773) (lf 819749695953223724) (lf 15369412773) (lf 15369412773)) (node (lf 680003) (lf 936845489918836784) (lf 680003) (lf 680003)) (lf 17114783975)) (node (node (lf 1188989884648439812) (lf 105558753960000) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103915728511117) (lf 864791189785149494) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071978771065159822) (lf 1153035862943596552) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 3326223)) (node (node (lf 96217938927759) (lf 95667175669776) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308936883) (lf 137997836550152) (lf 16308936883) (lf 16308936883)) (node (lf 1892581) (lf 17181229094) (lf 1892581) (lf 1892581)) (lf 3522881)) (node (node (lf 47830836371475) (lf 10469670940) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466523) (lf 1130512368188047382) (lf 1466523) (lf 1466523)) (node (lf 1908965) (lf 9003074054247129382960) (lf 1908965) (lf 1908965)) (lf 3309941))) (node (node (node (lf 1597587) (lf 864785697394393132) (lf 1597587) (lf 1597587)) (node (lf 12282290311) (lf 1144008871808499756) (lf 12282290311) (lf 12282290311)) (node (lf 12027736542807803314182) (lf 936856485035114564) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2089211)) (node (node (lf 42333143932939) (lf 112163273048140) (lf 42333143932939) (lf 42333143932939)) (node (lf 25841409253391) (lf 105558888218688) (lf 25841409253391) (lf 25841409253391)) (node (lf 1531287650685304900) (lf 108861181181966) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3440927)) (node (node (lf 44531361898505) (lf 918813493921644560) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322458773) (lf 16845471756) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852597349) (lf 2097208) (lf 7852597349) (lf 7852597349)) (lf 3391821)) (node (node (lf 1220745) (lf 783713202352799774) (lf 1220745) (lf 1220745)) (node (lf 499741) (lf 13288824902) (lf 499741) (lf 499741)) (node (lf 130307900154029) (lf 9076734941847163109446) (lf 130307900154029) (lf 130307900154029)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 918841538044854318) (lf 13221568645) (lf 13221568645)) (node (lf 127555161342116) (lf 864786791738638382) (lf 127555161342116) (lf 127555161342116)) (node (lf 1679563) (lf 140754334302278) (lf 1679563) (lf 1679563)) (lf 9445881521099733975230)) (node (node (lf 112710479093899) (lf 704579) (lf 112710479093899) (lf 112710479093899)) (node (lf 131404458745999) (lf 139650862661696) (lf 131404458745999) (lf 131404458745999)) (node (lf 1827019) (lf 8707655917696434176020) (lf 1827019) (lf 1827019)) (lf 3309867)) (node (node (lf 114910844559497) (lf 9371657643955939688476) (lf 114910844559497) (lf 114910844559497)) (node (lf 65424633258007) (lf 1130485979371716622) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443547845) (lf 17181573200) (lf 16443547845) (lf 16443547845)) (lf 3318163)) (node (node (lf 990878240020267148) (lf 864777995511398430) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341871) (lf 2097403) (lf 8523341871) (lf 8523341871)) (lf 140203773452463) (lf 79170474893328))) (node (node (node (lf 4764917767) (lf 107214464090164) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416811) (lf 139649654702126) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886822541) (lf 6124994647185017716744) (lf 130305886822541) (lf 130305886822541)) (lf 3449251)) (node (node (lf 7527046286980775231620) (lf 6420178585559972954128) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460911) (lf 786518) (lf 12953460911) (lf 12953460911)) (node (lf 8523603999) (lf 11006312484) (lf 8523603999) (lf 8523603999)) (lf 3424567)) (node (node (lf 1220629) (lf 7084369465202851627036) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 747682760227078164) (lf 516157) (lf 516157)) (node (lf 15638257863) (lf 9076590809066900946982) (lf 15638257863) (lf 15638257863)) (lf 3309929)) (node (node (lf 319523) (lf 1144001175227203614) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 1130511269750145062) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564533) (lf 13087506460)))) (node (node (node (node (lf 1106053) (lf 86867861594142) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 864785692227010604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 1071953478740197424) (lf 1728707) (lf 1728707)) (lf 140204310323383)) (node (node (lf 1122439) (lf 12886237248) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 12214403126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395977) (lf 9395699724) (lf 53331750395977) (lf 53331750395977)) (lf 3277077)) (node (node (lf 10671480971) (lf 98965710602256) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 1130512367248523272) (lf 1482805) (lf 1482805)) (node (lf 1925351) (lf 127555160834096) (lf 1925351) (lf 1925351)) (lf 3227973)) (node (node (lf 10256777044238822162438) (lf 1144000075715493916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056347) (lf 1130538756467507222) (lf 2056347) (lf 2056347)) (node (lf 16040960235) (lf 936857579513495608) (lf 16040960235) (lf 16040960235)) (lf 3342711))) (node (node (node (lf 1409359877) (lf 918841537910636588) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 11543511084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 1130533261996294212) (lf 57729259987013) (lf 57729259987013)) (lf 25502318652)) (node (node (lf 42333143965709) (lf 13691805772) (lf 42333143965709) (lf 42333143965709)) (node (lf 91276186993368266130636814) (lf 918839883542921280) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 65426780905495) (lf 134149948997646) (lf 65426780905495) (lf 65426780905495)) (lf 3178789)) (node (node (lf 44533509398541) (lf 112159850332176) (lf 44533509398541) (lf 44533509398541)) (node (lf 1098977826827436180) (lf 792718755963994124) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7315693637) (lf 129755526299716) (lf 7315693637) (lf 7315693637)) (lf 3244369)) (node (node (lf 253979) (lf 7527082316872943042590) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 15570526312) (lf 12685058221) (lf 12685058221)) (node (lf 1067481769849749676) (lf 1153049061915164752) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3506559))) (node (node (node (lf 11074183301) (lf 95663954616366) (lf 11074183301) (lf 11074183301)) (node (lf 127555161325704) (lf 918829987132964910) (lf 127555161325704) (lf 127555161325704)) (node (lf 59928551710733) (lf 1071971070926241872) (lf 59928551710733) (lf 59928551710733)) (lf 17249059008)) (node (node (lf 112709673787525) (lf 1335392) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959783715651726) (lf 786504) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728667) (lf 107762206408726) (lf 1728667) (lf 1728667)) (lf 3506477)) (node (node (lf 936845489248256140) (lf 7527046286976412385308) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93696104730989123407855638) (lf 747682759824424974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7449944167) (lf 134156257230956) (lf 7449944167) (lf 7449944167)) (lf 3490145)) (node (node (lf 1302559) (lf 9371810767442782191646) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 882795697320525860) (lf 12953575583) (lf 12953575583)) (lf 7986913395) (lf 9664225296))) (node (node (node (lf 13355786375) (lf 864791194952532022) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416805) (lf 864790090944610356) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132620) (lf 107761266884616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3178761)) (node (node (lf 17043571204103) (lf 9371657637358869921808) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879686289) (lf 2056219) (lf 11879686289) (lf 11879686289)) (node (lf 193520556818512) (lf 134151425392676) (lf 193520556818512) (lf 193520556818512)) (lf 3309881)) (node (node (lf 46732801187861) (lf 9371765730346996776988) (lf 46732801187861) (lf 46732801187861)) (node (lf 417835) (lf 891797948303196180) (lf 417835) (lf 417835)) (node (lf 16040911015) (lf 1044926379994841126) (lf 16040911015) (lf 16040911015)) (lf 3244397)) (node (node (lf 1368227) (lf 7527055302971760164908) (lf 1368227) (lf 1368227)) (node (lf 141300197744817) (lf 1130517866820010022) (lf 141300197744817) (lf 141300197744817)) (lf 16443547829) (lf 878296495940796446)))) (node (node (node (node (lf 1597573) (lf 1144021518340046878) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 918828887084433452) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 138001997414456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2023669)) (node (node (lf 1187977) (lf 13086933064) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488437388) (lf 100061330178102) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1513254010118275088) (lf 134149814779916) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3375389)) (node (node (lf 11745222791) (lf 7527091316375616405520) (lf 11745222791) (lf 11745222791)) (node (lf 29140480991253) (lf 1062934733338279944) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990891) (lf 17181311024) (lf 1990891) (lf 1990891)) (lf 3162439)) (node (node (lf 12282224791) (lf 6420241643651337650206) (lf 12282224791) (lf 12282224791)) (node (lf 4362575917) (lf 16845684774) (lf 4362575917) (lf 4362575917)) (node (lf 7315742797) (lf 8560226106682844512324) (lf 7315742797) (lf 7315742797)) (lf 3375485))) (node (node (node (lf 2483134469) (lf 13087637548) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 98967723868206) (lf 11879637129) (lf 11879637129)) (node (lf 57729259986953) (lf 1130538759554515012) (lf 57729259986953) (lf 57729259986953)) (lf 1720444884563509310)) (node (node (lf 42334217674757) (lf 6443139139) (lf 42334217674757) (lf 42334217674757)) (node (lf 91277957943850287122137102) (lf 105559559405632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 778315) (lf 9932570644) (lf 778315) (lf 778315)) (lf 3309861)) (node (node (lf 10035389090457605734408) (lf 9664380944) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339772796967) (lf 936833944040112140) (lf 31339772796967) (lf 31339772796967)) (node (lf 6778560549) (lf 127556637229126) (lf 6778560549) (lf 6778560549)) (lf 3539285)) (node (node (lf 1269899) (lf 9371756724247253647390) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 15973179502) (lf 4362592311) (lf 4362592311)) (lf 1957999) (lf 878287698908119056))) (node (node (node (lf 1006706695) (lf 819754099167117364) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 95663954755630) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 1130534363923857512) (lf 59928551661581) (lf 59928551661581)) (lf 3219847)) (node (node (lf 95118293049477) (lf 17046986878) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 13690994764) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738461) (lf 6494001593950499291158) (lf 14832738461) (lf 14832738461)) (lf 3178801)) (node (node (lf 3422724115) (lf 6715398554930970476572) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 891797947900542990) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7986864231) (lf 17181818990) (lf 7986864231) (lf 7986864231)) (lf 3195235)) (node (node (lf 86441664369572064459407374) (lf 112160789856286) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325175) (lf 1062939682415673380) (lf 17114325175) (lf 17114325175)) (lf 16577880275) (lf 878297595318222876))) (node (node (node (lf 11208417415) (lf 107214598225974) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 112162266251316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027382927) (lf 17180983304) (lf 14027382927) (lf 14027382927)) (lf 3293449)) (node (node (lf 9961376916589078724614) (lf 7527046280379342618640) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1466419) (lf 1130481580922486792) (lf 1466419) (lf 1466419)) (node (lf 23623114832) (lf 11140530214) (lf 23623114832) (lf 23623114832)) (lf 3506491)) (node (node (lf 99516339626131) (lf 864776896805077020) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548459) (lf 1130538756333289492) (lf 1548459) (lf 1548459)) (node (lf 9076870068535266164902) (lf 9002947947960004640806) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244399)) (node (node (lf 29140078338053) (lf 95669054717996) (lf 29140078338053) (lf 29140078338053)) (node (lf 140750441922748) (lf 1130533259983028262) (lf 140750441922748) (lf 140750441922748)) (lf 69826975260727) (lf 819744752982736926)))) (node (node (node (node (lf 1204363) (lf 810742501865848876) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 918828887755554860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112163408068740) (lf 138005084799032) (lf 112163408068740) (lf 112163408068740)) (lf 17248985321)) (node (node (lf 7453250302387237781643) (lf 112161125466188) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 12214517814) (lf 26941189316623) (lf 26941189316623)) (node (lf 7718215763) (lf 9002803818478277361676) (lf 7718215763) (lf 7718215763)) (lf 3490077)) (node (node (lf 9346855575561) (lf 864770298930003984) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864357) (lf 698136016963354636) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990819) (lf 15838576696) (lf 1990819) (lf 1990819)) (lf 3342663)) (node (node (lf 819742003734659206) (lf 94568603549726) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074909) (lf 2056248) (lf 4094074909) (lf 4094074909)) (node (lf 7315693613) (lf 1153035866970128452) (lf 7315693613) (lf 7315693613)) (lf 3473789))) (node (node (node (lf 4630814725) (lf 878301994572759086) (lf 4630814725) (lf 4630814725)) (node (lf 15637815461) (lf 819750796135940142) (lf 15637815461) (lf 15637815461)) (node (lf 57729796874249) (lf 1062958374113345606) (lf 57729796874249) (lf 57729796874249)) (lf 141304358756543)) (node (node (lf 86321394720907) (lf 1597524) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403519221903) (lf 12885606464) (lf 131403519221903) (lf 131403519221903)) (node (lf 1810643) (lf 134150351650836) (lf 1810643) (lf 1810643)) (lf 3227943)) (node (node (lf 97316511015049) (lf 6346391615862070296604) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339772698647) (lf 1071941932861472780) (lf 31339772698647) (lf 31339772698647)) (node (lf 15638241445) (lf 135253218738246) (lf 15638241445) (lf 15638241445)) (lf 3490135)) (node (node (lf 1279055281468424212) (lf 819741999371829278) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4228309039) (lf 16846323828) (lf 4228309039) (lf 4228309039)) (lf 17114718443) (lf 819744752043212816))) (node (node (node (lf 1543626759) (lf 918833285130903604) (lf 1543626759) (lf 1543626759)) (node (lf 15772016811) (lf 11677646894) (lf 15772016811) (lf 15772016811)) (node (lf 12249124497688531337228) (lf 1130538761970434152) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3293443)) (node (node (lf 6346382602072256233604) (lf 702640712344371216) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1369121227842879504) (lf 139646433149012) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8523620447) (lf 9076590800270807924758) (lf 8523620447) (lf 8523620447)) (lf 3195187)) (node (node (lf 14161191059) (lf 95667980976156) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 1062934733740933134) (lf 35737953558581) (lf 35737953558581)) (node (lf 7986798631) (lf 9002803831672416895012) (lf 7986798631) (lf 7986798631)) (lf 3178857)) (node (node (lf 999903581552459918) (lf 1144001175227105310) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9371810785588483047582) (lf 792724804284579878) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7852679253) (lf 85766739091484))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 1144013269855109172) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040648847) (lf 8707655911099364409352) (lf 16040648847) (lf 16040648847)) (lf 3244301)) (node (node (lf 9731956875) (lf 783705504831881232) (lf 9731956875) (lf 9731956875)) (node (lf 7717969971) (lf 16845438984) (lf 7717969971) (lf 7717969971)) (node (lf 843843) (lf 129753513033766) (lf 843843) (lf 843843)) (lf 3408193)) (node (node (lf 99516339626117) (lf 918820091662532636) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564843) (lf 137998776074262) (lf 1564843) (lf 1564843)) (node (lf 1621353597059760200) (lf 1107982273275691056) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3342703)) (node (node (lf 12148121765) (lf 98967589650476) (lf 12148121765) (lf 12148121765)) (node (lf 1597507) (lf 1130538757541249062) (lf 1597507) (lf 1597507)) (lf 13798732086116386390070) (lf 107212987498526))))))
set_option maxRecDepth 524288 in
private def p24617 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10822b2c40b0aca10aa75fc5590b793af62ac84269d7701742134eb98c0614823c7c6fb0f1d1c4e3ca87570a09198633087129d6f079c02d8e798abe39e2045c58f0b5d0226044800101153ac62048eb09d6b158472e4eb38d321a92731c25f07211c36731870c9d6301442114eaf83ce158410e4e6983ce0cfc73480889d5b0a7c10d476987ba13b437643338ed21b12143c33f064203a4199427f850e09fc1c84eab9c321c6228bc5170b953aa6292857e9d4f0a8410d4ea58baa151c2904e558a8e39526eec4091bb93a8e1a483328ed31bec3b4857a8853157425784289d433a6c02e8767010e19de3a3867686bb15c4037842a86b70d6c1be835c8dd30794374433383ce0cca35fc6bf0d071e2434143338aaa019410e432f86660dd41974e9f835e137c1e486371b92074a711c3db1c45191630486448b6b0eec2708ca28b63111c24145098b6a14242d84e9d8162390c2d182790f3e1b363c086cc9d37154c2bf4e998a96083a74bc09d01bd3a5608780289d270f4c1aa4e918a3e00a2747c4c9090537566ea82b49d1b1bec3b44e8b8a86381a744c57f0ca7194c3af4e878aa615546b941fb83ca00dc13981fa9d0b027408d4e83813a038a0b1c1b302c6135225ac3cd09693a0625e84c10901077627581dc9cff1ec437cc3710e121be21a7c34f0f561b9e3c886e683bf0f640ef41cb8362072a73ec3cd0b9539ee0db81b101c1397602e8e5c9cf30d0410e4e77879a0fca38bc66f0ca7194c38b84269ceb006c2904e738ac2109e20184269ce30af431e85ca8f0b1dec3c24e6f86060e42736c37907160a32735c1ef0ade1482734c21d1ccf37643374e65810a1ac63588e638f2a19c23b1c7630db71e2436d4e618afa086c72fcdd90ebd1b5e3c986d68e5b39343964e5d8806109c04287170f2619ba72dc4a71cb31e7439ac7910e69395e2e4811b0905395620480470845175e29086290bae13523ccc3b907c919963cc86651ca71d2c2794e5187320f9a20bc401082d393e3578e4d8f261c5a725c1e503f5392620085290872105a723c44708d51ba618e852b007607f2074c3610d761e4c37440e589da0f74324401181ca00440744ddf87aa377a651cca309e539161dc8d389c870e942d186309c770e6c26e8ca789ea328e1f487658e9e1d4438246ed8366077225ac25705c60b3a1fec4b50cce1a9a1fdc3fd06e60fea32bc051083d195600686570ca91ae627a865d8c720d4e3d28748845f0b8c6fd408187b6192a003c05900b6017402b811d010204ac35c8ca3194e33446868cfb057208bc2a68006847314ac0fd4007847234dc0038001046233a43768d1a845f015411c8d3703de001c000822f1a3608c41a98ce91a7e14ac2a8865c8ddb14ac32ec57f0ec21d9432b865d0d621bb40fd836304c20f8417a464587ae1912718c54f0b0134ee18183569a730e6c1f44d359c161baa325c6270c9533f63bd86ec8d73328c19a812b025a020402d805d00ae015400380011a6a329c6868cfb057207bc11785070a1e15342b78569046234ec69b8ce90a561ae42bf8e310ec2195c35881fb04c209cc71d8d38994704b402d80571c8633f423b8ca29c870154720c5751c7f102c2154e3d881207b402980289c7711842d747879c7215fa3b9c7930ee51986330878696c72d8c5b084d49c73382c3b04e378a96014c2104e2b8e8e1c4a705c7950d611ae62a78529000e0004705857f01621da40fd86638cc61ae204fc1b7013d1ab623b8475059d19b635684f50cda1d4a351ce2b0d4538d62db82ce9c671d2427a45738c4e08bc2b785730c9538c66948e2119f138be0f7822e9c5b095c17082ce9c571e9c3a44e2984ae0b3a713c47d08fe34d2712c3ab05da0fca0efc4eb036604640ef4e1183623842711c62709d217243244e2183de15d41174e1f875a0fe270ec3ab07ed386e387867f8f1219fa705c54f1c151c460b887110d1f1dec347476f8f121dba70cc7950e19385e00480010a5e169420b876f0f121c3a39cc7a70e71385634c874a8d971e6c3654e139b9e1d2a39fc7390f4e1e5a39ec7510e7d199e333873c9c23135c1d681ca9c1f1c4c3a386b69c1b0eac6fb468989ae1a22322c6270c89382e00480010a52105c2bf8e098e1a1e543b04e078b1e16b2702c2e707e5380e37287910f39380612b82ca87db0fb43d04dff814216546fb4dfd8f4a1e5a6fdc3ab07e537e60f881f3072137de12b82929bc30edc6f04df59bce0f9a334c6690d1604d26f9c6ff0d331e6c34c4df183fe0ebc1464def8226077a0b1c16303b91f16206840f09a91f0e3e287c3005137b624e84b49bd70c0c6f4c257075e0e420dfc1ad037d379e6e786fe9bcb0ec46f1c17b0391378617c834e9bbf06cc0cb81dc9bbb151c2114ddb8d5e37663c986ba9baf1ec41f287078cda1c1a3aac6530eaa14126eac6390f5a1b4e3c086d28da31e9c3684dd382b600a26e8c1b303bd373e3cd87989b9b1bf46e5c7a70d4537263d786ab8ea21aaa3d2c7a70f49371e05082929b8b0fcc1ba83569b870ea41f94dc1875e0a3a6dfc5050ebe1e4c3aa4dbd8f4a1e9c37e4689836203741d981ca8cd70ee41cc81ad05ae0fa4056870503820fb6335869e87d704d434c879b0d1107260d881c886cf0fb41b383ea9b7706b41cc81be9b7306bc27083bb03a536de2c9838b09a9) (q (ReplayFast.packedGroup 6 0x39920aec15d06191b860398f22800f021c0038088856b0efc15a86d30dc13c962aa8f249e0b12947824f7780661e227bac54b0eb53dce33b87670d9315542bf42ab8a5600c42aa80570ce219bc7058dd9047207f43ac8ea11dce0be41ce82a705561bc436482789ee311d42374f6f87de0e427afc54b1ebd3db639d84b09ed714ac7a04f0b9e1602127b4c3cb1b853d9e2a9843700623d962958f5c9ec700b472e4f618066021a785c6771e151e1e295854f0f0e3d0233cc6791dcb00b402b8ee49ebf014c2114f5d8cf2021223dc47b09a93d6e2a78e889eb314dc20b8e4b089609847414f578a7a1d6a7aac0511bb91d6e026875a9ea714d47a04ea78ab63a9a7a7c31f1e9d3d4629b84169e9f14d40fe4ecd8a6e3b327a6c559005a04b472e4f4b86060d627a4c1fd1a6b34d41b04f47886615f27a2c67b01793aae22584271d56105a7a1c0611e753d0601b826d1c953cfe01e831d03f93cf6032833f1dcd3cee04c81210d7d3ce603485550a5210bc7444f3786060f4c1ac476385be1d8c27c4df7875e37da79acf0f0d5d3cce3c382389e630eac1f9837f05253cbe3748f2d8a561e1a795c52b0dd23ca670587610af53c2619f8f089e4f05ec1d884d703913c96295857e9d7b155474e44738aaa3af2236c46d098211ca791c2c50ade38ba704ce091bc13c861ea83589e3f112c2d54eaf89e61bcc3a546d780c63abc15286d69e3b0c0c194425f84be148278dc4cb09a6120a2c0cde108a6160278cc44d0de93c5e1e883f89e2b0f3c1fc4e1b8a5e026401c8271017a386c20b472d88a239222c0c581092d125632b872d09293c4e1bb81ca9d9701947654ebd9d7a3a92788c75f1e1f393432b4f0d89da37423a2c58f0e893c2e3b384f89e1314a410e4f078a4e15fa6f0c0391bc13c1629984188b07160c07c46bf853e1afa494c3ad0391245648a818b12513c0e48e818b126d1a0e26b81c68b071a0c32c45818e461c3a27cc58309f21602762c06f1d893bf627681e097a72f445e984d49ddf13ac0ed4edf8cbe1b0a766c453082d38267048e9c9d7b397c74e4ea580c23b7a750c55504353a76294857c9cc315b471f4def8ebe15ea6f0c4531c9136de03187948f271e4c32b47a78a8610822edc5870c3a188c2ed85208f3702fc01446bf81f21afc10d47958cae158414f87938e3e1b1410d47918a4a15ea3c7c4eb07ba3742347c68f00191e2e30f83fa8f1310dc75047838aaa39823c0c5551ddd1dee02d80e88edb0e9474e457383de15ca3aec62b1b6d1d6e2048efc8eb3015c76f475186821e3a3a7c05b0ed91d1e02d8eac8e8b10247524429880610a23a1c0691d9908e60f2823883a306bc0e841d5835e07520fcc1e503f107f60f281fc838306b40e041bb835a06ea0dec1ad0379106e200841a8e830d7c6f041d7835e075a0e9c1af03a5087e0f3821e842f079c10b421b83ce086a10cc1e704311c261ec8dee8d431c24350468d8e121a32395c7510e9d1bee3a8872a8d0f1bec34346e38e8e1b8a32fc7470cbd1c763a3871c8d2b1d1c34a46858e8e1a12394c7810e511a2e3c0868a8dcb1e4437246f38f361bca36fc79b0dbd1c9e3cd87268deb1e9c37a465b8ef6196a397c77b0f1511163c484448e471e2439746c78f2a1b1a33ec7950cf919463c986508ba71e0c2e945058eba1412390c75b0a091bde3ac850489771d1425d46f58e8212ea379c7430975111639084448dc71c8c22243718dee0dc2370c6f506e11b7e379837086031b8c18046c78dbe0c0232dc6e1060109563638254801b196c00646598cb20032328c6510019197e32f800c9d5f018c75e4e9980d23aba739c1ed1d3107ee29881fa8caf01a473946498812195a117c3cd045d05960da81648bb718a42ed46438c4e190a323c6270c8d164e3138648838b06c40e241c78362071a0e6c1b10399083e0f6820e883f102420f44a18c56164a186c1f30619103e20784a083b706cc0ed41e1836607820ecc1b303b13c061d3862e88431024210441d8812107276cc4e91db13bfe2b8807881cb189c0724e2180f6388271bc4091c6d3bf623184209ddb0e141bf8356852f0644014421d8aaa079c776821c85230a441bb82969df713042434ef9813203e277bc10b029d0d76205835c9deb12f426084829d83150c7604deb87a637aa34fc69f06e21d4437b46c58df61b12779c44708dd39860f382a11cc13bc62a986529ddf39e4776ce5f0afd3bae29485531d113ba6293857a8e671e6c399441988021062773c1e704393b2e0f385551d953b9608f80849dc7154c2134ee1822200a2753c1e71d4d3b7e2aa8eac9dbb14a42a7857c9d1b163c2d546798cf23a342be4edb9d1a19e276cc5c9010110ae733808280f3102c03c842a8eaf16f428287750f2a1d5a3c7c05b0f1d3b5e1de86b989be1ae23b6c32101d112263ca876c890b121426384888bd714cc25285ea81d30d040748e788d031e4c34047778f121dda76ac2710a5e115c7634ed38b7a1b1437d877e9d6314f47584ed184e2115c05e46f18f4e1bc41b84ead83ce3ab2767c53901153b3619f8eae8f1f157c73c85cf0c021e3c36244238812108a36bc0f90d061c6a35dc6d70d753b2e19f821c9d8310240268ec09d93111c2434e7983ce39e2763c5890b4907760ee8e849d8b159c71f4ec38a2614540144ec188ce) (ReplayFast.packedGroup 6 0x1a416c4371c82308a3b8c2710362115c2978ed513de253c4fd8771054238ac20b841b02de2d9c57c8235087a2dca3ebc589008a06dc0da8e3d00562ccc578852f0fae2cac11a8b39087a153c8068ea9166e1d8470c872c8faf0a842ad805b1da6086a3cac37907160a4c0da8381036e1e5441681ed03ea38f4582802917ae1f5c1388f77167e2cac16582a110a51f5e20584c509a611c41c581b107022cf46318c2d187e2c5c1658bf50542211c05c87d6962f156401c8233046a2c5c628812b08620174606c0851db63a725ebc37907160a4c5eb482d86f20e2c149882d16be2f5e0da81b7106e406a5afcb5f20222cf25afc26d04e22f5a597cb2f054a0a7c5fc4b2f89a6132c26284cf169e0a845b1482d8f2a0de41c5829309a606d41c084c5036e06cc6068b2f181e2f2c416827308de11c4204802903de0b2c5ef881b055a2d4c24c811a8f2b0de41c5829309a606d426281b70f2a30345978b05179609cc416846f08e2102401481ef0a1a2f7c7b881fb180a1abc2b080691bb2086c0d987eb08fa12645a980f10f7120b65e58273036a06dc4168457203e300a582cb2f181a134c0da84c5036e07b471e802908e2300c2058457180a2254217843118120904582479586f20e2c14984d3036a0e0426281b720262d7c80a82c9203a07b471e802908e2102c8108b2b163e2ccc59a80610f2a10bc2188b3904822bc2810c271204a206a80ec38106f20e2c1499013202a0b245af84d3036a13140db902104e2407440d8029081211c4812c82d08ae408e5f2829f16a940865958b1f16520a7c137881aa03b0de41c5829316be09c441a501596be0de41c5829309a6131423e846f08fa06d40db901504e2407280fc40900521434210501588fa06d40db9015165209bc80ec82d08a2102480dc8350051405623e81b5036e07b471e802908a222ba626ce67010920be1dd83e6905b06d40db882d105e00a2228cc4d08aa11445994c4d966e115c6134b5f86f20e2c1499013036a06dc80a8029189a30b42868421167a07b45eb826d09a61314237849908fa1ee40908b5e9ee3134c2628f71084131361bc838b05262fd40f68bd7167a09b426984c508223df423886af105a37642298c4d203611d461f501b8ac201a480d501586f20e2c149901317ea2cf426984c50812102c2388c2d187e00e42b08069202a2f5c1368537105e392c22986af189a376480dcead08fa2d7a80acbf5081630fc2b08409185a00e480a8c5104822c5c09584311cb940565fa840b187e01a42b08409185a10bc294901520361c74213501b80d215840db81b30d861d9c752821b1e8e2d7c14c8c4d2033050408d50158af20932809c1b5036e07bc01484090816405459e8c2d187e00e48098bd7046608d458b8c51025610f480bc5531cb9404e136901718a2102461685370072102c61f823b162e10c48095017881630fc2048c2d085e20aa80acf7704de20da809c05d1e453dde20584091eee09c441b4f7796662cd4594852f046608d45788f771671206e0da81b710362064014501184de2ca2807c1b7036a38f4599854f03de4034014840b166a10bc1198ebb15e140360db81b51c7a2ccc015804515e210f42be87670cee402e0438f7b00ba2c7c804c4771669401e05c81c09fe737d431847018dce1c022d0c4df035a1bca193c3271fd1166e2d0859b1fe52b0626e84df158140161ea819703b1400e1ea819d03b140067fb8e1509e53ffe7fb8e1509e93ff60ea8ffb8d4613ca7fcc7a51b960f247ea81d50b6e03ac2454ff7874602b40e049cf89be13844e74ff5888e11c2642cd97190a10c46d04ff39b7e15f27f8c2e902a13fbe30483d71fdb13a43234feb82f60cba7f2c39705ae3f927f4c549041d1136111824485a312e422684a8859b1724168837f05993f3e1d88fce9fcf3e747214fe584a609e27f1c22106b53f861108eed05953f7e1ed85929fbb1eac31b4fdb9b7a18da7ecc0d3038d3f5e12982d90ed90c962f483249c0b0f347024fc187520fda3cecfc10f393f561e484e70c713f4e224809e9fa30f3417583f29f9f05ec0e24fa382ce3e8a7e2c3cd1f893f361d18f8b0bd21a843d186328a2f144428b4e7f9cfe18da0aec5d902b938d60758e349f9719347114fc982160b3a7e3c3ad07ed38460698e1087f30b9c1fc4fc585d6370a319c5a30c653f0e2f48e029f831cd425540ff889203fa7dfc65f0a093ef61de86369f770f2c1f94fb9874217a43174fb783fe0c141944fb3819a3eca7dac25705ca042c2e483db059d3ece060802881ff03fc04f4fb18a86108a7d7c5f303060d6a1f2c3e51f5b379c3184fab81aa054a701c3a11c0618ba39bc6a10e6d3ea61d385950c613e9e0bd832c9f4b07fc1954fa38bba0cb27d0c2ed07f53e7e03980289f3b1e847cdc72b09dd3e661e88f978c9a0fe27cac3c90c6e3e4e6e481d49c07380c1924f91870a0a3a7c7c735094d3e362fe86369f170e7405c816f03753e2617983fa8e7b1cf43d7445b8f3e1ca422d4f8781a2072a7c2c28d1f07096c2d54f8183063dfe2f9835899b308841644c7b87960fda634c68b0d51319e66c8c6900d2019c6334c6999b231ec0328c6899b3016402d805d19b13df629b8f409a6b3d3c18f8d349ef7015c09280829e7f3cfc35880889ba701c46e94f798ac2086a791cf410256))) (q (ReplayFast.packedGroup 6 0xcc606494f826204ac59b48f7805a405a42bcb29166a1e5602e8f668ee7021402e8ba68ee304940958b1e8ec7134c26584808e3b01a43c146dd8132048436b467988ea308a045c461011519d68058089000e04c459b46738b1e39aa2edc1ed03de091a2e6c5290a56300c0298bca8aeb15442bf4569836a06dc28e8e908ab7150c2acc46108410a8e21c8e0883cb0c7c1a08856817b06d40db8ec2800b2e640028bb280b3026409080bc800b0de41c582930f2a01640028afd03ca011c5d184c509a6011c2388043008a09c422b82a30ab22dc4097855a8ab3115c26284d308e20de41c38475142e2dbc2178b730c460cc42b442a388de11d450b82a30a5f2e9c2178bae88df024c47b812f17550a8e02280430c4606c44a78379070e0cc44fd816f143907960158af1008e01140218b3316be2ca41518b390c462c845948b3306f20e1c5a0833103c90a8e29782390d6e382c71587610e5a2cdc23a8b35085e3a6a002c005164907ee098847d166d001602c8795005604ac00282a308de07ec2ac847d16b5156602e8525086e154c7ae41fb80ba04ac01585750ab230a40298bd503f61d8c35b4559825610c42ac45758a4a10dc2a9867888df00ac23a8c3b08de19c423e8f7b16ad11be29284d3036a132c26284cf036e386470581fb17a638f4611845188ae10f420b42a3800a01643ca802b054611bc22a8451189230e40298ceb1ed61adc33b847f1ef62d62237c4d3098a11bc095827100fe0de41c582930ae9170e21f847f18750a8e26984c508de0014095827100fe1e541bc838b05260a8c2bac15311ed0a8e02e812b08aa114462480531ece33aa002c12b00b21e5401582a30a623d0435b86770b8617342988f410d6e19dc359867f025609c40158083000a015c05e84550ae9170e15180590f2a11d42988f410d6e19dc095802b0b86173602e80828b871894622457596b211fc61c42a384e21e541bc838b052606d40db82a30ac638f402782050c4615a626284d308e206c42b489fb129e28742f4816f16e915a622b8c1118662db419089fe8ac701fc12242a380b2158c3ca8015002e0e1c2678235054615a42ed42a382560a8c339847d08fe1c8c6758bd108aa10d424b45698ad201642b18795169a02642ba85c31c5d15d6095827100560cd415186710cea19f467e80bd08ae2f3c0288b6506c20c845ee861f17b515a611a8bcc8ab3115c70d41e5894a0c8c4fe40598716079414c879500560de414980590ad217342ba826f0a62392c35786b30ee61dbc2ac8b19008e30c22acc5750a6209bc14c838b070216242de85a50ab21b7402384510d5a308a36ec38b07022bc4586812f0d5a2c422e6c37907160a4c14c856907020b3c2e686dd0b121c74578812f1daa2c443b586ad0ee63afc586471d808a2e4236ecb19008a2f622e6c52f005609bc72586af0d661dcc3b785cd012a2c622e6c52f082216242de8ed50b4a156480484508ad300ac2b485cd15e2011c0228b3316be2ca429782df1c961b6670586d88b9b09c416f86d90912382c76a81fb0aeb15d40298047160115d65848045179d15a626984c5167e2c64138804708e230c422b855b812623da02cc38b0702079416782990f2a00ac02c8b5f0ab614c472586af0d661dcc36d82df07160e0414c813102562cdc59f86ad0b1216f42ac8b3480b30e2c1c081e505960b3c14c8795036a06dc71e8059026204ac59b8b3f0b9a1ab42c48b350ab201742de84270e3a1df202cc04f036e06d471e8299005601642b485750b9a09c416f86dd0ec719dc04145cd966610c42e64575836e06d471e80850ce219bc3398e191c9a1b6c16f827116662c842978f05082e2d04228900f0c462ce22b4c299167e30c4138823518aa10f43b14059836e06d471e80050ad2022433886730cfa1b6c02c8b3f1da230c202cc05900ba1dc416f8271166a15d403c47718b122c8c5c0827108ae385a2b4c05d000a17342b48c31188210ec3aec477189d17365998b35087611dc59b456984e20b7c36c84890cfa3b5405e8c2308ee11422adc02b09a6132c26284cf16be2ca409582df0db21b7433e86770106001402e80bd17a6115423b8cea83cb156c0f28b90854704ac01584d309961314267808300ba39045e941e58ee22bf40f2837907160a4c2ad8bb716be07ec35986db0fae04ac16f82a30366267c517856589c23ff20f2c77106f20e2c14987950ab62edc5af84c50996134c267875d00562ca457885311c961abc6ec81e51656016c75341e58b122ca4298802b1c96382c3b086af03ca005400b8379070e2be459c85691c5e2cc44f58b33080215943aa85cd0a4214ec5a0832b063e27fa2b2c5570ab22d0c2b28b3493d72cc459481e5002a005c1bc838700a214f459083290a420c742e6882113d61d542ab85bb168618345004af98a9e15f421b8e4116691dc63b88b2493df06dc0d990188ee313142698795008e11c41bc838b0526156c5db858916be06dc0d987710a6207ec359876f0db63b542d284510fae40645aa47d7854a048416f4771808e06dc0d98bcf08ae27bc152809302362d322adcbb7098a134c0db81b51c7a11c43ca837907160a4c0278045036e06d471e802b040a1f5c1388771161204ac57c8be50542156c02d82df0d76086a57cc1b7036a38f411a8c290a9e20b475488479db6) (q (ReplayFast.packedGroup 6 0x1405d804308a62e64269838b06f2132c1c08261051a08cc35d855918462f942a980690126114c5f2847d1e762d5235dc40b17e230ec2b080690d7611f479d8b5a8d77102c269838b09960e04049455988160e2c1c08559059627bc5978845085e2fa45ab8c411d4a1aec3eb4559881611f444d842f17d22d5c2aa8f4288df00141c5837903da146c47b44538a86011c2ac43878a5e2e8a049c2cb13de122a021c0bb0ec6114c021823b1891010e05d876303de23d42298c270a522cdc26984c508d62e641c581b506f206dc119828d103633ac7a08e0b0ec2010c014840b187210bc2a98e9c808733ac60c837903620e1c021809316e20ca4237831d129202bc479445381761d8c0f788f5173206d40db8b25047608cc229840b012a00a2229c82d18522f5461d8453007209b429b8e4b085a215e7078416905b134c26584c5099e20a44168de11c121c542a986631ed62f4a416cc23179e154c7968f6a905310cc21c8c2290372cdc1368cea8ec702ec5cc838b06f20e040db81b3112a0a3441488570ec60b2c08d811d10362c04592481b91e2206a3b1c8290ec620b2493c4d3099613142678b3504da2f4a42bc8290ec62e644168b9505422eda416c47f174d20a61bc838b112a0a345d58b99000a20a44168b2f10ae23744938f6b0d6e38ac7458de12045249e5ad829f17e123765e4829f169920b61c58379112a0a34002882d0a1a146c2d6482d97562e64414812f07020e2c164876306f2225414680bb000a134c0da84c5036e23d423588dd140200a441688f104da2f3c21c8bd491e3024c478482d89a6132c41648f5836a06dc2048047005123765d58b99105204bc1c5876306f2225414680bb09a606d40d884c5036e11ac50088dd005120b6767848690530e2c3b18379112a0a345d580bb1732001426981b5099613140db8b3516562c7c2058487105a00a4023846b166620a47678473167120b65d5838107160b245cc8b2b163e04a414f814f0f7520a626984c508d62ccc767843916711d8e416842506f20e2c44a828d175602ec5cc800509a6131457a876315f22c142358829086610b46144829825e06c441488dd8126249c46e80b911e920a60da81b7105200a2582c0471f6120a64148b0184da2e4257cc0050b1e0de41c58895051a19d257ac42509a6132c5958b2915ea2ce442b848095eb10cc578cf111e4920b628c83790716225414680050a16134c2628409105922565d581b7036a38f426984c508d607b405d80450052280459281b7036a07b402280291c7a2e8c229842d112928062058ba6929f0e2c1c081b70366046c23f82ca91ef0a342d748578a72381a423c28d0a1120b623585ae8f6702147338ea68857016c2158ea68ee311dc5ad40bb81761b6e35f8bae8db300b40198b328d7f18945e246ad920e248c33ec2d711f919d629c85ac85bf00c40168b28830310c40c0404f809e0c9a0c0c475187502ee002838b036a0de40db80bb03020b7c2ea8e3d051a022a2eac4750baa10f421b86788bab2c342178b0885bf00140c0858f01762e641c581b506f206dc2c085431c7a0a3416f8af116022c4413680371ed610cc3598b0d0cfe11fc57a8059089616ca16fc0bb030210fc21b8e611871060605d81b5036e060416f8e3d0b03160421e843f184d1606588843916110b7e0c080bb173206dc0d9858115e22c645808b1104da3dac09786b30db61f5c16f8af50532054c08d4581887e10dc4a78b37189e33ac61c826d1ed61acc36d82df054239045f6418181762e6400281810b0210f421b85d50cea2cca2eac1fb176e11dc33a8bcf0baa2d5233ac5430ce917561368f6b0db21f5a0fdc4d3099613142678bd303f631022c0c18117322bc458c8b0103f7153c2958f291ed5060605d8b99071606d41c081b71c7a06045788b19161210bc586847715ea0b3c09082a5036e06d40f6840b005206c4483895f040227dc05c849914a506060db81b51c7a2e6421e8437166630c4611812b0a9e11dc5aa809900ae1afc4168be481772e6457e8581140207ec016812b0176175480b81808bab02ec57e8b990b0228040fd81b7036a38f41c5838108ee1ab4003866f0cee37643b385d516c21d647208bf88bab3b7452682a516a9001e0168006830300b40db81b51c7a310461188471db902ee57e8b990b0228040fd812b005a06dc0da8e3d000a15140f681b10b1e175433c84010a5211f423a8b570132015c77286711c3219f420c8417089616bc130820103fe02ec014818116de05ac0b787b30ca9175657e8b990b0228040fd812b11ed07ee0db81b51c7a2e6459985d503f62cfa2eac1b7036a38f459980330a52153c76e85d50ebe2cd47268eba83f700cc23a8b3503f6405a045c543011507ee0fd87708ceb118420e45d5973211d459f854f0afa3b6c33a458197322bf4002894f0b02215c2ea8b290a5600c433a86770ece15f42a78e61167d160626984c5036e06d45008e3d08d600142a28e8d17322bf44a785811401285e1628bc8940315e412749eb98461e545e74581836a06dc71e8581186238c401688468b0300b44238edd0b02313a2eac857081606d40db81ed0a8a38f40148b330056013c59086750ce219dc70c87671e0a3b7474e8b41167e15442aa858f16862cac2ea8e6a90af06d40db8b3510ae154c02e8e3d1666) (ReplayFast.packedGroup 6 0x11be5d981b1036e047409880df084e383c23044638006102c347807d00fe2ecc0d881b70453039c145824883f7000c205807f01ef00ac347824c800701f45d9800301ee07ec0158033006208a42338ba2845306c40db80e705161e9c5e741fb976606c40db81fb08c611bc08e80e10f86037c24b826105161c541148cea88df118c0fd901708dd125e22582df011511be5d981b1036e30e423287c3027a039c5ab82610516015c5e880850d6208e2231c1fb0262118c338877288c704c45d984d30362132c26284cf036e386470584631746392422580e704c20a2c11c901717a5118e5d9854308ce10820fdcbb3001e0134025846f03f6112c06784631c320b7c611808b179e04c43ca446f8096003c13080cd08c6382c11c8b9088c7118c38c8ee3174d118e0db81b300ba016c02b8be916ae0b1408d41fb8096012402681b1002204744f58529202e2dbc5e88f3f182903de5d981b1036e301402e80f703f6021433886771c32382c3b3842708c2039c2e68e9a88c3112c2328467180e39246014427976609841458239179507ee0d881b703f503de02e8bb3036206dc08e80f7005600cc0708467180503de08e8bb3036206dc07b80e10f86037c2258467180e09841458c031c922f2c38a82298cc608e207bc11d0aa606c40258bcb0452013460185cd0aa63aaa001c07d1766000c08e80f7180a303c02e842709a6132c3e18480884f17347ad42298022098421340f7823a2ecc0d8813101ee01742a98229189e11943e180110056012c1308bd9084f08e472784268453154c5d981b10452022c73d8011005601340258261179e14ac79942298aa601743298edc81ef2ecc0d88c41187211943e18463002200ac0258c2304c22f4476e8e390471000e03e882d03de08a400190171882153c07b8edd064f1d9c33b808881ef2ecc0da81b718461024026802901ee01547b2408b88ca119c613400383de2ecc0da81b7000200ac0018033006200bc23080f70dae10a40398029081227ac5b6828b064e022c61940f789a606c426584c5099e06dc5e980f7184511860d881b7186203dc5ec4429836206dc5aa80f7169908a603e8bb3036206dc42b81fb805600cc0188c03179603de233828b01cd022e2938f5a80fb2ecc0028043001e0154422807d00e603dc04581fb16562fa45fc802d1e9a02145f686770ece156c41541fb800a01f403980f71766211404581fb00e201540218555045200b45918e69166108a62aa800500aa010c042866f1bb23a8411482a11cba3012114c5550086397462041fb800a01540218c0916722fc462a802d0f65022e002800f011608a40fd8c3a845310dc21440f780fa11f4002807d00e62114021822901ee30ec59c8bf1005a3ad207bc84500fa08a45d9858f000a015402180f70aa6397421386d9005a1c6c2a18b370e463c7c24b40f7908a001402a804301ed08a62d38c49086e30e207bcc3b166a30e4016843f1e1501f6422800500aa010c5d982290a8a01f461d8c0516ae2cd404c84291dca19bc6ec86811d4a2fa403b8b8501ee03e41528c41044e163c26984cb090616ac24c8914885310fc61c843d08c2308a03ec00500aa010c03e84370aa63d8c2a98437163e1c5c40d42df8a52105a03ec00500aa003c0218bb318122ce45ad802d03f602143378dd900fa2e2403b8bf10ac21d1a03ecbb318122d6c59c8005001e07ec36e8c550b1e010c02a802d010a19bc3408e4d013208a42a28845003a01fc0c1842900fa31742b78e6b05be0a642c784d30996172c2d584830c1a126448a80f685bf2ecc00781fb00aa00b4042866f0d023be2114c845000a01540218bb305be022c04286711c1608a461d8c05124e08e45e8422980860b7c5d988450116405c002807f049208a403b804300aa0b7c5d98845011602143378e4d0ce2382c00d8c0917aa2ce45ad8b891efa3c8c36e8429185214d462a8c5d0e8a3162045ce6d000a003c237808b086e07ee44284351891022e61d8b35087e10f461c8c23011607ea442c4370862156c614485788de30146048c0f0a9e3972423cc09087a300a422c00500f620b603f824c90572fc45fc8edd17c9206e7728b248faf384c318446188c238da330c6610bd50ae615c848a8f87119473d4763827204fc00246bb80d63c6a231c04d08c639ea347c1b5036e07bc03d80288b8714dc01f8e651c9516be27381d48b4f10d42e145698b0230346134559874e18c2297cdcd07cd11be6048437180905c637f83e281771b3438140938d1e05c2021c00517322c94090812b169201ac57e4005800a02ec021845306f20e2c237828d040202f410181ed0ad2024c2d38521081609041c3889a88df001405d804308a62e640da8381036e11bc0f68545008a08cc120820f0052102c2978dc3070e221416e882a8a5f102c22981b5036e14bc1c387c28a5f0e2c1c0814116920b241c38b95053e2932237c0050176010c2298ba3173202ec021800508a6024c592852f08960e2c1c08039172209b47be86b30cfe0164237452f88962e445d1803f0a6e215c7be446f969227bc23e8477059608ec2974093800a0de41c580bb012601144234093836a06dc049850b0a1a00a2049c00501760e2c0da8379036e11bc01485190126090447b4093836e06d423780290a3200142d78b25036e06d423780290816)))) (q (q (ReplayFast.packedGroup 6 0x298a4a7c211145e298c1dc82531c8a1b741584927814206aa48ac16711ff07fc19748f7870a0ddc195410d821a00a247ac17500511986330803c91e31d8c56b8717145d23762ee862e912b0f6c442c1191c59215e18280288c1f0ebc6f48df9060e14820e6c4d703991836307860c84bf37e412f8390908f0eec1db89c090530ee44144845839607240248e82905b37cc1b3482b85ba1c5a414c3b7147d206e1ed8e288f870c1c1c847b381e207523d3c18b03a1182e30583308f2b0e446fc825b0a4101de03b85728f2737341f1477381ba26423b8c2f51a2d1d8e16e8a2e8d8f0ebc16a82db14c607fc363475d89da0f74325475b8b8e14823acc2db1c89183630685208e8f182476c4745876e37d2391c70707cd1c6e27281d48e330b8468b47178736390c3b687a306d61c1c1f4471583161c2627281d28df71484302822d06ad182e1c282948c0b181430585208d9f1bec36746e382ce0bdc19646dd8da21bf236dc3031e411b661d881c88daf07fc12746c784ae0a3a35fc39b1fe51aee2198f5a8d63154c7a34473887211ca347c42f1dd51a0626e8dec8aeb149c2ba467d85b619f233cc4e71f2919c61d88fa68cdf0ebc7d24037806e3b32331c0611d590c060f583008cb707ac32d465383d61b1a12ac1e904a9111620284448c67101437146078746401a295c4e70a55125e1e18496845313a411445d5807e3d422e6c0691ef100f601e8f048b870e9431945a787663e1a2c0c1b30e11078627581e081171514045407b80f639022bec0531ce515a61f38df3200d156e27387970f46372c3d2870703aa3f541528e448a570f2431b44d3874e1a646e781bf1f463c02267c3a7037d13161108e92892f138c7c6446f872e0b741f1446389ce372c3d281d3068618da0f0c3d902320782230c4df09e5114e0688fce88570f541818197085318241ac442789ba13ca1fec3fd03a5024e04c80350125052e084814a884b13ac20cc1091ba11046279835386a618da1c3c3d319b10e0627683dd0c8d0c9e0cb83d506a90aae1c2837503fe0a3a145c2cb059e02747cf4249875e3e447d242298b8a181c321421d89ae072a0fdc5bf0a4106ae1d381c0830302bc0e041278c0e3ae2092c3dd1df903de1db82d704a60f8c1b880bd866e0aba045c04b0516083a03ec0310a561e22035c03f0a6e1062021c33f043900ae29b802a8007000c03e812700de02f471f400581aa16aa001c00315fa1b6c5d98127008601ac0028ec11732060404580051766134c26584830216049407b41818366134c26581b709061d8c08d408b905230e42178c2680d71aec021c1270d7e2ecc1c5838108a6022c021800500da01ac16481ab03022e620d5c06b169106060368387172a0a7c04688fe824f003c0208004824b06c40db828b01bd03de0d881b701c2112c06f826109a606d426584c5099e06cc0938029024a14a40158bd319d6154c7a3875f0fa203dc7428f0f142e1202092c4d3099606cc6118bcf0aa614ac2be87d10ebe04947878e8517ca0b142404127836607bc78d8e850532049c295802b184600445f2412789a6132c26284cf17a62f24008c069002100ae01f802a824b309c0948b5481ef33ac0948b4c811705143e1407d80062bf203ac03f0a6e392a021c11d0f86010a001c6bf0005015600e8e748057105c7078e4a802315843c9400380fe2ecc03e80031d82211c0088437087e10f42c0808b18460154007802b0baa30c423b8b55024a10ac7208be480ab102c5d981b1036e1a3c3e180e717ca04f4130828b0aaa2d545e787470062376c11c4011800601f45d98ec1108e01fc0d881b7185210c421d8c3b1892102c23280110d1e08a2008c43b189210c461d8033001e00440c08c55085639045f84011826204943b88c4880072ebc03f8003081603dc008800300fa07ec02a842708161094347804d0cf2309a02ac07d000600440fd840b00aa1a3c026804b184e300c093812508ee2d5202ac07d000600440fd8055176606d40db80751c7a06ac6758c4f180e2fb4295846080eb2f94214805b18062d540928075010906ae2a1875a80eb300c597846280ab2ecc04580a1035606c40db800f00aa01ec03a80e71cf60924145811d0ab62f3c0428be505562d520fdc011000601f45d981b1036e104419381fb001e015403a824908ca11d43e180e7023a098414580850b862f2c46e84628493301c1248bec83f70c9c008800303f6109e23a8bed00b6109c23a847f04932d640928c4d0eb107ee193852908220044001840b00fa01fc0fd8bdf180e016c237804b049111be5d98465036a06c40db87c30052039c08e81ed04c2170c5e541fb88522cbc0fd805708c6049404244638cde19dc6ec87671d4220aa0fdcb4f03f6118602d8782885301fc075894f03f6047409e854f17da016c2b4432780060c9c03e442788ea301a193c40b0d1e012c03f824e83f7134c26584c5099e1d745b14011800601f40fd8429009a004419384f8824f2f3c2958c310a9e0c9c2be4011976606c408e8131024e300c5a9847f181e153c74e87611c32382c2308427002110a60fd8003081601f45d981b5036e1a3c231844b08ce11bc24b85a7010a19c43378e191bb211847248bcf17ca07b43ac802900ea10a22d3c1b5036e015402d802903da2f2224bc00308161a3c03f81f50491) (q (ReplayFast.packedGroup 6 0x2bb45e589e48bdf0c0c2f785ed0df52f963158e6297971e945e585b71fa92f2e1e081af1b961e942d7834701d61bc412882ce976f06740cd8028914f0f0458f43478786139c295834703a51f0e31487c2817702ec3b6c39707d1085610883548227044c5318bb7042a2f2c129876d1e4e2b5a451c8a3114e00a248ac4e70792372c3d2891497bf0ca42a4832c96a72d4c5e74bdd98d204ca10ac21513212f6610883568e3705f438d4215842a298c3358bca979f0ef41f44215979e2b0a109c21504263efa5e7ca6307522f3c0898bd906060cac19681f502ce2edc1d381bf0d3a1b3451780ad04a609d25edc64d16a92f6653183a9179e2f2c12980ad0746044c5db81ad1fee1a5c34e86cd04ea07d4550832b077e2c7a5ebc3d117ab19347e04bd38c9e345a2c0c58115852f462758dde979f2f2c2ee8b0113212f367fb86971b962c145734bcb822628ba5e4ca2f175e27944c88ff70d2e372c3d98aec976f0b645174b0196023fda05ec6a50d521b7c36980bc97670f3c6e14baf878a0f1c4f34bab877e06b434f4ba78d2e0f1c6e587b29747067c0d44b9183be27925c4cdf307cd0ff624e84e507f92d8612b82e1051d2d5e0ca8eee96a737343d94a29875e082c5a94773879e0fda2b7c56f0b9519be2f981831451044e5b08113079a2d5c1be83af03fe19bc19485dd0ee52e1626380c5013d2e061d3818082272d5c0898ac28ee705ec3b98b0112ed1dce0b3817b099e25da089cb6107960dfc1be83af05da2e040ff8df10cde0a3c2a083fb0c3e044c127806d1c5e143c3b985aa97030bb45b0837d03fe19bc3c5824696eb17241694b739a0e0d046934b71885e320a5acc3c916b123761d388dc96df0c0c1aa417f875e05fc06b81c496db1e5c3d2849696cf04540ec4b65897a13042454b638d4a074a591c4470915044e0ff83af074e2c8c33783290bba059c0894b23874e0e1459182aa96c32d5c5b083af07e62b0a114c7a9092d07ee274822903f6164a4c5c4e50792125c0c5898a967b13ac3768b3d1ba12d865ab82ed15852d7e181860906ad2d6e1e883f696b3095c1648e0101d616dc5ac85ae841b08341244b599b923f525abc3e10b01171e1ed85c696ab18241c04b5381ae0a325a7c4550c612d0626b8ef2966b0c0c59a8deb0c522d022b9c4ed07ba15ca5a6c6ff1c892d261cd862e96873884370848096830c0c6f583d30c561bea2e3c5c70b82183a59ec1910229081e2f78207065d02ee05d8fe4912b02b4646471b840a0cba2c0c39b0b021d8c44a8b3d060619c42ee871b077a2cfe1f486ff1b9e18ba59ec5810e361d8c1cd83bd07d21bf459cc7a515422cce24b8ae68e371c6c5768e231643186c76c489596420c0c2c087630e360e6c11084c5064e060c4f283bb07d21bf437f8dcb0d32074c2728894964316043b1839b15420edc5994a298a56262e6e481d2922b14ac7c081d291e31a6416e8718912b28a44c547198dfe0fa2316c1f310ad16061d7871b073618b438c817b119e234c0ff88f10b020ca44f28303112a2a82478c3af05c223c238cc71b04ae0e6c59c862d0c6a193c38c871a912b0ef45904581875e0f647e78de3018a035c25e84c30b0206d401446c79faa38d42d7462d95da1c6c12b83af0c4e0f6c0da8915036205ec6fc81cd0c5a0b5436388d303fe37c47f580d70a820a2c2e085aa8c5b24540bd871b07b6189c0d88de91bd60e6c44a81df108e0fa437f8dcf0c59245638d82570736245459cc2d50d8e2644591cdf10b2a0284318896b87da06aa48ac71b122a1d1c1db8aa0922b0e6c1f486ff0e3622544c888dd9b9e1a640d58631014216546fb462d83fe18b244ac2e10e351dc62e488948e37047438d864f13821dc4531871b13820e6c59c83bd07d21bfc6e7864f122a3f3c68b828311ba3faa48acb3913822c8c1cd83bd07d21bfc6e788dd0d3224541de83e90dfa1e944b5849713152ce638d8aec966f18ac12d8390966b0ebc10685ef06552c8e1dc82db07360fa437f8dcf06062ca431747b389ce1eca590c7970f4623fe2318722852f065414b48f183fe2c8a38dc71b11e20c0c4e0839b15f227ac1f486ff1b9e2c8447f4b3387d223fe37f869911fd23c638d8b331e4e23c2599c82913820e6c1f486ff0d321c6c47fca2f1fee264238dc71b138210ac18189eb075e0e6c1f486fd0dfe372c6e784d311fe2c8646e867091ff2c844ae471b91fe1c6c598c9e501e2298a0e6c0dd03991c6e41489c107360fa437f8dcf0e3618bc597c5dd03fe3faa38dc8ff105227041cd83e90dfe373c37e8dcb0c5e17745978a5d0e3626a2597c6ff0d321bf46e5839b1642245648a81be91ff0f741d781b30c4e37e447f817502fa3c34469811495eb2bd40df48ff905227041cd83e90dfe373c1cd88dd11fd1b761dc82b70dba3912595c20d0bde0cba594c5dd0cdd19a633486a894533fdc5144115822a3a52591c3290c5b0cbc15585dd0b2a18b2590c943160a262a58fc2f70de12c661e281d4962f045c77041b5836a0c146f44b11874e044e58081be821b044c0864b0d841605f41974b0983ea0ca2582c0f1078a1c6a580c3ed1e012bf64ae818114a12be62768dde89b3136426a417782ee05fc0144af59be60fa250bc19703c128066e683e893df37340ea49eb87720eec4d445738ae601cc78649c185b6) (ReplayFast.packedGroup 6 0x279405183ad07f2298c5d78a2f04a60e940898a7d035e2bb43d986a50dbe0be463d8aa085672b0c0f0c3ad0ee5036e5fc8a2e8147078406d895d01460acc185874702260c8c192caa106be29f2191c84707360f9c37e8dcb13ca2a8438a8ae686171d1c170811314de25dc4e58a890b920f0417c83db1c022af4108871503161a9435383170dce0d2a184c2f9076e308c380834c8567078406d8771014509461af8792819316dc4d940a39322304415981e1014603244f5839313820942159c11314fa036c2768ddf03c2028c1c9895d15862704414825187d21bfc34c8dcf062e3424140823199ce0c8c0df4215834a1bb20b4c35f0e81028e4c880c9014607840898a7d14c60b6c1dc839907d21bfc6e786990dfa06b40d581bf1e02305431841258042006c08d40a986de0bdc10a82ae814726440898a7d014625745618aa105f20d7c6138ae08147044c53e83a701b60f5c0d680a303c20b5406489eb07d21bf437f86991b9e0c5c0d581bf0c623c0405080a90b2a179c18d86f104a20a5411e823f18da347408f812d0f1213a46528e270c12192a064c95d1585028e4c8811314fa078406d895d01920e7c2b981ad05aa0fb409281ab037e028405180a902d22b0c41483e90dfa1bfc6e783170c623c042ca85e70bc20c6c37881e904a2162c14a823d047e250c52b88b71ebe2b2c1098d6b1ade10f463c41258d321bfc561882907d103260898a7d01b607844ae83dd0c121d742db839f05aa0fb40cb812506b60d64075821104620e14184830b0b7e032419286970da20acc531432583022bf436e8aae81930f7431381b31bf20c9428585a90191257606d81e10c1b0eac1768f988b0316541484325917213a4290860d0b8a192a06dc1e101b60c944ae899303be279c562811314fe258c551835f0b01258e56283bb05c2044c53f8257070e03ac2c083170d4a07542728ae8864b078406d895d12c60c925b3c30b06ad0c96089864f1a4e29f44f2832516a70b8411083d316b12a6625e8efa93670b8411083d31c01258e0ef80da8d8f372c3d286c692bb036c11781e092873ee454c40db95da298c06d895d13d6044c16d894312c626cc1cc8b529287257416d80db13d60e545b38b5312852d9e4f5839505b60f8432783e90dfe0c5c693495d95da304406d81e114c62b0c4c882ed07560e7c5d78b67035606fc0508c3312b92d9e34b8dcb12bb1ecc4f243ed98520fb47dc40c981920a5206dcbcd0226036c4ae899314ca29fc56282db17ea2d9c3ac4b4d84020254127495d81b62572391c3170e4525765e68113169a257451a8a49073e27045e78bf516cf0c5c37f4b4d979a044c5718bf5169a29f2571c9c11585036e5e6811305aa036c4c98a6514fe2b1472286ff0d3230a457140db979a0b5408980db12ba28d4524839f077a0fa437f86991852295a06dc11301b629f25a6c99115860c5c5a640db979a0b544c88ac31c8a1bfc34c8c2915c1032606d80c9176e2d9a5e6cbc903c12f2e1e783f297930bb41e78dfa97570c241ac4b3398761bf22e6c4030b992ade5998aec94bb372c3d285af1faa03ac2db82d29353039415f878e87f30f341fc45678ace14822e6c0691dbe17320f0c1e11321253e5d583868dcb0f5c304864d0c8d078651781e10dca0b747fb86990dfe27941dd876c8dcb07843728ab715863f2c7fb86971b962a844a78a5d0e2a26a255bcbc91586298c17383cd1fee1a5c1d38bca8dcb2adc3724bab870a131255bcac307ae18243268fec929f2f344f246e59fee1a5c0f08bc913ca298c56182e707a630e45764317874e30b2188c3090989078618889911822078418b832595420d7c5614317954228bc17c83a71fee1a6c34c86e50dfe0c9455b83b708dd07863b183d5032e078427686090c963f8c1ad8ac30b6e253a0f0c3a70ec604746088aed15862f3c37f86991b9e06fc780832103c20bd45fa431197560c444c88bdb15da30445178b01062e298c30d822105ce0f3c6e243179fee1a7436680ad074a0b6412983c704ea0c646244311988226445d58a2f1fee1a7436680ad17b60e941e7811d1822298c16c825304ea2bb41e38c49062e0c442758dd1191e32dc0248e96975728bc0898a7d03be2a844c882f91756298a624c3a5188b06b434f8ff6869f0f0c2fe834f092d310617383fa987f08ac1644c3b9b9616ba61ccdcb0f4a24541c286c6856f095c60c87a90d4a1b1a159c2b706d60aca619c3a7035a1a943558dcf0c623c042ca831b052609441b84c318b2a11b2616c6991b9e06fc1908f008e8330b43a0432582de0c92616c70107c50c8e1918f0098530e7c0b781be984f05bc7e14c23876e0f9a60cc3a70d32373c60c46c787921b1a38ac3c10e2930660d58dff0c61305618d80a10b2a1bc412882929757094c1d28bab1fed0fd61e682e307e930460898a7c81c3008400a80e0981f012c024832884ef0e5c13b475b8b821d6a13cc39704f116462c8848a801f006400780e2981b008c00b80de88c70f0c23186969813139c1e481d2980f0f2423145af879216ba601c2e71ed116063278d26822716046018113180b0b9c6e14c0382260f342c04645857619125fcc5a315ad2c8e276811903c2172476c8eff16451d8e3b18ac297eb193c6c04bf183e207bc1654bed9faa0f242738f9297d315142d64bcb9542))) (q (ReplayFast.packedGroup 6 0x1d421aecb0715f60d04257887685972c6c6218431186d085e5818beb08622f9a037c38907060d543138871112e22742fe8c2117fe0cfc5c740458466085c16581a5008a0d747af8c3100de10bc5c18be718263b2c6ec875f0c2e30542bd406f98621332022c1a50596085c119804518623d7c03784cd982e2fac5c38c25168e3b2a1c6c3f30c9d01be2178ba4808b06941658217046601145d68b9f17822de45cb84390aa23b2c5d28dd91caa1d7c7748bbe808b01bc20581a5059608f41198045071a13441c484cd03da069c0b2802908ee027c7ba8bc116962e942a88b479bb214a46f7456d8c36311a165c2411761085e11e823304820e0c1c48c331bb22d1c60d8bf31816085c5c5856d187a0d7462f8357059601e22b6cb47048230cc1198f0f17e5085e0328743067e3a9c61e82170ada315a5a3cc331c9a376411e823316fa06945f08ea50aaa30e45bf8b4718762e3c1a08e9904322e1c150847f171930ee1ae8657170d30e62aa8f3d1d4630841ae8657182d30062b8861097c308cc5cb4b7d9bb22f846008ecb034a2df2619c75f048213e45d84a398c5618a40f684090a9614822b6c29f08fe2d72165cbf306820e341c1856d0596315c1508a389863154c2aa8bea96972e5c5cd8ea5169530b661e8c2b08622c5260ac5290a4e30d2608cddb00e92fe61378e4a925f168c4974bf5875a0712330c3210cc12fc61dd84e1194d171e31385c697b71c145ecc72b09e52f561ee8bd4979f0ef42718fdb14fd2f3617583fa95932b24495848f125d2b26249849115910d4e26f83528c170ebc0ff860a976f109c3a586991b9e06ac2ac80a118612ebe2678eb303a52e4617683ab1f7522163b284f68f3b3ee42f4879c8f4f0f1c20846d587b222121c5c3c10f4d0de61c580030b2a0de414940f78daa03da5c4c03f1eb10a2e5f8828a96af139c7fc453b87322d5a106c53b0419156e1dc855a8cbb137c32e84f294870ef41dc83b714852dbe1d2862e96b70e8c0e047d78fae13ca105c17d04160ca25abcb8903812d5626f84e109ba278a321c0f10c852cfe26981ab070a371a598c3bb1ca12c660788b188d471a8c27a4afd89c21a5c34c8dcb0e96075409484f480a7014c20f4ae989be329a571c3a3037d2b2e7cd87ae86a70d4c27a4ac586fa0dcc1954abd803e004c0714a8983da2a2255bc3a91ced15a61d185688cdb19b42d74aa387320702544c1f1051d29fe1cd8bce94df01743474a358b2a000a4f3c6070d421e8c72149cb877a2572401c4df077a18b61cd8ca280a7014c401441189be10420bbc3b10c5a0cb419581ed02ed270626b84689347060c4c948f583da268a3ddc8f50f760b5c3dc48f585ba0b6c40c40cf819e00a23cac3af0f29012602488f4934707bc122499999ce09cc68f45438a8610724cbc18b13251a8e35181d2932713847fd81d292c705f40ba811490070ebc02680510c1501ce401896280e301c40398b6e92ef0ec40d888579bf2215c1c849639332268c16c88e892bb0e6c59f494383fe091210ec0d30439239e6e78e429007200c4cb82db11c9200e16b82dd11cd1fbe27081d48ec713841dd86e189ea1a8c0ea4643878a15922e0c8031c861fba2c3c4e107763ff2258c4dd096116061778097029211f40a944198c0e37cc3b64351812e3fc2192c3d508490c2e084878e85870e9c34c8dcf035618c40508580856713ac1e7841885570be41b741d1833208ac1ad416982ba0e420adc15b05aa028c1598e2315c60eb478b4055824a0154290416184423bb41c3415b8566388c15582b302c2056c27481690c86191c1da811312862a8456189e5064a0e6c69283e3194a1bf43708dcb19ee0d240e842ab82b62cc20b4c94302b62a845738169031627920b4c16112862a842f9811302d1058605182b3075a2d6a0adc2b307ba13b4376878f0146056c18580e5070206c4313858715c61d8c2e082c307661a246fc839106a205840bf82ab022a142c2d545878566189c05184ed01ca056c469878f12ba1b841ee86ed0362161c7e783b1108e02746fc82968b0f056c159895d09da03943c786e107ba1bb44b1858712ee0c9415980a30702180c0ad830b11a60f7444481fa92ef056c6c0495d96aa0aca0adc97705660f7427680a30362189c08e895d0f1e1bb41d9815b1bf2234c08a85d981ae09fe0bc81c482b70ecc0d8816102b609fc0e2416995860e6c0b4435186a217620b4cac314fa0edc0b4497783c2028a02ac0550046046a4b1c1a5049925764d482f48bb305842ec49439fde0aca423c205012a09122ecc5d906190ad612982b48f67161c04a820904951e4e0e285e902ce380a2d4c4d702f216a2188c19306211e266eb84968e830e6c1af8fb90e03379c3cc46dd83160d3a0e6c3b303990ade1d583cd05c60ada337c3c70f6513161e98c3885672bb426282b302260c9415984c5022629f4550839518461bf43d28ab68b5303640e344c58b520acc1e9822107c2044c53e8395098a2f3c16a876316b22e422ebca3506be28fa2d4c2b3022629f44e083bd072a162e1f484c58dfe373c7dc8ae086970e6c318429b85360d2a1fcc11516ae00a21c9c5710bad0dbe129839d0dbd0c2e1d68f148567028c159830b15850d361e982210792139c262866f06ad0c2e7d0830a86471a9435486df0da60bdc5ec82ae8617) (q (ReplayFast.packedGroup 6 0xb2c696843718de34ac0d58c910d321a840a2874b0f46069c27b8f011972080c1908d188073226c15182cb06ba10c42178d4318e6347401c80a1028a06ac0d386990d4232f43a587a309ee3c0419082028073226c1ae842f05460b2c2188c731a3a324c01c83930282069c0d28cbd19a60554043874b09ee028c3e54087810e0c5c38884168283226c15182cb06ba10bc649843118e6350c28c850b028e343c0a0826104e216b46a4414191360d7421782a3059610c46398d43028232a40a38d0f19260e4c01c8027003a005c01180590cfe1c3c20b874b09ee126445144179b9e021c780853308350e4e28c850b0896115c2d58d4886bb226c20582cb1a6e350421e8c710816186c3108d3f1a3634f42e7840b06ba33a41198cfb0816069c0d28cbb050e33421aec40b007e0c7c7a786b50f0a17ac0d38cba8597102c16586251a810b2e16584310c4a31dc30e86231aba356c6938241047633cc6838b73007e3a646ed8f4e859710243128d328547226c1518625081610241658d29086634b2165c42d087234da151c40b081234cc2168d40850b10f45b840a38372028a141c1e903d61b7a11fc3a9046b0c0c269421f85de07fc1484205877a0f9a101c7cb0226219a044c3a70d32373c5a781aa810f1a646e784cf094a3c02042c5dd02ce2c42041c96b0ab101be2988bf880af134474740458b2e36fa017c05d005d010e5d4843715fd00f626484d10915001e362821e8003000403d80068067173c33040079752011457f8033000208d45d84001800e00045d840078b0a07b429f800700862e7c315862907060e2451c8521007a2fac30e835718860d04440403d807a10c444d403d807a187461b403d807a2f9a021c001173e01140f68b150a7e161431586290a42010c30e8b1a80872c0c01ec383071217cc1a083571101001e31586290816159a000cb9f008a15e41268f5f000e2c0c58585550a523ce4587803d0002018457b857b0aaa1d8470c8045008611dc5894043808a0a8c7248af30896012c141813b1d0500f60228f39161e15543148627007a1d7c6ec8e791dce2c6c19a8c00807b14a42aa857a800f001c019c43709f210dc02e8ef0800f3d7c0228579049a2e7c003803317ce155401e8eb71bb21d7c3c88043185d00f66128eff186d00ce0038b9f006600f421e852900de19dc3b386c900ad01be0038b9f006600f4037805797d63bfc5ff403d887a14a42a8857f0ec21d7c70c8dd91d6e2ff401e81a316d100ce21e8529006618ac3148549010a15442bf87610ebe1d9c70c8dd90cee105c75b844b0be208140ff85b317ee020c0438089165a015c08e8e8316a102162a4843d0a5218ac2688629071e132426181ed0406102c29083930a9a15fc3b386770109080e30b8c42810b2ffc037c05b042d00b6016812d0109013e14c8010800f0114037823f000e2c1c5f18c1b0aaa013c6108203050a304c74e805b0ece19dc10b4285808a2c1c11f8c1b0406016c31584d1071e132426181ed0812152c1c98c171de20114583823f1836080c1428617183d0a162aa8f06840710f421b8c13182e15c451c404f808a001c5838be300b62dfc037823f18363a8c3618dd90cee1d7c101804f087a3d7c609404f8aea307c0278b6b005f00bc043420380de08fc0038c1b17c62dfc7518dd90ebe155414287911839020e016852508a1001e037823f008a18ac31481ed000e17cc165835d17e6016c75b86bd0d8619dc2b58c2b080200cc0438083185a10ec2058c4b0ef60c3c2b685230406133429045238abe079c7f4820f18b6148c2a285cf18a61c4c2c4847518ad15b60258b3b023e11dc5ae456b847e2fcc75b86c30cee17cc51c84cd0afa0c3c3bd44cd847e2fcc02d8283167600b4041811f025a2d74625847708fa15da1aec06f000e0b2c1c4838306aa010c2668bf70a4a0d7421e8f5f17cd13362a882cb1d6e37643af879100862ed21aec35d00b61e021aecb7b06862a3a021c62b00850b2e11f8045162a2c0c57d8ea31bb21d7c2aa80450af614a47af8b0a80870a145f4400780de08fc1c4838306aa01143148627000e010c6008b1a808718a4313804318022ffa021c05b008615c462f8b8f1d961b0c33b82171ebe30da10bc43d1ec1010e02d840b0c5618a431381ed147214842918217059618440218b8e859718a431382ca842f18a431382170597184462f42178c52189c21e835c800f01bc11f838907060d5402286290c4e001c51c82170c220b2a10bcc670ad6085c58a8b031e122c2a10bc56b099a085a2b5c6290c4e18445c744cd899a1d0c7658c3c899b18a431386c30cee021c019835d8c2230da10bcbf317d629bc5f34007808a319c037823f0a9a085c5f98b0317d62ffc21b856b17f6001c33b87671e0e185c5fe4007886e001c0438b2d006600bc1418be716d2013c5fe85270d763dd45f742178a9a0114633806f047e085c2b58c5f16362e3c62184371d961b0c6ec86770ebe001c0438f07168a00bc6328283009e2dda10bc04518ce01bc11f838907060d542bb8217067e2bec5c58b87086e3bc41ae42178ada08fc022821686bb2bec5c58b8d086e38c210bca8f0c36318421b8b1c80df0114126858503da0e241c18355008a093429f861d0c5618a451c85210816188c312806f042e0b2c623835d08622e0c6098c35095e) (ReplayFast.packedGroup 6 0xbc4003840b09ea1ae43a48dcb0f4a07540e9852b01d612d442982a5119212bc6864039802e0074003840b091a3a042d38086803b021c00b8689000e007401c85190a26142c205851d00ae015424d848480af2f2400b404587963d2a00ec0170756381400b8513003a0a8a01cc3cd05c63802013c0d10519008e26f8432802f005c022849b0046011424688d3117e13dc3a58dcf1f72148a011c045004e005c6068057091a234c003840b003a1024011821509363fd425e8b650236377c08c84ef0e921e9401c84cc8233137c26e88ca80c71b1c7194057879a0b9c2bf8086802f0bcc0038017079a38141bb8fc8802f3e24312809705e6144c285801d002e093c126820f1ed238ba022c0570a32142c2068409008a001c2058e8080bb0eb47dd4057800e102c206848109d6204c2058007090a03ac206848109d2136c469856509e60f243a58dcf06b9013e050814e800f15f400340278a32142c2d6401187720fa2003c5b70a32144c2e583750232001c469881311b20f2435c40078a320dd4003850b081610342048011004e3bd4022c5ad08d1009e00383750a2614642e5850b081a102408585eb0b81004628985190b960dd408c881311b2001c00882c7058a0afc5ac4011881610342048ef508d603542ba88d2800f0dd428985190b9616dc003862511a600442d98d4680230464205840d0216120c26d8bcd004d001e46985130a32172c1ba81190b6e102c20680070b66042c24184db0022009c1e682eb1c3e11e431483c90cb9009e34388d280230dd4206840b0a32144c2e5810b0906136c26584c911a6142c2d581190b6e009c28e864f0c360f34175801105820174279401185d60f3416483771fa1001e02285190a26172c1ba829908160044327861b0c42015c0278d751b5a36846c8856100d2195c1a080070e3d013e14c840b08123a1c0278d951b4e363c6b9852906821b2472f821880af144c28c85cb079a234c28585ab06ea04642db840b004e103428e82c505760b0424180570996136c277805d882e0eac147839103fe0584186404f809e10246bc8d6d1ae235dc2e78661198a1a3c02e806718fa068466d40118532102c2048d9f1b5236bc2948063002235ea031c553058a32d40318e88808b234c28c850b0b560dd435081410476193c1ba84090c3618840cf8d9b1b2e36742e78527081610246ca85530a32142c2d58d9907fe01120cfc3e106ea146428585ab08160ffc0cf8da71b42368c6d285290aa2173c022c7b5115e01142bd419f86ea10bc6d68d910a320dd428985cb02320a64013801d043635d411088c9033e12bc671421b8aba01a410d83410d8233f41b1423b881610246cf8da9085e36ba0a0c3750a2614642e582990816102430e86251b3e36a46da8db308621574643823b048609046bd8d8519d601a40a0821a8d43123c45741bd82ce02840de468789e61d243d288d90cba3f54343447980721f521bac6a10a2614642e584790b6e12340ef88d309ee1d246e586a305961ad440b837511061c5446546b585961e940ef88d30816103426f863907862d5c3fc837598060dd2351c40b081a22745ab87fe8d43234c24685130a32172c0ef84f70e9211e42db88d90816103435c8b570d0f0ef43fe467f874609c40e0462980721fa220bc749082e1d2a08cc40b081a13ac08c84828c230eb470245eb8b5a27022e0c5190a16102460685ad08d916ce3e88491115d15fe1d683f28afb08544694577820e1e3a1c0c4e101e20e022b8c39917e111c61cd8bf0859710241658d32842b021c23882150616146428585ab0812232445f889b102622bc26e849d082606bc2478fe71d5e34bc41b844f01a232422b6c3d10ae1157e3268f8888e30854185855f091a11c420488c9176e1f9a2afc2150816103427484990902120c2e480eb0abe137427887491b96204c38a81d5078a0eec41f86e51085157e405884b09c20e061e286e0842b15d410a856d0936232426e84f10c4e13a42af87491b96204c38a838100721eda2b6c4e90816007420680231cae12021c0c7530e0e1d246e584e907022c143fc86e50eb21ff21c0c3810c361824711883e87033b6442942158f1e15dc23e83810aea13a41ee82150ada226a2bbc0e50c361d722bac7d10926226a2b6c40b081215b4642842f086e32021c0c6250c3a0e022b8c64d1f8d15b620584091b2a0a146d0456b8e521d322b3c76507cd157e0d884d70f8912ae6148737095511c628c850b081a102426b80d308e2169c2d6437585ce0f34285801704420fcc1178375041e0d5c30c82468a9b0ea429f454b89ae3f622a4c097035110a618183d7085115166f981be8a7f0c0c19642cb88163504165842f1a9914961e3865c8a473c9c43544cd8fb61fa424b87e0894b1d2c6e78fb889171244653445187ae2d7a219c49109e9106e26f8fbc882f1e946e7835d1faa17021c9c2e31c190d764588e4310710a8e5c88e2e850f1dfc34380f8840712f40e441458a9e1e420a0c26f1821028e27083c10d45021e3f38039881200e42058d2911360a8c1658d2d014613dc3a58699099e10dc63780871b9e156478085dd1a320694667828719f20c840b382370466342c161832f04e2208a051c0390812102c694889b059634b421b8c6f0146025c10140a387da22e2043c0390812102c694889b0546))))) (q (q (q (ReplayFast.packedGroup 6 0x2a840a7891d01760a1c53482931386138427987530e0e1d2c6e7816914820d2c722859505ae087c50542939542053c48e83f7151605a452083b906160424552864f0cba200c1528cb2850f053c48e8097153617a455080bb07ee2a2c0b48a410772053c48e895d05aa05240a980eb021212341434169829e2474174810b012e02ec0a4414f81760fdc545814f05aa0b6c16e8a411416095c0b483b31be20a4c5528a690b2a0e540218aa0829f0fdc5458aa1029e270c2048a950e2e1244505843b077a10ca21dcaa107ee2a2c1cd888507d1102655083f715160e6c0a789c30176135c20483e908d21c142ca872b1de6123427b4409877a0ee45528b231481053e1fb8a8b07762a8405d839b08e211a4255848d0b2a2d0454a4133892613da077c1091ddd03661ec810703b102ee07789c3029e0fdc54580bb05b60b5c48e80d1141502ee06c8a9507ee2a2c1dc80a1026624740688a0b0b4602ea0b1c5b7090904ce06c8a9507ee2a2c1dc80ef13860284550849102661e3c07581350d161c0c69c413387ee102454540d9853203bc4e183f7151621f426b80d30d12036417a867d17362f4c27683dd0f1e0454223816281df028455083f7151613840778483123a0b6c0788b190d521a2c36981350266124421d8a0a890703bc1fb8a8b01a2034c5058a9505ae0eec235c5a308d103be55084e108d6135c54a80ef123a034450586651c8503be1fb8a8b07362a8424880ef17e20b74505446b948211ac25a891d01a62a5450584831542138427944b587ee2a2c50582dd096a2a9455083f710062a2a25aca0b07ee2a2c16e8397154213841dd84b5152a0fa437e8dcb03aa03ac2e484e9088e121c2468470896b282c1fb8a8b05ba0e5c55084ab89222fc2235c5a70d12247454a80ef9542124452084e107ee2a2c1dd847109ea1d8c16a874901d6105c3d28aa50c7216dc07743ff85ae1e621fbcaa107ee24747088a9507fe123c54743ff953611ac4e183ff09563f3c53484af9f3a3ee2255c3f7123a384454a846b13860ffc0688fe714150fde1fb84af154211ac4e184e709e611ac4e184e7095512be3268aa489571d246e58b190c222902245c3cd1809120e473874a89031d2427943f7875a0fdc1e68a41076a0fec179846b138624740788565154111ae5508a9f08d611e626e8e5288d7373c54d83cf10fa3ee45348de51e4e3f3c25e8a951ba21bb4721809d141605fc14b413384a60f141578261023a0a6454582f502660ffc0ea4133872e084435286a90d961a2c13a813303ea158a234c39b1f5a0fa221dc689152910ce1dc8aa50ee2290220ac399015a23c45ad42cf89be0b163328fb8850f1d8c4e1411184ae03140888fd282d3095c2e483db0c4e0b3c08b8111050e189c1ed82570b920b3c08b8111058a0ecc0d88fb5123a1b544e18e2302d2073454a841515410b161ca839914d225b4143ca290589050614385bc81df290425a8a8b04ae0b3c1ec89c3025203bc27384f50e921e942958dcb1b721d2c3998727077a1ae40d7887f10f62a7c0c384ad1d5e050454d441587c212443b18bf101d603c416a82dd1482282c20b84151549105e2e4881a882b18d4327440d8732151400b440b82ce1a64267440985b62a941de839b1542137c245435182160d420b4c62702d23b620a7c1df1481050622184410bf205042de8415029d0ffe2708aa087f30ef4208438d82de12aa1c4c5c50b7e00f2016c43b00590de61a1833f1acd0dd666f834119ad085e294805b1ee6085a1b7cdd106c70dcc0e541dd8a1e0c0c288850703b9063e16e882d1fed05660ac83390ca61a440c74093899e024c0d5435d8c4e0f740b1430d893a137425940758a66100403a81fd0bc6166a003c0071ba505de003817685d7001c3ca42cb800e258a163c00710ad0b1600389768093001c02442c1800e0fe214bc007052d0afe00385ee8577001c3ad41fb800e07ea15cc00716790a8e0038b16822b001c08a410d800e0432147c0070b8d0a2e003860e84bf001c12f424f800e2cd211dc0070515049e0038126842b001c33941dd800e1bea03ec0070c0901b60038fb2807b001c2904029800e00a201bcbc70c3600f45e3838907060d5c000837b0c420cac5cb8b93173e2f0401b834114d1010e26f87d6807b08ec2bc800100fa093c03e8043054608ec03d8579071e0e0c03681a5012e0a3c10a81dd0079085610a8b9a851f0a8c31586270add01f611b823b00f600045d48b9300fa2bfa021c23b00f60a3c11b8042854701ec26884c9051e0aec15c428f978e0dec1c186270719090e1af8c22806f00dc5cf424193fe168c53b423b976218945e34037863e2efa016c0370e1a00b210dc31904330dbc37f421580022e4c5dc8bb10f0e2c9a107c0011725057e0af816306e607220dbc3bb0732070434c8afd0e3101c600383d304ae0c0c6f581b5036e0de4607802900e230fa067c38506ee0ca2061c0070186033a102c00701961e6a003c8d3042a001a00ec2d50989001e44d80070039067e16e876c829f1ddc32c41418aae12e42c684a9094e16f40aa85cf0eea1c4c32a852d006a117a08cc6530de1021e2308765002d015e12b82e5059d015616a82ce8073161c2da82a50cb9007632782ca802f0e64102400791a6001c10a88d8800f015c40983c911a6138401c8017003a) (q (ReplayFast.packedGroup 6 0x326c6a3805b005a108c699401b884a07bc68383b907c20a640f6881100360b541ba829f06aa1f8c467847b0fdd006e408811b09d2164c0f88bc7178a07cc1c881ef1a0e07b46798bc307720e6c14c8d171c8a1bf437f8dcb1b9e006c65982a70de22d2418c812510d1006e23e801b0276351c5a78c9a823707bc68382990a3614542e588d71aae0a841568b331c89006e0e781ef1a0e006c01080eb08fa11fc08d81d51a8e350408e813f09c2125421a8c76824b07b41d8840b0fc500ae0158d5700560dcc0f283cf079a0fbc0018005024a078c65641e5805607bc680864f07ae18ec6aa887d06823482015c1e5005618f432741e58a3614541e88e7c800b146c28681f103da0a340028a888057146c28a81ef00560af42e583d70c820792015c1ed19e60dcc28d85150a1a07c400d80e904c20a3454485ab08ce112c2328d331a8e00ac2168e3f1a8107960f2887c890b38fc24244d185f21b72128c3bb04a21c52091c399077613842b883e9024627ba1fbc3cd05c60fda266c7e31fee20d20f1c1e31021132e1de8ae883030e7c0c044c9877a0ee442a43df90de0efc42040b187de02c41eb864e81630b541f7851b0a2a39c417780b109960f7c31f888f0036008408d88110f9a132423844cb87de0f6c32740b1911221e43e4811310c60d7c17087c9101a006c010811b01622132264c48d1d9212e624888aa896b10ec078866889570e64241c3e90dfe1a640e0435783de07c40f98b951a0e2e5c7b743278c120d5a118c7e3090621a41f68231062e1d2c21388b284630fb41cc81ef03e608c44178c23100a0c9c4394231873207b411886fe89071f8c43183ed11690e362f4838c88170e641f4840b12b911ee1cc86a51b960b0c37e82d507d10cae1d7832a871b12741c6440b8bba1bfc205832e865707cc0f6832b010a0ca2237c35f04370e6c3a2862e83cb2dcc6ae40e98006143400a81ed0436176c47a837901d20c3c21181e5034e0cba1a4c0150042037c3ec87bf112a20920f2c1ef03da187c30a8d691ac236046c68d83068214dc01f8f4881d3000c10d85db06f203a430c8d1681d3000c10d85db06f223d40f780e903420d6c1a481e50f7d03a610d85db11ea11bc0018379034a03a2237c6250bb510ce1db83b908320b2441e435783de07cc1eb8356863b06cc18e441987760edc3fb42c983de07c41ec82c8863b189c1ee8df881d336040f781ed19c235a46b08cc900ca0cfc18e803b01d234d46c686151b150de6447826d0f990dd6428883505ae223a001c1f303da000c1b9841906561e2c2ed434988660d241ba8cdc86930d241bc8d62886735fc1bc8cde8833000c1e5887d0866106400183cd076a21440d7883510d20be41d082530df21e8c5b7443b89c22c62219c003079e204220cc8690bd222f2204c69f1f15000e001837b07e5070e0e1883484e713cc70a8b5a800720d400183f28387168c455400391ea000c1d483ad07f6176c30f8869012e1f8c00a81ed0042037c3e68273015a070a139c40904e609c46af4409993a09bc64f42c9820e0b22001c0031bf223d41d683a90a3607bc00a81f103da00842ed83fb0812187c33a80df0272344468f8ced19fe353c1648cab063e0a7c41d44098a3619d40f68c951a3e0fec67680ab0c3e207c18f8d4e87ef07c40f983ab151228d41c840e18a3614340f881ed01c216ac14a411f863a047a118c6991b9e0c5c11843558a36143434483b30b562a220f2c1ef03da009468b8d0919ea339430f86191a26079468a426d85ba20d210dc09711e907de41a8e431155078e3e680f110a105c61db83b9107904b61dd83bd1029047e18f8b1080e71b7c0b8402583de07cc0f6811f0bba04b4012835500e60684197407380e621a2012c073025a01fc08f85dd004a07b41e583d707aa0f4c562885910da1fcc136883b103e0b745ee866e8387322418f8c8e80e704b40d281ef03e6047400d8327023e14540f181ed06aa3a4c1e58125038601cc07880ed1032210416e8e3f1092086c18f81f719ee333468d81870b99086e0f683f680e707b408f811d03de07cc749835507960ed43f587fb0fe201cc10d831f07ef0bd4672421b99ce2e7410d846e8387329418f8ca0825b04740f681ef048a092c0f981c305ea0f4c09641c383de07cc1e5812d8c3a0d5a08fc11d03de07b409683cb07a6070c08f81ef0c2e06941ad41c385ea0912096c11f03de07cc30b8356823f009408e801503e2006c0f981ed0042325c5de8d23177e33bc06f811f02ee0fdc689812d0722070c65f831d103e0b7442c412d83de340c1ea83d3024a04b465743f78042005400d811d004a325c06f8177177e047c69182f503da33bc5df8bbd03e207cc1e98391038632fc18e886884db1fcc078883a825b1eec14f8840823f06c41fb4025804a20d428d850d03da16b44cc40b181e23292012c025106902ae0558ced04da3442055c27304e23392012c025015a1f8a012c40901423f3c0d880ab0162009428f81ed066a34d45c9843309ae1064635811f025a3284675840f088e11ea219c85d0bd2227a20cc1ef03e6135c34181cb03420dcc1aa440981423f3c286851f0be2146c0f68cef04e616b46a743f787960eb46fc4201812a08041224293925e23f2143c52f03a505a61dc82d70831053e1dd82db14022c6205dc3f71516) (ReplayFast.packedGroup 6 0x6c1aa80e88007006c0028027000500163f1888f002a0e6400d81ed000a0fa437f82c3003603a200ac0690036009400a83b708660d2413687be802b006c001806f002a008441387dd10de0f041e187fb112615dc03a837901be2252037c17107bd009600d8003004a0c9c03740758036000c28d850d002a07b401085770f720de406f85ad01563232037c01b00de0ef409684c905921f4a037c01b0f82224c1e483c70ff60b24420406980de01a4447406f80360ed46fd4069876a006c0028b9b00361f8c28a850d0a3e07cc0f68005058633945cc86ff05d60d9c08f886880cb0ec410e405b872a094200dc06500b601a4174888f00362142033c0d309ae13ac084836e80cb016c1778069111e01a402d80650a1a146c2d6806b0fc60e9c24c82d500ce0284327830b064e1064241406b8932034c5a040678a1a0054211846c80cb016c179805b05de016c3278065111e016c035806703860b54234406b82121e3c327406582160192034c2f300b5019e1dc83bb0fe101960f781f107b62dd2030c4e1029d016e02d839b074a223c176883480b7233c3e6851b0a1a07bc030888f00ca019c0d883ad0d12016c2d68025106a235c43e84df06ae01a46fc83ef079e349c5b98811067e3a7a034c3c3041e2bbc5da8269173e0d0419b8e7e80cf0184447806705da1f8c3e680150042037c41a80ad164a2c9c6fc83ef1935019e3f181ad00c2223c3e6851b0a1a07bc00a81ed00420ea41d588690b5a037c0128835099a21f4056869705f232546448c8f191609a419e86f080b706c41d6805a80cb1f3425c850d0a3616ac16a81f103da01940d883ad00b60d5c46b84df09ea1d2c3a68dcf0d1607dc171829510a2028409a83c7055a1ae2032c8ab0fc6279c41a83ab01c101863e682d500c2019471d88c480cb1f34249889880c30f8428d85150a1a0ed41db83b9077a0eec43e885111ae20440128627036626a41458231076606c43278627063a02c46fc40479b961e946048faf0a5500fe0aa805f0ca100ee02f80990b0500c60238d4b006234c401d84391a8a10bc69f803f0a520ccc0238d4b006234c401d843d18ea0184678823d1a2a011c6a580311a6200ec21c8d45085e34fc03d8d0508ee0a82030cd25007600c469880471a9610e46a2842f1a7e00fc21e8c75034a069c66a8cc10dd21abc6ec8f3d0261014610186ec807700ec63a80471a9600c4698805114de34fa028c03b18ea011c6a580311a6201ec10b8d04807f011c6a5854f00d100ee0238d4b007e34fc2a9803b1a0a08cc6788d2500a23cbc0d0405199aa019c0238d4b00621a3c698403f826200ee01d8cf1047a345401f8d3f00a236dc6584051808e352c0188d310a5200ec678823d1a2a00fc69f871d1aaa014423e8d4480a3011c6a580311a6214a409c403f807633c411e8d1500a200fc6584051806234c40238d4b0a5211cc0308d450f0601a201fc03b19e208f468a80471a9600c4698852908fe355403287828077011c6a5803b0ec2014201dc0311a6200fc0238d4b1c32382c16f82390896098401d85091aa100ee0238d4b006234c4294803f1c1607f411c8e1900d60b7c01d8d150aaa079c03f84010e5a166c22b80751a8a127c17d85d3028e1a3409b892a80a300c475e8d30805f10c40174031825600c47588d4a806304ac0288f551ab234940d18c751ebe33c40188f4f1c161d847d88d51028a355427c8437087e01bc69f41a3834604ac7aa8d591a4a149c02882370c923d7c7d88d15089633c46a8826f063e07e43598e0b0ede1d842d284fd0af5068e0958f5f19e234146928f551ab207d463a80311e9e068c3578cd51bb23b2a0fac1a7025704ac0fa8d25008e352c7958cc083eb011c6a585530aaa34fc098c07b1a0904ae7af8cf0808f18946ae403b808e31d401d82851a7d019603281a519a9011e03f82d503ea011a037c4751a8901a623a8d54807707d401d82d5008f0844122403b8076091c2b08069008e34c401f842d1a8a349403786bd1c163d3c14f406f9d4e198c6aa847d1961011e12380470a7a108a01dc06f007631d2037c031026235140378c9902563ad2098c03102623ad2037c031048e3d5c69885371e1e1abc385806f1c9617546a8826108961422123c2d503ea084412342a19d4a32c201dc03b15e2352a09ccf110d6100ee6db8cb1054232640208f0f02721abc3858b891a623b046a8853100de09bc692803b03f2330418f8f551ab10a8679a8f53053f188c6ac428585aa07d41088ec5048d06860d08cc08427076c0ec84bd06c508361778faa83cb0e646514125872a04920f1c4ed06b9073e21c828482870eac1fa413f817625b209dc1e7042502f61df80bc81ef1c1407b40a986d202a2092c35f061103761e982be80a7150c02940838a72083201bc3bb033d00b62b384f2800b00b400283ab05aa2a240f881ed051a146c28680dd006d016e0f881f30c4e0f441c8403785aa009e0f881ed07560a340508a890b2a020c3f14005806e00b4447800510a20b6c3e6400585aa00141d781ed03e2009c118403780b6223c016803707ed037606e85aa80b7016c016411b87b60e4202dc05b0fc60cac118405b85aa0d52013c3b3004d00b616a80e8805716bc1528fd4803707bc68381ed19e6143400a801b00560a841568d17196604fc09d814318ee))) (q (ReplayFast.packedGroup 6 0xae415e893704c22784575844b0d1226345c884e70792297c4618a9f01e210ec33c86a50d5617ec2fb8dcf0f5e3c042ac86390a5a3b1c2c4803e857b24dc1e8864d0ada056c4c68e1d13c2138452f8a2b16323acc7fb42b9879e24dc03f85a9131a0ae41e78dc3057729ec1f68adc85730bb45158b0115ba17741f6871b14f50a06326857301561ecc03f427d84fa0a041c8426f974e2e02057c93715ce2afc52f8ad5092209bc4f0843b096a372c0578749131a008c2b68aea84df24dc573849114be3f5c51582b9131a02bc5c0826f0d3203ac3a5878f00462baa15cc3cf00fe0ab60bc80d717e90aae2de8777053d0a9e1de83bb13c50a8e300872f0529091e1dd8246807f1dbc14f4009801200fa01dc0090075024e00480928277002409d400d80120032150c0090ca10a7e00486f685370024282429780121c4a14ac0090e410a2e0048754850b002432f427f95aa20ac515426f87d606aa136c2ed00b909a63ac8a7f14c1096e1db8a3c84ab184c3ae425189222b52127c3c7055509262748ec8848f0edc4df423980120e941e484f50d721d243a587a51b9e14ac5b786310b9e155c29685990ead08de1cd8060824706dc0918233824204bc3b1421795d60adc4c6421598321d2a109c3c9035e19bc07882530cf217cc191420f961a01fa0f0c64d03c102760bf8fcf013a037a102c64d07f5006e0bf8de51f9e05ec25f80c501be006c1be816501c1080e35286a70dbe1b9c14d40ab89d202aa0fbc6990356028430540ab8c8e180c05540c7818e037a0fac2d71c8907ce1e481af1b961e941a386f083e30ea40f6c30309a6069a0f1c3030699077634b87970cfe15620ecc3c90a76118c55141cb876607fc5b08257145237c40bd832f06520df418283070a822d6410a823a81f303e43428254834f1a943d4852b181217cc0c1804482e3043413f400991a205c4004418d8d2e1d243cb81ab169e13d20b8c4dd118d0026004817111a1053604b814c82e3101c20281ad1d5d051e27581090263126476441298bba14fa087c39903161394143402189c20e6c1dd84f507d204a40ea4007821e001a004c009118d002e72182d70e0100263f281310042051c46887cf11221374281800b0012101c27f84fb0a02100c1cd81f7046613cc0fa87490e961d4c39c8dcf0e0e12c425986310eb20d0c0c686910d261a5424487770f1a16942ff84910b7a3b5a0a3c8d1028e1f3c45684dd17ea02840f9414782f6080c0bc8401080e101426e8eaf083e2e8209bc19303320432010c131028e00840b9817902ce1004203813709521cc439c817102f607b40bd817302f2059c201830d0306085c1188212826f22dc4038231046e1e3c43a88c10bfa04da010c4070806069c45b8807114213740b881c500420ecc0c1883109661cfc72141a7834e229440781dd019602fc0ec81cb1115077620084071f9e071443283b30bd220cc2538e590b85076620084050142032c05f80d101be20cc06c85a3109e11743678fe4834f1374203840302e23f3c0e283b303b21cec25981830042069c3fa41d98802101c3998dcf094e17a442f8e43104105c605080cb017e03440b880df01dd05c620084050fda05c440041cb81be07720a3c13109ca06bc2008407080a051c7e7845301421bd439281f7106607c4452414789ca06bc0fb88b7028e2192098c4d7040a034c6f2854b0b5205cc09881cb101e078c45b8865035e051a0e5c167041e085a098c1cb06e608c40ec836f032a04c406f4231820208c211bd00503f208c607d8024842f101c403879d0fe9081610287c71e4e069c3de4205840a137410b8231100e3c9c34485a910c220c41d08233043a221a119c407080a0b74757836d194508c6102821709ba1a2479385a90462100411981470bd22e846ee8bba8467216c10e87f48463101c20284f3034e3abc3a9882106da1c1c0cf421d879e01fa10bc205041f06bc26e8405080e3aba102cf27040721940d388b683f70f6403781d883c7135c27184e511aa203c3c784470b52078c03a41478802101c20285e9028d07e6080900283ef101c20281af1d5d04de26e8407080612c409b866706da3f720fac39b080e1014016836d1d5d07ce2008405092213cc2b5845883e3168c22e41ef8c9e056a098c4c7026107b60d3886483cf1d2421341dd879e006c4944137880e100c09b41c787ba01fa0e1c707002d069e20084071f72068e2f48e5a826f04dc7b641a1830603ba0c0c17301c105c672185a30f3e1ca422e415f8d322e020a3cf8f097500f61818bdf007a3d2a039c3bd04a60e5c03941459b961e940154139804638540c04137880a101c379413587a63f82098c10d1e26027a096c2e1070d009e2c281ff1b82020c124825b0bda009a095c4df09c2277a003c4eb088e135c03a812b07060dec3768007039104ae0d8815f09a9049e16d8ca6823f163c2c8400380060e2208ac00303b901c60018070821b000c10240c38006030a003c003000d03a600182ca8093000c02440e180060b0206fc003052d037600180dc8163000c15d40ab800607ea03fc003057101f600182a280eb000c08a406f80060432036c003049d01a60018126807b000c03e4029800601b2013c003007900960018028804307140e38373003712f43764005872a132a001c005000500561e38dd4800b) (q (ReplayFast.packedGroup 6 0x41c0c88195005209da081c2e504420c44081812c848b0ecc04b81f701a2071410c8173004a0414177814884130ecc22980d115c20bec53e4027804e1b5a0e8c5a701a212f42c0864a82c32bb428480db1aa62c84531812181b628bc16b83b908d103f630481d1012e0ba40b0822106220914090813501fa0824012420186162792081c10301fa0804012408f85ca095c0474277812e0ba40a4421f82ea05f4012408f811e0baa02dc39909ca1c540c586a5175e1a640b38aa30142087c53e805b05f20d7c101410f89ca09dc5508715021e11ec1af81ff14f909de57083ed14fa0ebc21482350661096617781ff0571086612c80fe83d707a40f586f0801b196c00640cf96da390a046c105011902160ff8df1051a021406741fd877a1a5c34c81450e3103de18d86f0816f06bc10c85a305ae094c1cd83b90d4a1aac3658dcf0dbe03dc13c82770b860bf407a80f3016e14d414286b703f908661dc835f05f20864176416381d6058a039c2d706be0be4039421f875e0bbc0ff8df1043e0a5c1c282ba86f30554049411b83620ecc08d437584d224021b7c3c70f4e1be42fa85f905290db61d48c7a86d30c2452f42c985921ab2104c20901610a5632d829486cf373c5948b4886c70ebc11a415f89e6057c3a5435d85e601721abc5b715310d56721894c86931bf40ee876c80e301b41c78070868f13845ed8036868b12447f3434187a639ba19fc0fd0206009219ec37318310cde1cb893e831b0e9c0c643338922241a198c18316c50cbe26f89e88657390c4cf42df85e63eea150c3a705410236046815082e3124449e410f8782043a009c01302e106060bc818085930b7c08e82c882430f4c0904329875e3eda12ac3bb04a904b612b812c822b0f4c08a40f7872e03da143c3bb050d01c61d78070864f0ee41de890886470e64016414389c2394a05ac48f1551029e78085cf0356156405a80a70b2e16740a1430987720c2218ece4314050c667f38e430b4612dc22d430d8a12168c6a942e184a60b82184c2d708d50c1e1d780ae860b0b5405742fb86be0be43c942ed872e0ffa005c39b00150bae0148df085c30e8c0d682f908110b7e52582d91425027e6e8837f013e0dba165ca151fae2aca164c67d05ba27da160c39b00590af63a580af9b9e3ea405742bb8a820cc215cc0cf1be10a9e2ac863105430e844b242979f0a0a42146c1ff11ee37c213fcfb11c8d09a62488a5284b72f643d74053883a151c02942518e96094212ac3bd076e2712128c46113d1004616d801084930a8433d4247862e1d2a121c4910701086e10d89348467236c614890a8437238c1f689108237189c12b811a841f138437041fb89222ac20e5c35f005906de1de874911fe1d4a0bbc6210659027e260809e811f0b840ff808f089900867dc87970f421e8c6e5872b0e0e0082093c395024d035e1ca8242818b031406b412f851a0a4429c8f82824308845b34117882613c42b5845e81af035c012409d931e30a456f401595ce027449b8015022e04bc0bb82d5079a15fc4c68fcb13c204845754177926e005408b81df025f297c16c8a2a822f2b9c08b809d002a24dc0bb83ab05aa26344f081211f322baa090c4e107922bf40d5812f024219b20bbc3ab05aa2f2a08bcae7013a0ab410e822f126e1a2412889e109c213d43a48dcb1632297a088c39b062e20ba04ec0150492027449b8abf15ce26344f08233036d02760dc8249002a0b5449b820f048e09545158abf07362b9c4f083bb09c2044457581cb16a629ec09f835f04360f9c35f809d0df9044608881b907b6105c3a385c91c463b6408b813f0c2638042f9861904222d34092817714f5070e3a58753062e070a037cb811c2a008a028c3d904ae0ecc0fb805103f601bc06f8b851ba101460c8817300a1095616e8abe849324dc00a81df048f297c107c2db157d01861cf81c08007000c12a401580c20f8400a406195ce00541cd820f00c22d541538ca2813b1e94296841b0c72173c2ab85890b7a1dd43bc82970e5e07a440481f30c0101861078015126e0274030420f83be018204ec09d0e8e091a04ec39b07d20af437e8dcb13c211c4270848d03aa03ac2e4824880c32b9c00a89370736018400a8937013a0bd468b864f09da377c13f820f000e0b02107c3b904b5027600a8937013a09a4382872b0571027604e820f05762632107c3dd00fe07de1d985d8813b005404e84eb0036377c4c681ff1486102a04ec0150ed21e3c04e83dd03ee256c1dc895d0bba083a161c03f1d8d018652f806113c10b064c6841514550afe4d885e913b50af61cd825117e2278215cc46115d507de49b8a5f07361d641dc86ff12ba11a457a85dd0b2a059c0fb42af89360eb43b983cf17a213ac03f8dd102f202544228bf50982012c3128b4304950a8e6fe8fb8818f031425f80e101be059200ac015018e2afa14dc2e3156d031e5738937018e077c30889e1145626342709000842f18cc14d4143850a0a6a063c3cd07560b8c0a18bcb0afe193410b89e0815f1a6459f400789d616a426b80071dde031c1b7403d875e06cc181819707aa401459b80e9007900560578abf15ce24dc15c82bd13c206bc57584e707920afc51583a514be230c078843b04a619e435286a9002a1b7c6e786d30b7616e42e88631055e167c1a282a2857f) (ReplayFast.packedGroup 6 0x1bc419c8a9e810b3c9c4c68117010a28aa08bc4e117b607d2070c1590de101264e682d7133d011651b803b8006038408b803b0752299c26f804508a60bc44af80af1ca501164d58a670752005402281ed13162902022c01513160f244c985650cba10440c180eb0b6e17cc02289571bca3c9c24d8a98807726ac4fb804914ce0e9c0dc84e102ae13cc01d8a40807b059c01e404992be3794793817b17ea028453383c9009212342b2865d01d60d5a0b6c33306e901261e484e109ea0d4c3a485f31b963024529818306320114024411797ae03860708a4b022e05b4229809112bd05b600a816d084e0c0c1b3874a82db00541dd84270122264c3a5818b1b9e255c5978b48810b03540424029805202120b0c39b075e09e427940e181c2045a09bc17b1f9e04dc2a4411987760e6c27081af084e16d416089930e921d2c0c581871b9e0d845a4834b0dd6177c133811881c3292c1dd839b14be038421383030b6a1d2c34c8dcf16920d2c2ee867113ee19fc4af415789c2010c27987490e9607cc34c826b0355045e00189aa8213268c21440fb877613843a4874b1b961a6407d40598492016207dcdb903aa36ec0b68aa281cf123c08b40e19326062c52040959bca130c0bd81b107520f2c181805d04fa3c72048c3af0736138427985b5060a1d2a026c05f06f206fa024c9f30e2a27b201ec1d303061522019c4e11b96301c6dc81d50a7610340c2803280771d2c3a483a907960c0c11a891512c100ce01a803a800703840018a3702ae292a001c003056600f2001c03301c2000c5e48a708067000c487803d0006005426e80330091012e2488a7680932594024849314e901267ff89fe8067001c284824109d60f3c7e38ddf043a05e404a8bf50096013424d8ac90c4a188430d824b1b32364c6658dab1b62354471081cf006500f600180e114e1006e5b78f011291000e00d83dd084a00f4001801a807b006c5ea801b05ea10ac2b983dd108e01fa00dc0e100360acc5638ac101f601240d9810909d61094077820905220df41b98383032200f42468091181e039c22484870a2e103c26c403d957e2b2c24b8a8a8037055c0708ac70036005401e8a8b0bfa1e9a00dc01b1246137c8008a128037006c0abc3cf1f820874310871a803725e4793801b02ae0b2c492415782f61b6425e8ddf15823c9c00a801b0296193c17a82c90a12362414981fb09dd052e3a4874b0f4a373c24b831d1505051e1e38253074606b4213865d0f4e010c3a4874b0ea616e42fe859f0de21a64141836f02ae06fa070c0e102fa28da07fc5b7028d0386122817d03f203fc4b28013821213ac21280ef06e606440ca810d0026027c07040ff94ee05a40b089fe812310941bf80ef029603fc04840e98d32373c074417d82fa091402480fb06160ae44ad895712b225842fe84970f56199c0d08680857310941be83730572297a0fcc291048903ee802819703f203ea0bec245061605f215dc2d712a5082e09f8497131905f60be824504130ebc212820906fa082a042c2ef01090a5e1cc84ab08d211546534291821213ac0778195052105f6122817d009337947e780cb017e01220bec245021213ac212832501de0df41b9819505220a5c0be8955145a0ae626e84d31ca505f64a984df1456282c0be8a20852f042427580ef032a0a44212837306fa07d4382872b08c20a5c1848982852f07d426986fe852312642d88e611d9103a633f834a815717f424b873d0d01000e3c783dd015601fc0748b0d165617b4001428d877a1052122c245146e0a4401e801b075e00544af8a41076e0a32148c90713ee20ac5298f2712be10541de83b714ce10ac5204245802a091448784dd04c70ee416d862c848b091400a83b9075e006c13188e1051b07fc20582d5057a109a13cc74b060a328a0bec4970f4a0632055c3dd02fa02aa0e3c3b90c5905f6595817d038d09161cd83b907c20b2412283e884cb24d424b891884c70e6c00882458e0a1cac118c427002907f626f82db07720e5c65141db89ba00520c9cb1f1229016e179805b158503de1eb860900cf064c5d5405b94fa0bbc0ed82e900b6019c5178a6303ea1bfc6e786990dfa0e545178a6313220ee412981ad1e0203dc26741db85aa0ba41ca89eb0b15076607580a880b70bcc02d41658332064c0144101812e054a06fc2f11f75012606f84bf097a1bb40ed837d020208c40248164801300247a240918122037a015c7a90d4a00aa045c26504ce098c6478d1f0116339a0e8c24f0f51070624c8153011a030a0b6c15502da00ea098c4e902161724098410f8412024408740fb81f6025c10f81a880b7016c56b412185d2253a02dcac30242016c4f281c102c3025c0b041c181b60d2c3cb83251671048602d86350c9e04840e0810302ea2a844c881d103b1070628480db1aa505d61d981f701a2071413b8173067d048602d86350c9e298c1cd8121048a26440fe855b038218c417780a10b2a115c1488e371a6504161778149043200960828024811f023c0ba832884131094077837f0322065406f802901fd08061de878883a30284085827682c30bbc087c0ef021206440ca80290291016e561816115da3ed4100810f154208244c881ad14c60ee402d8ae6804f0bbc04b8026821f2be44f283d714c60ee430481d11322043c573412d81b2)))) (q (q (ReplayFast.packedGroup 6 0xbc01584dd000613cc3a58dcf01a63c9c07340d3861e00bc01584dd09e61d2c34c800d000605f40c2403d801a0c3c0178003133d00360068109007a052a006c109007a0c3c006817b076200bc01d83c500561374321899309e6062c3a587531b9e1c1c0fa81150a9604dc0694115922604a45b7410982120c3c017803b078a00ac4c98183085207e2084c1e9007b0c3c006817b005e00ec1e2802b01ba00f41e28114807b05ec1d8805d047a3c72006c03d001a04240a5c30f005e00ec1e2802b09ba264c27981830ea610a438381f5035100f65eb800d82120c3c017803b005600f40a5833509ba13cc3a587531b9e1c1c0fa800d12f60d541d281ed8086167c0df400d89ba13cc3a58dcf0d321d241e28993030e15940798253074e06ac0f680b31e02177c006414b861e00bc015803b021200f41e284dd132613cc0c587530e0e07d4546814712cd00f6017803d07960c0c1d4830f007600ac26e864309e61d243a5891505be08d4471403d861e00bc01584dd09e61d2c01d83c51326062c084814b007a04fa084c30f005e00ec1e282090212082410981e9861e00bc01d83c514260e6c0f44213861e00bc015842707960ea418187490e96245411a895484130c3c017803b005607e61e289930316282a0f6c3a7009907a601c8a3283c70b6410941c183822ab2026cdcb035e07540f5804c83531d246e5819f95161c5455f417780023c720a5c699027e3fdc48e40378e921d2c3d28dcf1c8626ec4ea849713b100be0ef802f006e05dc0bd854b1bca052c0cf84f7091a042c0f6419f96aa13ca0bbc17703be00bc01b80b7133e005421387530e0e067c1db89c2833f067c476417783be00bc24589cc82971d2c6e780e78656275a06ec9a30351034e27080e701a6037454640e7955a039c55a40dd8782265a069c14b084d00be01b817b037200bc05b80dd0a9605dc06981b789c22b547f381a1891a0d420bbc3bb145604564cb80ba80f301e451540dd806e00bc05b80150372034e1dd80bf9326062c09f407980f228ca05bc17b076206c418183d3016e14fa03cc98b027d00be01b817b076206c40698fcf1bca152c05f80cb098601e41ed809705d200bc3128177049a088c163407981a600dc7e780cb02f6152c7e2864f005f349c661830f012e0ba41038365035231dc06e842100f21bbc6998d410cee00ba069c037036e005406981b90341034e1ed862702f60ec40d88303022a14fc5ef80d2836f00dc00a81b90916109c3a48dcb0e2a2b1c0f1813e8343138427987491b961c5409f416b872e138427985b502d600743a4416b872e138427981b7027d00ce09183bb006607a40f940e189c213cc3a48dcb132630241e08a9c806f03840fc80e112a600dc14c830f02d603ee1dd83a709c206bc279858713261d2c34c828301f601320b5c0e1006e23f47e28a1281c3077c070894501c200dc0ef88ed1f8a27340b5825107461a646e78b5b0c6209c440189e882d7077c070803711da077c4f3813113ad02be26f83bd015d003627084f30e961d240d789930aca0a0c378805f0019038627084f30e96373c3a48dcb035e00dc18783a516de18c40b588e1130e3f142ef8979077616d42c382c11b720464133805f01c105ae27084f30e96373c1d286310d3219fc2da816b12663f1455c416b874a1384279874b0d32373c318867f0b6a2b8c0b38b5b04d62dbc2ee8e430e9206bc187816b04123f145588131158e0f24208865d02ae0682104c1af12460ea42a684d3114e247201bc0370412138427987491b96047410e823f12aa0f242088c090be6060c79b894b0316005211fc4e109e61d246e5811d002a1c543a3813e843b00dc10484e109e61d2c3a4811d0246087400a8241060608fc1e989151429090627084f30e92372c38a8a0a844b14b40df421d8412048c01b84e109e61d246e5811d002a1c547e58747140500de10e820909c213cc3a98707006e40043a48dcb023a00544bc8715079a04fc1818915132908761ed820909c213cc3a98707006e40043a48dcb023a00544bc8715075219347cb813f0c8a1142104c11d03be25140fc81db200107e60ef899e83db172454c41cf83160a1a0d2c1a50ed105de1c2837702ed07065598497150506fe0d784f30e92372c3a583c90cba10442d78c09050616242ab85f5095a0a7c757809b088906862ab8dcf1e02173c6e783a70ab23c0414186f10a5a162414a4185928e23bc7fb89a082b313745aa81310029037611285850499034e2f6825e816f2f9406e4085816e1c52024c049139a0ee4057402b808a000c04289e1078a13841d48159002a0bc406980df1b860df41e8898d153e2bac269825b1ff600ac29581d3068634220acc045000602144f083c5035e0ea40c28a2b04a6279c4c6817b1f9e02840ac41858006011404289e115aa0f142708185002a28ac4c6803d09e50616708801482b3390c1d285a302b100f63a586990e92372c1d1803d037d045e179811682fb137c476899f200225120acc7970f3e1bc436682f7161209ea073c01508a63f3c50780a10b46039c55340d388a60052035c4d700d6034c13f4117812e0702057cca303ca0cda042c0450006005455f89e1077206bc270808515aa0e6c1848a2b075e114c4c68297031a0b546e58145015e07546dc8aeb0dfe0a740c184291662) (q (ReplayFast.packedGroup 6 0x7d41f689a4806700b4075800d006601dc27083bb03aa372c37e8965072a0fa44a982dd11c100ce019807680833ee44b4403389c200b407583bb03aa372c37e800d12ca0e541f4810b008100b60198a13015600cc01680af09c2400449140af8066002c4e640ab92f200ce05580330246002c006899f007b048c1cc80ad1fee0b7420a818f0d3a0dac3668275136a0c7c5804033805a02ac0578033007a030c16a82c9059a3b6410885f30442049448e40c38156030c057403d801a243a019c8fd001a243c49e803301860b54164803d1239030e1cc85b4815f00b400588ec8157254c055834700ed02ae01688e080e71d8c5f882a51dad00260798008806706bc039839901ae00cc37e408786be073a024c2d5029900f61a68385070d00b6005800d009200b401e80ab09c213cc3a58699010d02ae4d680c30d321d2c21389c8807b00b4024800b12e22504270803c810f021c5068c2913f1021e3038ae3155605bc535403d89e61d2c6e78354805b012402c84e109e61d2c3a98707007a0444016403d89e61d2c34c800d01ca00f44ff40598016039c03b83ed13b90126024800b001a02ac27084f30e961a6402c8087001a29c2055c941135a0fb44e3405992f2012602c8049077613840168323048e13ca024c04900b2002c03b80ab084e13cc4ee899d18521a6437f81f502b2269a055c74b0ea61a643838c2901ae26f44cd81f501fa269203bc00b1289016602783bb09c2112c00680e503ca161c27989930e96017c34c8dbb1546055401a809900ee207402c407789c213cc3a58dcf0d320eec0f2867f054d013e00580e6809301dc005804f0092273c279874b0d3225e4043cc2915710126246804909c20eec01681e509e60b543a5869901b100b61dd84e1072a16d44c9802d03060d7c0554049801625144f484df077a0fe432e80af010e01242f985b705aa0d7c4d581351385013e0068077091a29c400580e50732039c27085b509e60b543a58699009e2a8a073c00d13690396006896481b3013c03040c3928230a44e34077893201da055c041024204fa03bc64f1a8d00f63038a768027036408381950322030c13b400b8156039457c800700ee004c00a803d03be13740f080e705922b4400589191fae2812005c3bf001612447eb8e3b1419002e47c800b123d039e0a5890280170d7c005407783be000c05580e5000e0784009801509ba01dc16480e7038e07ec25740e784d212ba03bc0ab01ca004c0f0876915f213b41ee81df00ee001c0c8878f00ea0b2417a8509052605e46b28d89198e069430d862118fe35f46a8874f1b0d039607281df002602ac15781150026005407380e503be051c26f814b00062f440b48a0d140a0e6c16d80ee82d307f47eb8aaa829727c41a28a4e828f289c5698fd714b5045607380131265039e07381df059e000a073c0e50026005426e81df0006039c00184af09222b6a073c4dd126205c425740e5800e02aa009c0130155034e1518496815702ac0ed80d301ce077c08a83dd01ca283457c828081cb02ac06980e703be000c08a80e52002039c4c340e591f2237c48f839d035a2be40728918822b077c07380ab144a24cc4c3866b14b1039e0ef80030156038e058801481a7045407380ab01a6077c00180e3028e2b9400a83cf09d61bb40c18bd10296281417c8497069e0c5c3d4414b9fee1a5c3d284971535051e001839f157629145068ac1078e094c7fb8c450d2e0bdc17c87a5150a18dc0cb83d51efd038e0ef8003022a06b407380ab120624dc07188f881a7045407380ab0732005426e814701a6052c1de828d13e20b6c651414b944e19ac52d40d3828e000c08a8399035a039c0558903064e23e40fa82d704a6034c37e86f1032e0f5480286d103b1051e08a80e7001a051c0a5828d13fa04a450b8a048297289c20a83b7142e2a720a3c0e70156003449a890d0252285c48c4115930e039e07381df07da000a073c1df00060b3c4c780b1894a109a055c30b064a04540ef80ab056606b4001829101622b7c54b8a2314aa01cc55a40b1835a039c0588aba81cf039c0948a05147605a45484129892e36f406b411583be000c0558989064a25a44c284970f621c1c06b811481cf289c54e8ad3076e0d7c2b440ab83be000c0738c290d321bfc3a582910156109c00181291bbe136c279412981ae28f40fa8a0681cf0acc0ef8291064a039c4ba895b12a20c244bf40b183be0c945228a85016208a208ac2b312e5042616b80ef86be0802055c2b3001a02ac53681df084a0c941da8aad141e291c1708a86815706b426e849d021200f40b7832501de060c0558a8314063e2c34b869b0d321bd439a874b05a213ba084c00d156628547e68a7281cf00f40778183132a042437e80ab12960e7409f897901ce257a084c7a50415039e16b835f0f31039617c8af912321e3c075864d07f6039416a89a90b6e0ad448140e397a2034e49a891903a20992058ca0d049e2a12020c2bb12bd003e7938fcf001e2af46f284bd02f60ec41ed80b717460104071825d040e1f0c0588fdf0c36192a01ec1df000500de4ca802f831602aa006c037061e00bc01d803d001a00ac26e800309e61d4c38381f5139900de01e800d061e00bc01584dd000600ec0698bd709e6039c7938137006d039e4a2814713d1034e5eb800d061e) (ReplayFast.packedGroup 6 0x2240c686a50dfe0754598829d01c21bc2026c3bb00420e6427081ad023a1d8c2b884f50e921d2c3a98dcb0d32373c3838db9154636ec598805f02aa00d404c80a7053a02e4780804d03d61bc42ef828506720c02053c3bb018203ea02bc00b05de015c005810f1399015e00580e5013a002c0728fb5021e0cbc00580e5021e037c010810b1f6a13d43a580d9014e0ef435c85b7067a015a072c00b021e2734005810f0042039426e802b01f327741f689b481cb26ac4ee83b907da05844da40e389ba137c095802b07da26da070c313062a2c4206fc9d7091e274206cc7530e0e0084005812d07da035c08189bc806f12bc55c401f803e00da05fc0eb017d03061cf874b0e461d4a05fc4e103aa083c352848d0d32249c0a9406389be018a053c8dd136d00de10f83288043002c01082f1075602fc4be800b00420eac7e882f11796251410284e100e600dc04b80a71302259424784af130d00de0158037130d02fe04b80d1038a0ab4057c14902e6009601c8024814f1264106407181aa126408040218016029c4bc802100e2251427080ae81730eec27081af072a1d8c5f884f5053a1d2c3a986df1b9e1c1c5a48315105d02be162898680e30c2c0108995064a04fc094898c8043002c010896500e20114057803900560eec00580ab017d01c60058fb500160b944b28071027e00844ca898b131902be1cd8031132902ae214819902ca087c12c409d81aa126404e4021801600844a240a783ee03441d981c502e6025c082800a813b0b9477b40738756037a02cc261001500ae187802a80770c3c01d403981820862018c3b9007100be1df8202804304b4001401b830e029a005c00b144a002c010801b0ada02ac1678a328037002c05583ed12a5002e00d8059005e0084005856d11762b9401884931599016601780ae803700bc00d8932801700bc00d800b126627742709001130d00be00d802f004215b4005800d002a02c45aa8015136a29d41d2807303da2a02017c02f0036038a017c01b001a005426e89652002243a00dc02100b215b405c84e1005e016400d802100ce390c7f387970f4a027456e8ae5092e0d7405d409d9c861e5c0d7839d013a12745758a5f0792094c37882f906ba2a7a05cc00b001a01e607489e0805f0164010856d001a002c4da8059004200bc53c4067875a3f42017c00d14f62a04017835d14d10166006801b0016019c03c8059130e016427081af1fce027424e898c813b390c3cb8f1901c901e64a28fcd13b9019e4da896500b3138405c8272806f00dc09f401b8042006c708805915aa00847088ad1004215b4010835d0042384405d802f15b50166010801b1c22036200dc02100b2006c03c855f073a138403383ed09e61d2c6e7862f0c622b9456e85e7037d019e4c384e11f721e5c3d283cb130226541e486370be6019c08b40798042157c1ce84e100f20fb427980e115361d2c0c581570d32027203cc13f132a261c017898c803700842af805909c200341d284f30e96373c00d863114f62a040df85e514f100b624d8484804300b40108a1280e7123c7f3406b81622ae2010c02d157e00b455c84dd005a0084005800d093a27340d78a7101ca390c7f38f190f2d00860168021156100c62708381047100b603580fd005a0e6c0108a2101560eec27080310e921d4c6e587071b72075406b83e9030603ac50582d5129e0b22018c4f5092223f2016c06b01fa041c05584e1005a286c24784af144500b6016806b01fa041c055811d037200c40588a1880630e6c2708087077606bc247876317e213d44c9872b0306062403980790c120f5c0188359095a0bdc75783710882110c14e80f880f302c454d407389c213d43a4839b17e20b5403c8a3300e613144fb4107801a01ac01089fb143e02c450e40fd801601ac4cf40e58346390a06cc00b13ad01ae035802101b2039400a81b706d1039607e80e50612296207ec0e509c220ac7f381a1126503ce499814f14b10366035802115aa00840728ad080d70084005806b001a0364079801513620afc184846f134e03f44df40f38016003407440ef816223aa074c9dd016226d206cc0d913a9039e1dd81af084e12743a486f50072161c32e83f913261104221805f0aae0502035c06b005a00840dc864f0a12354c07385a315a9039e2d184270ea61c1c0fa8adb02d6294a06cc9af0162274a035c0210016275c327830c80430084035823080ef16342de86330ef90086010800d0e96373c5388fb91571008603b800b01b2267c05580211449036603b806b0016239447c84e109e6003425288f280ef01dc1a3806b002a01ac06c40e58162046206cc00d0187243c0588932815f002c4ee407780d6002c00a8397084e1d2c6e7807680d700b42d4849900d501de006862f13ba17a44da403395760fb4539402d806600b40068a7107da2ae2027c4e1041e13d41e2874b0d3200f60228c29148900ce4bc802d80ee00cc01e84e1005a03ac1dd81d50d4a1a64091804f001a23cc61488f880ef00f401984e1005a03ac1dd81d51b960d2201ec00b133e002c0278033001a00f4476404f806600b402784e101d60eec0ea86a51b961bf403b83bb09c203ac0ea8dcb0dfa1a9408880ab801a27fa03bc3bb073203a41f4404f806600b4005899f009e042c00580770dfe1a6461489dc80ef))) (q (q (ReplayFast.packedGroup 6 0x40048989005b02c40384005872a137400283b70395008e0008003002a137427987490e961e946e78023092e002c01683bd0cba16dc4d980c1008100b600a84dd09e61d2c34c8011002a008c000803d016201f2011c001016201a2008c03100050016000800912de0e3454e400180220014011804d005a000c005805100e200041de83e1023a00dc1a985fd00710006023802d077a000c005805104ae0ecc00089af09220112000c1b10001011e01680710006002c0288129017600dc1de8003008b032435c400182f63c740008340805b000c005805100622732011c0050006002c028800913d10016026801100e201144c580bb00460114005811d0362000c002802d00da012a016c00307a6002c12b8ed70ec616dc075802d05a50016022802300060f4c038800b04ae0a64002849100c62b42002c0031dae1d8c00285b701d60152011c071008a262c05d804500e20f2426e80030016095c08e83d3004607ec27a820f0d721d2407585b714ba00b6115822d0059011602283bb00e2011c4cb80091549011e001800b076606c4004804f150205ec0bb8dea808b000c0048ac7006308bc005402385c60172008c0210006002c02888ed00e201244c580030362002c028822f0022008c26e80310d1201b448b89190736039a018c1431b9e1374486839b0c6218bc07382248047242c474806d1316244a008c00300160144008804900e203bc03881290016000c0588b531231004602380708007015c018811d002a0044011800314b20e344af40318022008448340118016008c5e48075023a015c02f83c709be008c0018059002a01ac16d8011008a272c2348bcf0dfa124c24885e10bce17e43d280310c7216e4763876b0fbe0a2a035c0750046000c08e806a80fb2aac09c897280eb015c011800300be0f1c010892311c20304230405780ae008a037c009132901a60048021002a1374569821b02be262202fc0230006013e0048021002a02c457240458772049a011c021004500ee0048a8080630f1c26e82db03c900ae015894106c626e2015c9ad0162271a011c023005600244f484df0016013400a8945084e03a412d874b075e08d424b89c2804700ac4f0800913d200c401b89ab078e275c1a985fd1386008c3a98707001603a40378759128a02544e64011872a0042018c8ed005700c401d802b008a10ec6e581e6808b00c401d802b001224f44c5891d0606109c3a48753028a245438383cb1c8a248a018c0450062013c02f8a5f08962964031c3c909c206bc24e84110aca197475785f901da01da02fc063009f190c018c907121e24dc024898b07422474018892307960f1427081af09e614942b287490552064a022c4e1035e013c02f804502da0e8427a874b1b9e18bc31885e70bc2018c1e483530d720a0c2ab85890555018e0048a6680bf002421d824301e21a943558dcf0f5e005456d8a77115219e47ea83a100b217d42fc85b90c5e18c42f382c2809f030c49b4049801224f201cc13f138624740918a8a801300240248627001a0f6c0da8e231db217243098b0d00d10026010800b0012243c01c8049009e259409187711369013e00a8009121e012408d80090ee23b643a389b514d205740c581cd0096028a01cc009007229c2024c021001201140248003009e005426e826311d9013e0048045009208dc0278009008a01241dc8993030610a4781404f809200240228237121d012601080090006013a004c05f0092018c01c8009001600540588771126602441dc80c102662b32031c039001200540588063130d01ae035801480bf008402f407180420052034c07d1c59018e010805700bf005426e8049072a02c44ee808715361d1c07940498042012202bc0190015013e01c8923139a190c525404d8d12002a024c015007201aa023c0b1123d00f6119891e807318340054019807a05cc0c080390032031201ec1f700fe0df41d981c5018e072201cc4eb02f205cc0c08075013d00de24889d6806b03fc31c4031872a00c2010c00b00120bc403880970012002c17883ab006e008401a848d07e60ed405f8150806f025c01a84e10042002400582f109ea1d2c34c83ab07e60ed410780eb01ba06f40a440358012002c17883ab040a3f445e5802101c6002c00482f107562f2c06f83fb0042002c1d583f306fa2f2c31084ef0e9600d40b3832d01f100d66e78699074e15640dd859501423cc2004c00b00120274005800905ca3ed4024805700422b1c005804d04ae138427a874b067a018a00dc4a100d1002600d844b0092015c270802100b2047427983a709c206b43a4874b1b961a6401e84cf03560f1401a81eb03a600240ea401b8092013402b84e1009212046e5819f0036002c02b804909c200e45638037015629c200dc6350092015c27080210036123424087a5008e0704247808908f22a9a00dc05707920124270802109ea013c1a986b90e921d2c2ab8dcb0d32373c604805f1562223400d8abe809b02d455840478792372c3d2804703aa3f5403d81628093012402b829909c2008408e80a68093002c026849901aa015c1dd8021073213847fd8bdb03aa01241f44091808a0fb452c404981d60122026c02100ae002c026809915a20fb40488a7681330eec27081610131029e05384f281330eec1cc84e1035a123c53a8a4d052e) (ReplayFast.packedGroup 6 0x18bc2ee801507de0fc400e8e250085007634c81ad0786094c056824f0dbe06ec371801880270074022800b007600841e184970f521a646e7801f001a3f14033822f00320a8401e804305f206b42ac8f010dbe0124009826b002206ec19084d0803f009c005803b0042011424b87ad0da61ea46e78699003a138c1e1804704a60e9406780411c2200f40d685591e021b7c127859f0b32177417b82ff05fa00641d4832d02ce06ec00280a504e202cc24e813b0de60ac42dd8216803b0084022800b0076000c1cd8029001a007c021810904a6033c00c80411e4e0a4400e402980420114271800b007617f40018fbd0f5200a401e8037005a0bbc183402d804201140018029007a0a64021803303be0042014c4e3001600ec2fe8fbd0f52373c0ba8043005a033c00c80650081009e00f8042803b000c1cd8011001600ec1e1803d03e60d2200bc019049e010a005c01d001200a40018bd10022005c00c8395008a002c013800c803b2f44008801d09ca011200ec01d007e00f400b800117a2004401480030776006430480f7000a3ee43cb8dcb03a607540c180eb06b6089c04b810d02910076014800317a2004400b8019004200147dc85e90f2e156c00e800c807f005c0dc80368053005c00c83cb005200042bf803d006b0fb400240298052003c01e4029801200c41e58bd10022005c00c80470c9a0084014800d004a131415b86971fee010a014c39f0cde03c40f1826f0d4a2fb46e785b90b761564780852d1d8e178401f40178046002400b81370079005e01180090096000c181801700220eec027804d00a200842738c090b5e14ac31c81830be63cdc7a5800d06e60a9426986ff14fd005e01180090096000c0d98045002e0034036804313ce010401483bd02620082014c0230012012c00181b30606011400b800d00da010c4f38041009a04c4022802109c600d200bc0230012012c00183030772013401485f30c12005c010402987aa34ec10886db033a066c01180090096000c1dc80290086279c1a482d704a6010436880ff056101363d487a50099014601180090096000c1818af9026e0044022803d077610a40c18709009f1a946e5804d89a60d241d780428097012c326836c8097008402582b30021012e7b482ef008607c40d3803d1b9e38447218040805705d402140278e8e0052012c2e70019007e177804b006e0bbc04b804d00560ebc0ff86d71286020c03d8039025e014c01380cd0b56007c09e811f09d2193c6a08c77086234ca00fc151011a007c012404d85660044039803b05e20eac1f983d10042262c022404b83ee025c06883b3015e0712000c00100b5012600080da808f0004466404580022b9a021c001145d01060008ad6807b00044c8403b80022a8201cc001159d00ae24c802a806f00044c88ae7000229f41c68ae08067138c1de81ad0692279c6e587a5181216bc2958fd50bf212b437a809b00ed00ae04b820c8037104c6974015800207ba007c015000f001c015800f07623812007c00703be000400d802b0066001c0d8800f03dd00ce00381df0002006c0158007016e23ec48d80331276033c793892c806700ac003801b0362003a00dc0010056001c0bd81b1165600247e78de502fe12f426084c303de095c1ed828f036a08ec0408289003500ae0008a7d000e184401540318002056a015c02b0006001c0ef800113ca00041d084e5010e2a8200ec01d139500ae000800700121d1c0f740238002044a010c00115d9001e00080070032044c0044019800229f2005c4e5029d001e0008021005629240118829061e175c48283a1001600644fa82dd000e29442d183e4805700040108a570ada299401180d3147d008e5e8800a80430004005802307c200840f78938804300040038af900120b6c010874115c1008e00581b9004600245e8813f0056125c3d48dcf005b3ee4002402b800200645188fd7000e2b62011c001000e15b455789211fae0064508402180022a4c7eb80191411005e2718fbc8017002c008c00113c9002e005800d8002298a005c00b001213941d0814e801700044f2800114c6000400480f109ca0e840058003000a3ee43cb8dcb07162a841e5805d05aa00041e281af0f2e1e8c6e586d103ae060c05486f904a628ba005c001001203c400180051f721e5c6e5838b04da2a82004c001127100160008ae080072b0c000c00303be0014000800d00e213740058009077a0582004c00900020034001829b1399002e008800980020034001829b004200240028071131600e2004c0030002003412b829b075e00243278bc5178e0d02002c00b00020034001829b00e21374004864f158e2f145e38deb04aa0582000c001002e137c279874b0d3206ac1d38043099e373c780800514f2128c2d0844f0a5a1d243d2800300e2125c0df8a69142e01e2000c0050002259200bc03b000b0084002401180022512005c00100dd00160018011000a137c27987490e961d4c3d286990e0e008c1cf807100c230a424b80a10016010c18b8595002e0e4c5424023800200141678986800b0044018800900e200dc00280328023013c26f84f3005a00440e1800b0002013c26f84f30e9600b4038839f1b9e000c19a80230896010c780852d037e285c015402d800200b44c340378062000c005807105c60eac10a84268063)) (q (ReplayFast.packedGroup 4 0x2140224015835a0014004800f00260bbc0218253001600ec00183b7074a000418782d5008e005400e8697008a062c38a86a5017a1b7c07a82fd06760ff40494015801600ec1db83a5002e0f8a009c00f000a00240008bd7000d001600380310c9a0012007c013002a0016011811d001600ec0018019001e0be41af803d184e001200ac00b0076004c00183b700120e6c00a801b00220fa4005803b002f005c37e401d8016005c01d401b8616001a00ac0070616004c00d8011007a005400c8003003a003416b8026803b002c01d808f0086077400bcdcb002d006e00a801908a601947e780050082012428480cb0072107c00d40158026001c1858011002a002c01d801300060d7c6844015806a00f4001800b00760d7c17c830f07360edc00a818b00890056005803b002a005e38a8044802b2e74005803b0d4a00bc36f800d011600aa009c205000f002c01d8021008a004c00484970f621c1c00a8017004a001a00bc00b0076000c01180d70031001e01080450026001c00a800d001600ec00484970f521a6401e8ab7045e006402180ad00c1005601080450026001c00f800b0076002424b87a9007a06b400a801d001600ec5e58bb30756005a00fc00b0076262c008401d802600240188045000e00f41d3800b0076008424b87a91b9e) (ReplayFast.packedGroup 1 0x1e0014004800105d20032000c00b0076004c00180050012003c17780430002001c023830b0022005401e80650082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24617 : (runProg 6 (evenMask 217) (s24617,get4 s24617 0) p24617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h16 h46 h56 h62 h64 h76 h80 h84 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u92 := (R u124 (R u84 (R u76 Z1459 76) 84) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s24617 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4219,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z921 84),Z5442,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6452 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z3023 u60 60)⟩,⟨⟨Z148,(R (R Z4500 u56 56) u120 120),Z148,Z148⟩,⟨Z1132,(R (R Z5649 u56 56) u120 120),Z1132,Z1132⟩,⟨(R u103 Z2024 103),Z6840,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3382⟩,⟨⟨Z331,Z4817,Z331,Z331⟩,⟨Z1278,Z5974,Z1278,Z1278⟩,⟨(R u49 Z2500 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3616⟩,⟨⟨(R Z510 u106 106),(R (R Z5161 u56 56) u120 120),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1491 93),Z6254,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7642 u64 64) u92 92),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4319,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z967 84),(R (R Z5477 u56 56) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1761 u100 100),(R Z6528 u92 92),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨Z247,(R Z4595 u106 106),Z247,Z247⟩,⟨Z1155,(R (R (R Z5698 u56 56) u112 112) u120 120),Z1155,Z1155⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z7068 u16 16) u80 80),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3458⟩,⟨⟨Z356,(R Z4854 u112 112),Z356,Z356⟩,⟨Z1323,Z6034,Z1323,Z1323⟩,⟨(R u113 Z2521 113),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3665⟩,⟨⟨(R u76 Z593 76),Z5221,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6309 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2753,Z7770,Z2753,Z2753⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4378,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1031 84),(R (R Z5528 u56 56) u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1879 45),Z6586,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z3255⟩,⟨⟨Z276,(R Z4671 u106 106),Z276,Z276⟩,⟨Z1187,(R Z5742 u107 107),Z1187,Z1187⟩,⟨(R u109 Z2315 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3503⟩,⟨⟨Z386,Z5062,Z386,Z386⟩,⟨Z1369,Z6090,Z1369,Z1369⟩,⟨(R u113 Z2553 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3733⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z5253 u112 112),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1565 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2828,Z4006⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4443 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,(R Z5576 u107 107),Z1095,Z1095⟩,⟨Z1962,(R Z6672 u64 64),Z1962,Z1962⟩,Z3326⟩,⟨⟨Z295,(R (R Z4764 u56 56) u120 120),Z295,Z295⟩,⟨(R u84 Z1228 84),(R (R (R (R Z5843 u56 56) u106 106) u112 112) u120 120),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u45 Z2386 45),(R Z7342 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3559⟩,⟨⟨(R u65 Z446 65),Z5114,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z6154,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u49 Z2591 49),(R Z7511 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3794⟩,⟨⟨Z776,(R (R (R Z5299 u56 56) u107 107) u120 120),Z776,Z776⟩,⟨Z1606,Z6404,Z1606,Z1606⟩,(R u62 Z2953 62),(R Z4168 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4229 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z925 84),(R Z5449 u112 112),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6470,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u124 Z3032 124)⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z4534 u112 112),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1137,(R Z5658 u112 112),Z1137,Z1137⟩,⟨(R u103 Z2028 103),(R (R Z6932 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z3393⟩,⟨⟨(R u103 Z335 103),Z4825,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1292 93),Z5990,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩,⟨⟨Z530,(R Z5177 u106 106),Z530,Z530⟩,⟨(R u93 Z1495 93),Z6270,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2682 49),(R Z7681 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4330 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z972 84),(R (R Z5494 u107 107) u112 112),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1789,Z6546,Z1789,Z1789⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z258,(R (R Z4605 u56 56) u120 120),Z258,Z258⟩,⟨Z1164,(R (R (R Z5713 u56 56) u100 100) u120 120),Z1164,Z1164⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z7076 u16 16) u80 80),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,Z3464⟩,⟨⟨Z363,(R (R Z4862 u100 100) u107 107),Z363,Z363⟩,⟨(R Z1354 u92 92),Z6046,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u49 Z2525 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3675⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R Z5230 u112 112),(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R u93 Z1527 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2779,(R Z7775 u64 64),Z2779,Z2779⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4398 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1038 84),(R Z5537 u112 112),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6606,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3261⟩,⟨⟨Z283,(R (R (R Z4680 u56 56) u107 107) u120 120),Z283,Z283⟩,⟨Z1195,(R (R (R Z5757 u56 56) u100 100) u120 120),Z1195,Z1195⟩,⟨(R u109 Z2320 109),(R Z7237 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3527⟩,⟨⟨(R Z400 u80 80),Z5089,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1380,(R (R Z6110 u16 16) u80 80),Z1380,Z1380⟩,⟨(R u113 Z2557 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3758⟩,⟨⟨(R Z720 u80 80),(R Z5262 u107 107),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1569 29),Z6350,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u103 Z2833 103),(R Z4030 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4454 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1102,(R (R Z5594 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1971,Z6770,Z1971,Z1971⟩,Z3335⟩,⟨⟨Z299,Z4773,Z299,Z299⟩,⟨(R u84 Z1233 84),(R (R Z5856 u107 107) u112 112),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7402 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3581⟩,⟨⟨Z465,(R Z5131 u106 106),Z465,Z465⟩,⟨(R u29 Z1473 29),Z6184,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2605 113),(R Z7577 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3800⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5309 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6414,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u62 Z2965 62),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4238 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R Z5459 u112 112),Z936,Z936⟩,⟨Z1712,(R Z6494 u92 92),Z1712,Z1712⟩,(R Z3051 u107 107)⟩,⟨⟨(R u76 Z178 76),(R (R Z4539 u56 56) u120 120),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1144,(R Z5673 u106 106),Z1144,Z1144⟩,⟨Z2045,(R (R Z6936 u16 16) u80 80),Z2045,Z2045⟩,Z3424⟩,⟨⟨(R u103 Z342 103),Z4837,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1309,Z5998,Z1309,Z1309⟩,⟨(R u113 Z2512 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3637⟩,⟨⟨(R u76 Z539 76),(R (R (R Z5183 u56 56) u112 112) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1499 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2713 113),(R Z7706 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4343 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1016 84),(R Z5502 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1822,Z6554,Z1822,Z1822⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z263,Z4620,Z263,Z263⟩,⟨Z1170,(R (R Z5721 u56 56) u120 120),Z1170,Z1170⟩,⟨(R Z2210 u44 44),(R (R Z7080 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3489⟩,⟨⟨Z372,Z4875,Z372,Z372⟩,⟨Z1358,(R Z6058 u92 92),Z1358,Z1358⟩,⟨(R u49 Z2529 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3707⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5241 u107 107),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7809,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4406 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,(R Z5554 u112 112),Z1042,Z1042⟩,⟨Z1936,Z6654,Z1936,Z1936⟩,Z3317⟩,⟨⟨Z287,(R (R (R Z4695 u56 56) u112 112) u120 120),Z287,Z287⟩,⟨Z1199,(R (R (R Z5798 u56 56) u106 106) u120 120),Z1199,Z1199⟩,⟨(R u109 Z2325 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3536⟩,⟨⟨(R Z404 u80 80),(R Z5096 u107 107),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1402,Z6120,Z1402,Z1402⟩,⟨(R u49 Z2577 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3763⟩,⟨⟨(R Z745 u16 16),(R (R (R Z5273 u56 56) u100 100) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1583 93),Z6366,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2908 49),(R (R Z4036 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4476 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,(R (R Z5604 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1975,(R (R Z6784 u16 16) u80 80),Z1975,Z1975⟩,Z3352⟩,⟨⟨Z308,Z4799,Z308,Z308⟩,⟨Z1241,Z5954,Z1241,Z1241⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z7409 u16 16) u80 80),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3589⟩,⟨⟨(R Z483 u12 12),Z5139,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6202,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2615 113),Z7589,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3816⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5424 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1647,Z6426,Z1647,Z1647⟩,(R (R Z2997 u106 106) u126 126),Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4314,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z958 u20 20),(R (R Z5466 u100 100) u106 106),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1736,(R Z6502 u92 92),Z1736,Z1736⟩,(R u124 Z3083 124)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4574 u56 56) u100 100) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,(R (R Z5688 u106 106) u112 112),Z1148,Z1148⟩,⟨(R u103 Z2060 103),(R (R Z6944 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3452⟩,⟨⟨(R u103 Z346 103),(R Z4842 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1316,Z6014,Z1316,Z1316⟩,⟨(R u113 Z2516 113),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3644⟩,⟨⟨(R u76 Z546 76),Z5211,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1503 29),(R (R Z6302 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u62 Z2743 62),Z7743,(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4368,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1022 84),(R Z5522 u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1830,Z6570,Z1830,Z1830⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z267,(R (R Z4656 u106 106) u112 112),Z267,Z267⟩,⟨Z1180,(R (R (R Z5734 u56 56) u106 106) u120 120),Z1180,Z1180⟩,⟨(R u45 Z2306 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3496⟩,⟨⟨Z380,(R (R (R Z4894 u56 56) u112 112) u120 120),Z380,Z380⟩,⟨Z1363,Z6078,Z1363,Z1363⟩,⟨(R u113 Z2549 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3716⟩,⟨⟨Z671,Z5247,Z671,Z671⟩,⟨(R u29 Z1555 29),(R (R Z6336 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2802,Z3990⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4426,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5568 u56 56) u106 106) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u46 46),Z6662,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3321⟩,⟨⟨Z291,(R (R Z4720 u56 56) u120 120),Z291,Z291⟩,⟨Z1204,(R Z5810 u112 112),Z1204,Z1204⟩,⟨(R (R (R Z2381 u106 106) u112 112) u126 126),Z7323,(R (R (R Z2381 u106 106) u112 112) u126 126),(R (R (R Z2381 u106 106) u112 112) u126 126)⟩,Z3546⟩,⟨⟨(R u1 Z420 1),(R Z5108 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1409 u92 92),Z6138,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2587 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3769⟩,⟨⟨(R Z771 u80 80),Z5284,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),Z6386,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2934 113),Z4142⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4494 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1119,(R (R (R Z5634 u56 56) u106 106) u120 120),Z1119,Z1119⟩,⟨(R u103 Z2011 103),(R Z6807 u92 92),(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z3359⟩,⟨⟨(R Z323 u39 39),(R Z4806 u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1255 29),Z5962,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u49 Z2490 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3596⟩,⟨⟨(R u76 Z496 76),(R (R Z5144 u56 56) u120 120),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1487 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2628,Z7610,Z2628,Z2628⟩,Z3822⟩,⟨⟨(R Z905 u20 20),Z5432,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1656 u80 80),Z6434,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z3016,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4220,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z922 84),Z5443,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6454,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u124 Z3026 124)⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z4512,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1133,Z5654,Z1133,Z1133⟩,⟨(R u103 Z2025 103),Z6848,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z3385⟩,⟨⟨Z332,(R Z4819 u106 106),Z332,Z332⟩,⟨(R u93 Z1281 93),Z5980,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u49 Z2502 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3617⟩,⟨⟨Z512,Z5164,Z512,Z512⟩,⟨(R u93 Z1492 93),Z6256,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z7651 u64 64),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4320,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z968 84),(R (R Z5488 u106 106) u107 107),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6534,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨Z249,(R Z4602 u112 112),Z249,Z249⟩,⟨Z1157,(R Z5701 u112 112),Z1157,Z1157⟩,⟨Z2146,(R (R Z7069 u16 16) u80 80),Z2146,Z2146⟩,Z3460⟩,⟨⟨Z357,(R (R Z4855 u56 56) u120 120),Z357,Z357⟩,⟨Z1327,Z6038,Z1327,Z1327⟩,⟨Z2522,(R (R (R Z7441 u16 16) u80 80) u92 92),Z2522,Z2522⟩,Z3668⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5224,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u29 Z1508 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u62 Z2754 62),Z7771,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4380,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1034 84),Z5531,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u45 Z1880 45),Z6596,(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z3258⟩,⟨⟨Z277,(R (R (R Z4677 u56 56) u107 107) u120 120),Z277,Z277⟩,⟨Z1190,(R (R (R Z5743 u56 56) u112 112) u120 120),Z1190,Z1190⟩,⟨(R u109 Z2316 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3505⟩,⟨⟨Z389,(R Z5068 u112 112),Z389,Z389⟩,⟨Z1370,Z6094,Z1370,Z1370⟩,⟨(R u113 Z2554 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3735⟩,⟨⟨Z714,(R (R Z5254 u56 56) u120 120),Z714,Z714⟩,⟨(R u29 Z1566 29),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u103 Z2829 103),(R Z4010 u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4450 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1096,(R (R (R Z5577 u56 56) u112 112) u120 120),Z1096,Z1096⟩,⟨Z1963,Z6674,Z1963,Z1963⟩,Z3328⟩,⟨⟨Z296,Z4767,Z296,Z296⟩,⟨Z1229,(R (R Z5846 u106 106) u112 112),Z1229,Z1229⟩,⟨(R u45 Z2394 45),Z7371,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3560⟩,⟨⟨(R u65 Z447 65),(R Z5122 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z6156,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u113 Z2602 113),(R Z7567 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3795⟩,⟨⟨Z830,(R Z5302 u107 107),Z830,Z830⟩,⟨(R Z1627 u16 16),(R Z6408 u92 92),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2956,(R (R Z4174 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4232 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,(R (R Z5450 u56 56) u120 120),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6472,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u124 Z3034 124)⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z4535 u112 112),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1140,(R (R Z5659 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u103 Z2029 103),(R (R Z6933 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3395⟩,⟨⟨(R u103 Z336 103),Z4827,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1293 93),Z5992,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2509 113),(R (R Z7424 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3632⟩,⟨⟨Z531,(R (R Z5178 u107 107) u112 112),Z531,Z531⟩,⟨(R u93 Z1496 93),Z6272,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2688 49),(R Z7686 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3855⟩⟩,⟨⟨⟨Z35,(R Z4332 u100 100),Z35,Z35⟩,⟨Z979,(R (R (R Z5495 u56 56) u107 107) u120 120),Z979,Z979⟩,⟨(R (R Z1815 u100 100) u107 107),Z6548,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z259,(R (R Z4606 u56 56) u120 120),Z259,Z259⟩,⟨Z1165,(R Z5718 u106 106),Z1165,Z1165⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z7077 u16 16) u80 80),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3465⟩,⟨⟨Z365,(R (R (R Z4864 u56 56) u100 100) u120 120),Z365,Z365⟩,⟨(R Z1355 u92 92),Z6050,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2526 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3677⟩,⟨⟨Z618,(R (R Z5231 u56 56) u120 120),Z618,Z618⟩,⟨(R u93 Z1528 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7803,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4400 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z5538 u56 56) u120 120),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1924,Z6608,Z1924,Z1924⟩,Z3263⟩,⟨⟨Z284,(R Z4692 u107 107),Z284,Z284⟩,⟨Z1196,(R (R (R Z5769 u100 100) u106 106) u112 112),Z1196,Z1196⟩,⟨(R u109 Z2321 109),Z7267,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3528⟩,⟨⟨(R Z401 u80 80),Z5090,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1381,(R (R Z6112 u16 16) u80 80),Z1381,Z1381⟩,⟨(R u113 Z2558 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3759⟩,⟨⟨(R Z721 u80 80),(R Z5263 u112 112),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1580 93),Z6354,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2835 u120 120),(R Z4032 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4456 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1105,Z5599,Z1105,Z1105⟩,⟨Z1972,(R (R Z6779 u16 16) u80 80),Z1972,Z1972⟩,Z3337⟩,⟨⟨Z300,(R Z4777 u106 106),Z300,Z300⟩,⟨Z1235,(R (R (R Z5859 u56 56) u107 107) u120 120),Z1235,Z1235⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7403 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3582⟩,⟨⟨Z466,(R Z5133 u112 112),Z466,Z466⟩,⟨(R u29 Z1474 29),(R Z6192 u92 92),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2612 113),(R Z7578 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3810⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5418,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6416,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R Z2970 u60 60),Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4240 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z953,(R (R Z5460 u56 56) u120 120),Z953,Z953⟩,⟨Z1723,(R Z6496 u92 92),Z1723,Z1723⟩,(R u124 Z3079 124)⟩,⟨⟨(R u84 Z179 84),Z4550,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1145,(R Z5675 u112 112),Z1145,Z1145⟩,⟨Z2048,(R (R Z6940 u16 16) u80 80),Z2048,Z2048⟩,Z3425⟩,⟨⟨Z343,Z4838,Z343,Z343⟩,⟨Z1310,Z6000,Z1310,Z1310⟩,⟨(R u113 Z2513 113),(R (R Z7431 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3639⟩,⟨⟨(R u76 Z541 76),(R Z5186 u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1500,(R (R Z6296 u16 16) u80 80),Z1500,Z1500⟩,⟨Z2731,(R Z7707 u92 92),Z2731,Z2731⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4351 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1018 84),(R (R Z5505 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1824,Z6558,Z1824,Z1824⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z264,(R (R Z4650 u106 106) u107 107),Z264,Z264⟩,⟨Z1171,Z5724,Z1171,Z1171⟩,⟨(R Z2211 u44 44),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3491⟩,⟨⟨(R Z374 u16 16),(R (R (R Z4885 u56 56) u106 106) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1359 u92 92),Z6062,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 Z2530 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3708⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5242 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2785 u126 126),(R Z7811 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3922⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4408 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),(R (R Z5555 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,Z6656,Z1937,Z1937⟩,Z3318⟩,⟨⟨Z288,(R (R (R Z4696 u56 56) u112 112) u120 120),Z288,Z288⟩,⟨Z1200,(R Z5801 u106 106),Z1200,Z1200⟩,⟨(R u109 Z2326 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3540⟩,⟨⟨(R Z405 u80 80),(R (R Z5098 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1406,Z6122,Z1406,Z1406⟩,⟨(R u49 Z2578 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3764⟩,⟨⟨(R Z747 u16 16),(R Z5278 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),Z6368,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2916 u61 61),Z4046⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4486 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,Z5607,Z1114,Z1114⟩,⟨Z1976,(R (R Z6787 u16 16) u80 80),Z1976,Z1976⟩,Z3353⟩,⟨⟨Z314,Z4800,Z314,Z314⟩,⟨(R u84 Z1244 84),Z5956,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,Z3591⟩,⟨⟨(R u76 Z486 76),(R Z5141 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1484 93),Z6210,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2616 113),Z7597,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3818⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5425 u107 107),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u92 92),Z6428,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,Z2999,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4316,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z959 u20 20),(R (R Z5467 u100 100) u107 107),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1737,(R Z6512 u92 92),Z1737,Z1737⟩,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4576 u56 56) u100 100) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1149,(R (R (R Z5689 u56 56) u106 106) u120 120),Z1149,Z1149⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3454⟩,⟨⟨Z347,(R Z4844 u112 112),Z347,Z347⟩,⟨Z1317,Z6024,Z1317,Z1317⟩,⟨(R u113 Z2517 113),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3645⟩,⟨⟨Z550,(R Z5215 u106 106),Z550,Z550⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6304 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2744,Z7745,Z2744,Z2744⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4370,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1025 84),(R Z5525 u106 106),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1831,Z6578,Z1831,Z1831⟩,Z3244⟩,⟨⟨Z268,(R (R (R Z4657 u56 56) u106 106) u120 120),Z268,Z268⟩,⟨Z1181,(R Z5737 u106 106),Z1181,Z1181⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z7193 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3498⟩,⟨⟨Z382,(R Z4897 u112 112),Z382,Z382⟩,⟨Z1364,Z6080,Z1364,Z1364⟩,⟨(R u113 Z2550 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3718⟩,⟨⟨(R Z692 u16 16),Z5249,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z6337 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2805,Z3994⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4427,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),(R Z5571 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1948 u46 46),Z6664,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3323⟩,⟨⟨Z292,Z4757,Z292,Z292⟩,⟨Z1209,(R (R Z5813 u56 56) u120 120),Z1209,Z1209⟩,⟨Z2382,Z7324,Z2382,Z2382⟩,Z3547⟩,⟨⟨(R u65 Z434 65),(R Z5109 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1410 u92 92),Z6146,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2588 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3771⟩,⟨⟨(R Z772 u80 80),(R (R Z5292 u106 106) u107 107),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1594 93),Z6390,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2942,Z4144⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4497 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1120,(R (R (R Z5639 u56 56) u107 107) u120 120),Z1120,Z1120⟩,⟨(R u103 Z2012 103),Z6809,(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z3372⟩,⟨⟨Z328,(R Z4808 u112 112),Z328,Z328⟩,⟨(R u29 Z1261 29),Z5968,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u49 Z2493 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3613⟩,⟨⟨(R u76 Z497 76),Z5147,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1488 93),Z6244,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z7611 u64 64),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3823⟩,⟨⟨(R Z906 u20 20),Z5434,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6436,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,Z3017,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4226 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z923 84),(R Z5447 u106 106),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6458,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z164 u20 20),(R Z4516 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1134,(R Z5656 u106 106),Z1134,Z1134⟩,⟨(R u103 Z2026 103),Z6857,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z3388⟩,⟨⟨(R u103 Z333 103),(R Z4821 u112 112),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1286 93),Z5982,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u49 Z2505 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3618⟩,⟨⟨Z524,(R (R Z5172 u106 106) u107 107),Z524,Z524⟩,⟨(R u93 Z1493 93),Z6258,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7666 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z969 84),(R (R (R Z5490 u56 56) u106 106) u120 120),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1765,Z6536,Z1765,Z1765⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨Z255,(R Z4603 u112 112),Z255,Z255⟩,⟨Z1158,(R (R Z5704 u56 56) u120 120),Z1158,Z1158⟩,⟨Z2156,(R (R (R Z7071 u16 16) u80 80) u92 92),Z2156,Z2156⟩,Z3462⟩,⟨⟨Z359,Z4858,Z359,Z359⟩,⟨Z1330,(R (R Z6042 u16 16) u80 80),Z1330,Z1330⟩,⟨(R u49 Z2523 49),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3671⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z5228 u106 106),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6312 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2757 u56 56),Z7773,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4384 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z5535 u106 106),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1894 u39 39),(R Z6598 u64 64),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z3259⟩,⟨⟨Z281,(R (R (R Z4678 u56 56) u107 107) u120 120),Z281,Z281⟩,⟨Z1193,(R Z5746 u112 112),Z1193,Z1193⟩,⟨(R u109 Z2317 109),Z7219,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3506⟩,⟨⟨Z392,(R (R Z5069 u56 56) u120 120),Z392,Z392⟩,⟨Z1375,Z6096,Z1375,Z1375⟩,⟨(R u113 Z2555 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3737⟩,⟨⟨(R Z718 u80 80),Z5257,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u103 Z2830 103),(R Z4012 u100 100)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4451 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1098,(R Z5580 u112 112),Z1098,Z1098⟩,⟨Z1966,Z6704,Z1966,Z1966⟩,Z3331⟩,⟨⟨Z297,Z4769,Z297,Z297⟩,⟨Z1230,(R (R (R Z5849 u56 56) u106 106) u120 120),Z1230,Z1230⟩,⟨(R u45 Z2395 45),(R (R Z7399 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3566⟩,⟨⟨Z455,(R (R Z5123 u56 56) u120 120),Z455,Z455⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z6178,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u113 Z2603 113),Z7573,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3797⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5303 u56 56) u112 112) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1628 u64 64),Z6410,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u62 Z2963 62),(R (R Z4175 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4234 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z927,(R Z5457 u106 106),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6474,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3038⟩,⟨⟨(R u84 Z173 84),(R (R Z4537 u56 56) u120 120),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1142,Z5662,Z1142,Z1142⟩,⟨Z2030,(R (R Z6934 u16 16) u80 80),Z2030,Z2030⟩,Z3399⟩,⟨⟨Z340,(R Z4831 u106 106),Z340,Z340⟩,⟨Z1304,Z5994,Z1304,Z1304⟩,⟨(R u113 Z2510 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3633⟩,⟨⟨(R Z533 u12 12),(R (R (R Z5179 u56 56) u107 107) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1497 93),Z6280,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2693 49),(R Z7687 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4334,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R Z5498 u107 107),Z980,Z980⟩,⟨Z1819,Z6550,Z1819,Z1819⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z261,(R (R Z4607 u56 56) u120 120),Z261,Z261⟩,⟨Z1167,(R Z5719 u107 107),Z1167,Z1167⟩,⟨Z2205,(R (R Z7078 u16 16) u80 80),Z2205,Z2205⟩,Z3467⟩,⟨⟨Z366,(R Z4871 u112 112),Z366,Z366⟩,⟨(R Z1356 u92 92),Z6052,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u49 Z2527 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3689⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5236,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),(R (R Z6320 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7806,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4402 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R (R Z5547 u56 56) u100 100) u120 120),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1925,Z6610,Z1925,Z1925⟩,(R u124 Z3297 124)⟩,⟨⟨Z285,(R (R (R Z4693 u56 56) u112 112) u120 120),Z285,Z285⟩,⟨Z1197,(R (R (R (R Z5770 u56 56) u100 100) u106 106) u120 120),Z1197,Z1197⟩,⟨(R u109 Z2323 109),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3531⟩,⟨⟨Z402,Z5091,Z402,Z402⟩,⟨Z1382,Z6114,Z1382,Z1382⟩,⟨Z2575,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2575,Z2575⟩,Z3761⟩,⟨⟨Z722,(R (R Z5264 u56 56) u120 120),Z722,Z722⟩,⟨(R u93 Z1581 93),(R Z6358 u92 92),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2893,(R (R Z4034 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4466,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1107,(R Z5602 u107 107),Z1107,Z1107⟩,⟨Z1973,(R (R (R Z6782 u16 16) u80 80) u92 92),Z1973,Z1973⟩,Z3339⟩,⟨⟨Z302,(R (R Z4780 u56 56) u120 120),Z302,Z302⟩,⟨(R u84 Z1238 84),(R (R (R Z5865 u56 56) u112 112) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2424 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3585⟩,⟨⟨Z477,(R (R Z5134 u56 56) u120 120),Z477,Z477⟩,⟨(R u29 Z1475 29),Z6194,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2613 113),(R Z7580 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3811⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5419,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6418,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u124 Z2976 124),Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4250,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,Z5463,Z954,Z954⟩,⟨Z1730,(R Z6498 u92 92),Z1730,Z1730⟩,(R u124 Z3080 124)⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4556 u100 100),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1146,(R (R Z5676 u56 56) u120 120),Z1146,Z1146⟩,⟨(R Z2052 u39 39),(R (R Z6941 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3428⟩,⟨⟨(R u103 Z344 103),(R Z4839 u100 100),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1311,Z6008,Z1311,Z1311⟩,⟨(R u113 Z2514 113),(R (R Z7432 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3641⟩,⟨⟨(R u76 Z543 76),(R (R Z5189 u56 56) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1501 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2734,Z7733,Z2734,Z2734⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4354 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1019 84),(R Z5516 u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1825,Z6560,Z1825,Z1825⟩,Z3211⟩,⟨⟨Z265,(R (R Z4654 u106 106) u112 112),Z265,Z265⟩,⟨Z1172,(R (R Z5732 u106 106) u107 107),Z1172,Z1172⟩,⟨(R Z2212 u44 44),(R Z7151 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3493⟩,⟨⟨(R Z377 u16 16),(R Z4888 u106 106),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1360,Z6066,Z1360,Z1360⟩,⟨(R u49 Z2531 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3710⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5243 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R (R Z6332 u16 16) u80 80),Z1553,Z1553⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7817 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,(R (R Z3958 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,Z4418,Z88,Z88⟩,⟨Z1065,(R (R Z5566 u106 106) u107 107),Z1065,Z1065⟩,⟨Z1940,Z6658,Z1940,Z1940⟩,Z3319⟩,⟨⟨Z289,(R Z4707 u112 112),Z289,Z289⟩,⟨Z1201,(R (R (R Z5803 u56 56) u107 107) u120 120),Z1201,Z1201⟩,⟨(R u109 Z2328 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3542⟩,⟨⟨(R u1 Z408 1),Z5101,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1407 u92 92),Z6130,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2579 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3765⟩,⟨⟨(R Z748 u16 16),(R Z5279 u107 107),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),Z6378,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2921 113),Z4124⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4487 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1116,(R (R (R Z5613 u56 56) u100 100) u120 120),Z1116,Z1116⟩,⟨(R u103 Z2009 103),(R (R Z6791 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3355⟩,⟨⟨Z317,(R Z4803 u100 100),Z317,Z317⟩,⟨(R Z1251 u120 120),Z5958,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7411 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3594⟩,⟨⟨(R u76 Z488 76),(R Z5142 u107 107),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1485 93),Z6222,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2617 113),Z7606,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3820⟩,⟨⟨Z883,(R Z5426 u112 112),Z883,Z883⟩,⟨(R Z1654 u92 92),Z6430,(R Z1654 u92 92),(R Z1654 u92 92)⟩,Z3011,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z960 u20 20),(R Z5474 u106 106),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z6516 u92 92),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨(R u65 Z221 65),(R Z4588 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1151,(R Z5692 u106 106),Z1151,Z1151⟩,⟨(R u45 Z2084 45),Z6956,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3455⟩,⟨⟨Z353,(R (R Z4845 u56 56) u120 120),Z353,Z353⟩,⟨Z1321,(R Z6028 u64 64),Z1321,Z1321⟩,⟨(R u113 Z2518 113),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3649⟩,⟨⟨Z555,(R Z5216 u107 107),Z555,Z555⟩,⟨(R u29 Z1505 29),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u62 Z2751 62),Z7746,(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4374,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1027 84),(R Z5526 u107 107),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1834,Z6580,Z1834,Z1834⟩,Z3246⟩,⟨⟨Z270,(R (R (R Z4658 u56 56) u106 106) u120 120),Z270,Z270⟩,⟨Z1183,(R (R Z5738 u107 107) u112 112),Z1183,Z1183⟩,⟨(R u109 Z2313 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3500⟩,⟨⟨Z383,(R (R Z4900 u56 56) u120 120),Z383,Z383⟩,⟨Z1365,Z6082,Z1365,Z1365⟩,⟨(R u113 Z2551 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3719⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5251 u106 106),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 Z1557 29),(R (R Z6338 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R Z2810 u39 39) u56 56),Z3999⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4434,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),(R (R Z5572 u107 107) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1949 u46 46),Z6666,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3324⟩,⟨⟨Z293,(R Z4758 u100 100),Z293,Z293⟩,⟨Z1215,(R (R (R (R Z5839 u56 56) u106 106) u107 107) u120 120),Z1215,Z1215⟩,⟨(R u45 Z2383 45),(R Z7332 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3550⟩,⟨⟨(R u65 Z440 65),(R Z5110 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1411 u92 92),Z6148,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2589 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3773⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5294 u56 56) u106 106) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1595 93),(R Z6398 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2946,Z4146⟩⟩,⟨⟨⟨Z139,(R (R Z4498 u56 56) u120 120),Z139,Z139⟩,⟨Z1122,(R (R (R Z5643 u56 56) u112 112) u120 120),Z1122,Z1122⟩,⟨(R u103 Z2013 103),Z6810,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3373⟩,⟨⟨Z329,(R (R Z4809 u56 56) u120 120),Z329,Z329⟩,⟨(R u29 Z1266 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u49 Z2495 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3614⟩,⟨⟨(R u76 Z499 76),(R (R (R Z5153 u56 56) u100 100) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1489 93),Z6248,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7638 u92 92),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3824⟩,⟨⟨(R Z907 u20 20),(R Z5436 u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1658 u80 80) u92 92),Z6440,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,Z3018,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4227 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z924 84),(R Z5448 u107 107),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6462,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u124 Z3030 124)⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4527 u106 106),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1135,(R Z5657 u107 107),Z1135,Z1135⟩,⟨(R u103 Z2027 103),(R Z6862 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3390⟩,⟨⟨Z334,(R (R Z4822 u56 56) u120 120),Z334,Z334⟩,⟨(R u93 Z1287 93),(R Z5988 u92 92),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩,⟨⟨Z525,(R (R (R Z5174 u56 56) u106 106) u120 120),Z525,Z525⟩,⟨(R u93 Z1494 93),Z6260,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7679,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4326,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z970 84),(R Z5493 u106 106),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1788 u39 39),Z6538,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z256,(R Z4604 u112 112),Z256,Z256⟩,⟨Z1160,(R (R Z5711 u100 100) u107 107),Z1160,Z1160⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z7073 u16 16) u80 80),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3463⟩,⟨⟨Z360,(R Z4859 u100 100),Z360,Z360⟩,⟨Z1353,(R (R Z6044 u16 16) u80 80),Z1353,Z1353⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3672⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5229 u107 107),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6314 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2770,Z7774,Z2770,Z2770⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4388,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z5536 u107 107),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6600 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z3260⟩,⟨⟨Z282,(R (R (R Z4679 u56 56) u107 107) u120 120),Z282,Z282⟩,⟨Z1194,(R (R Z5749 u56 56) u120 120),Z1194,Z1194⟩,⟨(R u109 Z2319 109),Z7233,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3524⟩,⟨⟨Z398,Z5072,Z398,Z398⟩,⟨Z1376,Z6108,Z1376,Z1376⟩,⟨(R u113 Z2556 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3756⟩,⟨⟨(R Z719 u80 80),(R Z5261 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1568 29),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2831,(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4452 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1099,(R (R Z5583 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1969,Z6766,Z1969,Z1969⟩,Z3333⟩,⟨⟨Z298,Z4770,Z298,Z298⟩,⟨(R u84 Z1232 84),(R (R (R (R Z5853 u56 56) u107 107) u112 112) u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u45 Z2398 45),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3575⟩,⟨⟨Z459,Z5127,Z459,Z459⟩,⟨(R u29 Z1468 29),Z6182,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2604 113),Z7576,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3799⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5306 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6412,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u62 Z2964 62),(R (R Z4176 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4235 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R Z5458 u107 107),Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6478,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3043⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z4538 u56 56) u120 120),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1143,(R (R (R Z5668 u56 56) u100 100) u120 120),Z1143,Z1143⟩,⟨Z2041,(R (R (R Z6935 u16 16) u80 80) u92 92),Z2041,Z2041⟩,Z3417⟩,⟨⟨(R u103 Z341 103),(R (R Z4834 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1307,Z5996,Z1307,Z1307⟩,⟨(R u113 Z2511 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3635⟩,⟨⟨(R Z536 u12 12),(R Z5182 u107 107),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1498 93),Z6288,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2708 113),(R Z7697 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4336,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z988,(R (R (R Z5499 u56 56) u112 112) u120 120),Z988,Z988⟩,⟨Z1821,Z6552,Z1821,Z1821⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z262,(R (R Z4608 u56 56) u120 120),Z262,Z262⟩,⟨Z1169,(R Z5720 u112 112),Z1169,Z1169⟩,⟨Z2209,(R (R Z7079 u16 16) u80 80),Z2209,Z2209⟩,Z3488⟩,⟨⟨Z369,(R (R Z4872 u56 56) u120 120),Z369,Z369⟩,⟨(R Z1357 u92 92),Z6054,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u49 Z2528 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3691⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5238,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2783 u120 120),(R Z7807 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4403 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z5552 u106 106),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1934,Z6614,Z1934,Z1934⟩,(R (R (R Z3314 u112 112) u120 120) u126 126)⟩,⟨⟨Z286,(R (R (R Z4694 u56 56) u112 112) u120 120),Z286,Z286⟩,⟨Z1198,(R (R (R (R Z5779 u56 56) u100 100) u112 112) u120 120),Z1198,Z1198⟩,⟨(R u109 Z2324 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3533⟩,⟨⟨(R Z403 u80 80),Z5093,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1383,Z6118,Z1383,Z1383⟩,⟨(R u49 Z2576 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3762⟩,⟨⟨Z724,Z5267,Z724,Z724⟩,⟨(R u93 Z1582 93),Z6362,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2895 49),(R (R Z4035 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4470,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,(R Z5603 u112 112),Z1108,Z1108⟩,⟨Z1974,(R (R Z6783 u16 16) u80 80),Z1974,Z1974⟩,Z3351⟩,⟨⟨Z305,Z4783,Z305,Z305⟩,⟨(R u84 Z1239 84),(R (R Z5894 u16 16) u80 80),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z7408 u16 16) u80 80),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,Z3586⟩,⟨⟨Z478,Z5137,Z478,Z478⟩,⟨(R u29 Z1477 29),Z6198,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2614 113),(R Z7582 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3813⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5422,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1641,Z6420,Z1641,Z1641⟩,(R u124 Z2987 124),Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4252,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z957 u20 20),(R Z5464 u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1735,(R Z6500 u92 92),Z1735,Z1735⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z4568 u100 100) u107 107),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1147,(R (R Z5687 u106 106) u107 107),Z1147,Z1147⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6943 u16 16) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3451⟩,⟨⟨(R u103 Z345 103),Z4840,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1315,Z6010,Z1315,Z1315⟩,⟨(R u113 Z2515 113),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3642⟩,⟨⟨(R u76 Z544 76),Z5208,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1502 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u62 Z2742 62),Z7742,(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4356 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1021 84),(R (R Z5517 u56 56) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1828,Z6564,Z1828,Z1828⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z266,(R (R Z4655 u106 106) u112 112),Z266,Z266⟩,⟨Z1173,(R (R Z5733 u106 106) u112 112),Z1173,Z1173⟩,⟨(R u45 Z2303 45),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3495⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4890 u56 56) u107 107) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1362,Z6070,Z1362,Z1362⟩,⟨(R u49 Z2532 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3715⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5246,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2787,Z3980⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4422,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),(R (R Z5567 u106 106) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,Z6660,Z1943,Z1943⟩,Z3320⟩,⟨⟨Z290,(R (R Z4718 u56 56) u120 120),Z290,Z290⟩,⟨Z1203,(R (R (R Z5807 u56 56) u112 112) u120 120),Z1203,Z1203⟩,⟨(R u109 Z2364 109),Z7320,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3545⟩,⟨⟨(R u1 Z414 1),Z5103,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1408 u92 92),Z6134,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2586 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3767⟩,⟨⟨Z750,(R (R Z5281 u56 56) u120 120),Z750,Z750⟩,⟨(R u93 Z1592 93),Z6382,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2933 113),Z4136⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4492 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1117,(R (R Z5621 u56 56) u120 120),Z1117,Z1117⟩,⟨(R u103 Z2010 103),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z3357⟩,⟨⟨(R Z322 u39 39),Z4804,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1254,Z5960,Z1254,Z1254⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R Z7412 u16 16) u80 80) u92 92),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3595⟩,⟨⟨Z491,(R Z5143 u112 112),Z491,Z491⟩,⟨(R u93 Z1486 93),Z6228,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2626,Z7609,Z2626,Z2626⟩,Z3821⟩,⟨⟨Z900,(R (R Z5427 u56 56) u120 120),Z900,Z900⟩,⟨(R (R Z1655 u80 80) u92 92),Z6432,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,Z3012,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4318,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z962,(R Z5475 u107 107),Z962,Z962⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6524 u92 92),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u124 Z3089 124)⟩,⟨⟨Z244,(R Z4594 u106 106),Z244,Z244⟩,⟨Z1154,(R (R (R Z5694 u56 56) u107 107) u120 120),Z1154,Z1154⟩,⟨(R u45 Z2089 45),Z6979,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3456⟩,⟨⟨Z354,(R Z4852 u106 106),Z354,Z354⟩,⟨Z1322,Z6030,Z1322,Z1322⟩,⟨(R u113 Z2519 113),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3651⟩,⟨⟨(R Z564 u107 107),(R (R Z5218 u56 56) u120 120),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u29 Z1506 29),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 Z2752 62),(R Z7747 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4376,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1028 84),(R Z5527 u112 112),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1837,Z6582,Z1837,Z1837⟩,Z3247⟩,⟨⟨Z275,(R (R (R Z4660 u56 56) u106 106) u120 120),Z275,Z275⟩,⟨Z1184,(R (R (R Z5739 u56 56) u107 107) u120 120),Z1184,Z1184⟩,⟨(R u109 Z2314 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3501⟩,⟨⟨Z385,Z5058,Z385,Z385⟩,⟨Z1368,Z6086,Z1368,Z1368⟩,⟨(R u113 Z2552 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3722⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5252 u107 107),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1564 29),(R (R Z6340 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u103 Z2827 103),Z4002⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4435,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z5573 u56 56) u107 107) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1950 u46 46),Z6668,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3325⟩,⟨⟨Z294,(R Z4761 u106 106),Z294,Z294⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5842 u106 106) u107 107),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u45 Z2385 45),Z7341,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3555⟩,⟨⟨(R u65 Z441 65),(R (R Z5111 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,Z6150,Z1414,Z1414⟩,⟨(R u49 Z2590 49),Z7509,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3793⟩,⟨⟨(R Z774 u80 80),(R Z5297 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1604,Z6402,Z1604,Z1604⟩,(R u62 Z2952 62),(R Z4149 u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z4499 u56 56) u120 120),Z141,Z141⟩,⟨Z1124,(R Z5646 u112 112),Z1124,Z1124⟩,⟨(R u103 Z2022 103),Z6824,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3375⟩,⟨⟨(R u103 Z330 103),(R Z4816 u100 100),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1267 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u49 Z2497 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3615⟩,⟨⟨Z502,(R Z5159 u107 107),Z502,Z502⟩,⟨(R u93 Z1490 93),(R Z6252 u92 92),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7641 u92 92),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3825⟩,⟨⟨(R u84 Z920 84),(R (R Z5439 u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1659,Z6444,Z1659,Z1659⟩,(R Z3021 u60 60),(R Z4216 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24617 ok24617)
