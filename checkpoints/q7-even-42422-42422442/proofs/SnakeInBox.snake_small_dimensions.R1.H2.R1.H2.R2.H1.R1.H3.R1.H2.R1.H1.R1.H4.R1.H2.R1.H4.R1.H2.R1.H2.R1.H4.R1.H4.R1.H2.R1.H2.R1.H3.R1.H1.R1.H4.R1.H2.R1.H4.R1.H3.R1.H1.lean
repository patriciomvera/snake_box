import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s31944 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001475) (lf 57349) (lf 57349)) (node (lf 128104447385737) (lf 963862685006020648) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432077) (lf 1130537656955863062) (lf 14027432077) (lf 14027432077)) (node (lf 139654017630382) (lf 747680004737122326) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 13490266249) (lf 1144030862041055299) (lf 13490266249) (lf 13490266249)) (node (lf 3691421747) (lf 9371909855430677545006) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 1044943975603830854) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577798361) (lf 1153052357497307172) (lf 16577798361) (lf 16577798361))) (node (node (lf 3557007381) (lf 109962437656616) (lf 3557007381) (lf 3557007381)) (node (lf 2056381) (lf 9371909869724328706120) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 5534689829625983565832) (lf 6510338135) (lf 6510338135)) (node (lf 3195149) (lf 8560262142076933308496) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 13690847308) (lf 1351717) (lf 1351717)) (node (lf 125358554284164) (lf 1107970729880502284) (lf 125358554284164) (lf 125358554284164)) (node (lf 7047274535) (lf 9076861010750892507148) (lf 7047274535) (lf 7047274535)) (lf 3408225))) (node (node (node (lf 1335443) (lf 819749701120606252) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 7822230229749414133804) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 1130533259848810532) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 1153035863883120662) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246859) (lf 6641584557038233780252) (lf 10537246859) (lf 10537246859)) (node (lf 134702322573477) (lf 7822320306140008218676) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401685) (lf 1130531063778312272) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 1153040263003439142) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 117659287601196) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 1130485978969063432) (lf 8389140541) (lf 8389140541)) (node (lf 141302345490641) (lf 738665108900970504) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260709) (lf 9076843038133824847960) (lf 3260709) (lf 3260709))) (node (node (lf 8412526037914533249156) (lf 139652339056726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 126458200121478) (lf 1044920335231418382) (lf 126458200121478) (lf 126458200121478)) (node (lf 15503777959) (lf 747675606690611214) (lf 15503777959) (lf 15503777959)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 918833285130903604) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 7527172396562072010796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 1130531060959739942) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 8560036937906308562980) (lf 16443547861) (lf 16443547861))) (node (node (lf 1171471) (lf 9297942725255005323292) (lf 1171471) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 9371846809433940754486) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564368585) (lf 1130534362850115672) (lf 14564368585) (lf 14564368585)) (node (lf 115457101795695841518534718) (lf 1098992666072973360) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5972877321) (lf 105565196386356) (lf 5972877321) (lf 5972877321)) (node (lf 16980091037) (lf 1130531058946473992) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 140746615554056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440955)) (node (node (lf 127005875364007) (lf 7379481348182792060968) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012103) (lf 891797948303196180) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 675621311187435540) (lf 1941613) (lf 1941613)) (lf 3473789))) (node (node (node (lf 11208302727) (lf 918839882200670272) (lf 11208302727) (lf 11208302727)) (node (lf 131404458746023) (lf 7896017207143898185774) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832803989) (lf 138004279394352) (lf 14832803989) (lf 14832803989)) (node (lf 17114783959) (lf 7969930278730879074340) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026907785) (lf 918820091125661724) (lf 14026907785) (lf 14026907785)) (node (lf 532535) (lf 7896125303430559924288) (lf 532535) (lf 532535)) (node (lf 1728715) (lf 1130534364192292972) (lf 1728715) (lf 1728715)) (node (lf 17248821441) (lf 8560226107782356140102) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312397) (lf 138550679928886) (lf 10537312397) (lf 10537312397)) (node (lf 17248559295) (lf 738675560435449868) (lf 17248559295) (lf 17248559295)) (node (lf 7315693605) (lf 9076861008551869251592) (lf 7315693605) (lf 7315693605)) (lf 3391821)) (node (node (lf 2751782921) (lf 7896026211044618059816) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 1130493676490096662) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598604) (lf 7969930269934786052116) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 1008895937198424092)))) (node (node (node (node (lf 548871) (lf 17046683715) (lf 548871) (lf 548871)) (node (lf 1044928033423917192) (lf 9298167911833444024360) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906480269) (lf 747687708499165220) (lf 15906480269) (lf 15906480269)) (node (lf 7449976881) (lf 936831191234248726) (lf 7449976881) (lf 7449976881))) (node (node (lf 11476770955) (lf 98966515908636) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 7379517383576880857140) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 1071965573368102982) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248887001) (lf 1044926379994775590) (lf 17248887001) (lf 17248887001))) (node (node (lf 99516339626131) (lf 117659019165736) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056383) (lf 1144031961552699470) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 7674512142180183867400) (lf 8523604055) (lf 8523604055)) (node (lf 3424531) (lf 9076770976141740277840) (lf 3424531) (lf 3424531))) (node (node (lf 88255274378863047984037892) (lf 139651667968076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848834) (lf 698140415144149006) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798663) (lf 675618012652552206) (lf 7986798663) (lf 7986798663)) (lf 3514795))) (node (node (node (lf 1409359877) (lf 94568939372588) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 9371756731943835041836) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223437) (lf 1130537657895387172) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 1153040261929697302) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835723) (lf 7895963154052764991516) (lf 112711552835723) (lf 112711552835723)) (node (lf 846776247694688404) (lf 8265060178308352278580) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510288981) (lf 1130534362313244752) (lf 6510288981) (lf 6510288981)) (node (lf 1711436586065690684) (lf 1153052357631524902) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 118209782145171) (lf 98967723868206) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094009373) (lf 1130494775062216712) (lf 4094009373) (lf 4094009373)) (node (lf 17248821469) (lf 8707601867903835865096) (lf 17248821469) (lf 17248821469)) (node (lf 3227943) (lf 1153051261475323992) (lf 3227943) (lf 3227943))) (node (node (lf 88858040197222780681601030) (lf 6420241649148895789096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 1130534357884059662) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 972855590743572494) (lf 15638257865) (lf 15638257865)) (lf 3342709))) (node (node (node (lf 1006706695) (lf 1008905283517022260) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060967) (lf 8265060173910305767468) (lf 61026184060967) (lf 61026184060967)) (node (lf 1089988771796639890) (lf 1130534359494672422) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104664461493) (lf 936838887815643172) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9961593105863866925062) (lf 7527091322972686172188) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802505322663) (lf 8265060179407863906358) (lf 135802505322663) (lf 135802505322663)) (node (lf 778315) (lf 140751985139800) (lf 778315) (lf 778315)) (node (lf 9445881521099734106302) (lf 1071975465952673840) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 729109) (lf 116560312827956) (lf 729109) (lf 729109)) (node (lf 8523358271) (lf 1130534357481406472) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 8707754990291166740488) (lf 1876131) (lf 1876131)) (lf 3408193)) (node (node (lf 8486322024707362447522) (lf 8264925063722461151272) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912455614601) (lf 972862741596012564) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389501005) (lf 1153003977911222292) (lf 8389501005) (lf 8389501005)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 109962102161480) (lf 13355835527) (lf 13355835527)) (node (lf 1071952929991475342) (lf 7896026214343152943150) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106587207) (lf 138004682096688) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 9002947946860493013028) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 1008892084881047580) (lf 1204243) (lf 1204243)) (node (lf 434217) (lf 1008911876090347584) (lf 434217) (lf 434217)) (node (lf 1663131) (lf 1108015261108060268) (lf 1663131) (lf 1663131)) (node (lf 3195139) (lf 8560262136579375169606) (lf 3195139) (lf 3195139))) (node (node (lf 14832345229) (lf 12885540928) (lf 14832345229) (lf 14832345229)) (node (lf 614467) (lf 137998104920076) (lf 614467) (lf 614467)) (node (lf 1908965) (lf 7305649320498383061004) (lf 1908965) (lf 1908965)) (lf 3457359)) (node (node (lf 26940786647049) (lf 7379562412976084877352) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772246155) (lf 891797948437413910) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413527748780) (lf 9003074038853966594068) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 12080930868)))) (node (node (node (node (lf 1138821) (lf 819747502097350696) (lf 1138821) (lf 1138821)) (node (lf 3154468875) (lf 7895990184446622285868) (lf 3154468875) (lf 3154468875)) (node (lf 61028331806735) (lf 891802896575283236) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315726417) (lf 1107967979624464406) (lf 7315726417) (lf 7315726417))) (node (node (lf 7453250302387237781643) (lf 112160655638556) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 9297978767246163886132) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571270) (lf 1107994370387132486) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140753999036632) (lf 140748628820006) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 117108525670533) (lf 95669054717996) (lf 117108525670533) (lf 117108525670533)) (node (lf 1400987) (lf 10402881584) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 6051207670890045292552) (lf 17114587351) (lf 17114587351)) (node (lf 3391773) (lf 1153049061915164752) (lf 3391773) (lf 3391773))) (node (node (lf 125905692598437) (lf 16912449614) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768159698950) (lf 1130494775464869902) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 738668407435853838) (lf 16577798375) (lf 16577798375)) (lf 3178857))) (node (node (node (lf 2483200005) (lf 1135001675037114412) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 8264961094718503436332) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432137) (lf 137999849750566) (lf 14027432137) (lf 14027432137)) (node (lf 16980549875) (lf 8781713111068560949270) (lf 16980549875) (lf 16980549875))) (node (node (lf 11611119757) (lf 7527046286976412385308) (lf 11611119757) (lf 11611119757)) (node (lf 9002857884217955877012) (lf 8265096207105371308084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509781) (lf 1130538760359821392) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513900345000124) (lf 1062958370958917680) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 117659959222418) (lf 112161863598126) (lf 117659959222418) (lf 117659959222418)) (node (lf 12953559213) (lf 891797947497889800) (lf 12953559213) (lf 12953559213)) (node (lf 17248821457) (lf 8560036922513145774088) (lf 17248821457) (lf 17248821457)) (node (lf 3375405) (lf 9076861061328427384936) (lf 3375405) (lf 3375405))) (node (node (lf 88859811120685952352403462) (lf 7527046293573482151976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 140754333843470) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638012073) (lf 140747018207246) (lf 15638012073) (lf 15638012073)) (lf 3342711))) (node (node (node (lf 1543626759) (lf 864791194952532022) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 7896161321232462676012) (lf 61026049777679) (lf 61026049777679)) (node (lf 1531272257522515988) (lf 140754334040102) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023543) (lf 1071946878650023972) (lf 2023543) (lf 2023543))) (node (node (lf 95667109314694) (lf 7527136358968959959068) (lf 95667109314694) (lf 95667109314694)) (node (lf 1107989974220161190) (lf 1135007169977630774) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810643) (lf 1130533264412213352) (lf 1810643) (lf 1810643)) (node (lf 17249067261) (lf 1071984262045827120) (lf 17249067261) (lf 17249067261))) (node (node (lf 237595) (lf 139650057355316) (lf 237595) (lf 237595)) (node (lf 12953575607) (lf 1130538755527983112) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 1153035862943596552) (lf 1990891) (lf 1990891)) (lf 3547567)) (node (node (lf 1384489) (lf 7822230227550390878248) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 1062934734143586324) (lf 14564335817) (lf 14564335817)) (node (lf 68726792233005) (lf 7674584206371291693076) (lf 68726792233005) (lf 68726792233005)) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 1135017068199903304) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416622125) (lf 8265006131814288850990) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426781003847) (lf 138005219033136) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310192311) (lf 8707836070477622345764) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12013707411) (lf 9298122869240100470812) (lf 12013707411) (lf 12013707411)) (node (lf 499739) (lf 8265096213702441074752) (lf 499739) (lf 499739)) (node (lf 16980386013) (lf 140754334613612) (lf 16980386013) (lf 16980386013)) (node (lf 3482023) (lf 8707908146763358076998) (lf 3482023) (lf 3482023))) (node (node (lf 1843393) (lf 138551351017536) (lf 1843393) (lf 1843393)) (node (lf 13758963845) (lf 1130522263121756172) (lf 13758963845) (lf 13758963845)) (node (lf 15906676901) (lf 1153011673955860492) (lf 15906676901) (lf 15906676901)) (lf 3359063)) (node (node (lf 57727112224777) (lf 900812289685913640) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495254455284244554) (lf 972862741730230294) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 7449731119) (lf 6125057705276382412822) (lf 7449731119) (lf 7449731119)) (lf 12885426211)))) (node (node (node (node (lf 1204359) (lf 1134999476013858856) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 7084360466799689891884) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929432590) (lf 1130522264732368932) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577299093589848621104) (lf 8560181045397803286550) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 42334217805837) (lf 123155772080156) (lf 42334217805837) (lf 42334217805837)) (node (lf 7852171301) (lf 7896071253637961613364) (lf 7852171301) (lf 7852171301)) (node (lf 9076798002144061472918) (lf 140754334302278) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 8560226090190170095654) (lf 2072827) (lf 2072827))) (node (node (lf 954862087519248530) (lf 109962706092076) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548349) (lf 698136016694919176) (lf 1548349) (lf 1548349)) (node (lf 1585320401457315920) (lf 7969669054559328321544) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522845) (lf 1153052360450097232) (lf 3522845) (lf 3522845))) (node (node (lf 125906229436549) (lf 138552693194836) (lf 125906229436549) (lf 125906229436549)) (node (lf 126458200129735) (lf 1130512367651176462) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040911047) (lf 8560027918612425900046) (lf 16040911047) (lf 16040911047)) (lf 3285391))) (node (node (node (lf 1122437) (lf 819754099167117364) (lf 1122437) (lf 1122437)) (node (lf 846771849111306380) (lf 7896071249239915102252) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 1130517866820010022) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 747687701318516772) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112710479093893) (lf 6641611578635998052380) (lf 112710479093893) (lf 112710479093893)) (node (lf 7986405415) (lf 7896071254737473241142) (lf 7986405415) (lf 7986405415)) (node (lf 15101272279) (lf 1130531064315183192) (lf 15101272279) (lf 15101272279)) (node (lf 14093884496544902529118) (lf 972891874627551280) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1543675913) (lf 123156980039726) (lf 1543675913) (lf 1543675913)) (node (lf 12685058205) (lf 972852292208517128) (lf 12685058205) (lf 12685058205)) (node (lf 827459) (lf 936823494652854280) (lf 827459) (lf 827459)) (node (lf 3424567) (lf 1153052362329145452) (lf 3424567) (lf 3424567))) (node (node (lf 100616656707719) (lf 9297933724652820332584) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101532535098593321030) (lf 1130493676355878932) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15906726059) (lf 1153040261392826382) (lf 15906726059) (lf 15906726059)) (lf 3375485))) (node (node (node (lf 4764917767) (lf 1135007169977540662) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122137102) (lf 9371909854331165917228) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916693) (lf 138002668585008) (lf 14295916693) (lf 14295916693)) (node (lf 17114783987) (lf 7674737337554715590692) (lf 17114783987) (lf 17114783987))) (node (node (lf 1171593) (lf 8265006121918684200988) (lf 1171593) (lf 1171593)) (node (lf 9076653868811560468630) (lf 9298167919530025418806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 1130537662458789992) (lf 1827027) (lf 1827027)) (node (lf 17249067201) (lf 1108015258624950320) (lf 17249067201) (lf 17249067201))) (node (node (lf 1286173) (lf 12214452278) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 698139315498287116) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 1153040260990173192) (lf 1876069) (lf 1876069)) (lf 3260743)) (node (node (lf 57727112241189) (lf 7084369471799921393704) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564270217) (lf 1130538756333289492) (lf 14564270217) (lf 14564270217)) (node (lf 139104127590605) (lf 1071938082557001748) (lf 139104127590605) (lf 139104127590605)) (lf 756694358065217564))) (node (node (node (lf 11342520455) (lf 1135019267223158860) (lf 11342520455) (lf 11342520455)) (node (lf 35737416605737) (lf 918829986730311726) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441748167) (lf 1130517868967493702) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896681) (lf 9076843009546522525732) (lf 16577896681) (lf 16577896681))) (node (node (lf 7748434236364146507923) (lf 95668786282536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 9371954901322555981888) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 140754334629998) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 9076861042636729712710) (lf 3211529) (lf 3211529))) (node (node (lf 1351843) (lf 117661166649416) (lf 1351843) (lf 1351843)) (node (lf 15369609349) (lf 1130533258238197772) (lf 15369609349) (lf 15369609349)) (node (lf 1892455) (lf 7969930265536739541004) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 7046766601) (lf 9298059825442386935848) (lf 7046766601) (lf 7046766601)) (node (lf 13758980237) (lf 1062934734277804054) (lf 13758980237) (lf 13758980237)) (node (lf 139654017663206) (lf 7969732112650693017622) (lf 139654017663206) (lf 139654017663206)) (lf 13422362691))))) (node (node (node (node (node (lf 90117) (lf 15033172035) (lf 90117) (lf 90117)) (node (lf 92919873962120) (lf 1008898681950814248) (lf 92919873962120) (lf 92919873962120)) (node (lf 130306155323533) (lf 1130538756467507222) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 8781397859094644441110) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 900812293645844612) (lf 92369446043676) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3691405331) (lf 9298167915131978907694) (lf 3691405331) (lf 3691405331)) (node (lf 135804250415255) (lf 1130531063107223622) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248985321) (lf 891803990382477350) (lf 17248985321) (lf 17248985321))) (node (node (lf 5704491029) (lf 112161460944936) (lf 5704491029) (lf 5704491029)) (node (lf 1564851) (lf 9298167931624653324364) (lf 1564851) (lf 1564851)) (node (lf 6510338127) (lf 6051198663690790535176) (lf 6510338127) (lf 6510338127)) (node (lf 3244301) (lf 8707836094666878156880) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 117661435084876) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358554316932) (lf 1130538755796418572) (lf 125358554316932) (lf 125358554316932)) (node (lf 7986864231) (lf 6051198666989325418510) (lf 7986864231) (lf 7986864231)) (lf 3440993))) (node (node (node (lf 729663413244969092) (lf 864785697394393132) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 26941055082509) (lf 7896017206044386557996) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223439) (lf 1071946881670430756) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 8560262110191096102934) (lf 16443662515) (lf 16443662515))) (node (node (lf 11610988683) (lf 6715371533333206204444) (lf 11610988683) (lf 11610988683)) (node (lf 103915996881045) (lf 7896107282434980642868) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348809) (lf 1062963871671484496) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436586065756268) (lf 9076843010646034153510) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3691175955) (lf 123156845821996) (lf 3691175955) (lf 3691175955)) (node (lf 4094074925) (lf 738675560167014408) (lf 4094074925) (lf 4094074925)) (node (lf 15101321425) (lf 7674584199774221926408) (lf 15101321425) (lf 15101321425)) (node (lf 3309861) (lf 1153049062452035672) (lf 3309861) (lf 3309861))) (node (node (lf 8412526040113556504708) (lf 138553498501216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 1130531059349127182) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 7969741115451901263886) (lf 1908841) (lf 1908841)) (lf 3178869))) (node (node (node (lf 1220741) (lf 98966985883700) (lf 1220741) (lf 1220741)) (node (lf 1062952877763625100) (lf 7822320301741961707564) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309215443) (lf 1062940781927301158) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 8707610890496253411364) (lf 16443547829) (lf 16443547829))) (node (node (lf 43433863536647) (lf 6715425576528734748700) (lf 43433863536647) (lf 43433863536647)) (node (lf 100617327796375) (lf 918834384776822838) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 1130537661385048152) (lf 15101272265) (lf 15101272265)) (node (lf 141304358953199) (lf 140751447654448) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 729111) (lf 109963242962996) (lf 729111) (lf 729111)) (node (lf 9298023808193998979228) (lf 1062934733338279944) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892581) (lf 7674737322161552801800) (lf 1892581) (lf 1892581)) (lf 3473723)) (node (node (lf 127005338427527) (lf 7527055300772736909352) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490512009) (lf 1130512368053829652) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478797) (lf 7674521155976508391444) (lf 68726792478797) (lf 68726792478797)) (lf 3506557))) (node (node (node (lf 13355786375) (lf 105558351306816) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 8264952088618760306734) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416725) (lf 129752774836272) (lf 16443416725) (lf 16443416725)) (node (lf 17114783927) (lf 8560226089090658467876) (lf 17114783927) (lf 17114783927))) (node (node (lf 1712269) (lf 8265060165114212745244) (lf 1712269) (lf 1712269)) (node (lf 450601) (lf 8265060184905422045248) (lf 450601) (lf 450601)) (node (lf 2056403) (lf 1099008061853302892) (lf 2056403) (lf 2056403)) (node (lf 1157564759124213952) (lf 8781587036667273412678) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 12684861589) (lf 139650191573046) (lf 12684861589) (lf 12684861589)) (node (lf 17248559293) (lf 1130493675819008012) (lf 17248559293) (lf 17248559293)) (node (lf 7852564517) (lf 1153051256106614792) (lf 7852564517) (lf 7852564517)) (lf 3457357)) (node (node (lf 7046766631) (lf 8264961092519480180776) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 747682760361295894) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930598572) (lf 1153035863748902932) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 11275624488)))) (node (node (node (node (lf 548883) (lf 774711505823563816) (lf 548883) (lf 548883)) (node (lf 127554691580040) (lf 6641611587432091074604) (lf 127554691580040) (lf 127554691580040)) (node (lf 8707854109071898132620) (lf 1130494776941264932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 972859988790083606) (lf 7449944145) (lf 7449944145))) (node (node (lf 13624254603) (lf 100066027552796) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 7527091336166825705524) (lf 16308936883) (lf 16308936883)) (node (lf 122609976533143) (lf 1130534361642156102) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753999134952) (lf 1062940778772693030) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 117108525670547) (lf 123156577386536) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466539) (lf 1135030259721961550) (lf 1466539) (lf 1466539)) (node (lf 8523604047) (lf 7969660047360073564168) (lf 8523604047) (lf 8523604047)) (node (lf 3326231) (lf 1153040265822011472) (lf 3326231) (lf 3326231))) (node (node (lf 88255274414891845003001860) (lf 14227767374) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 1130485979371716622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798631) (lf 8781325797102559870990) (lf 7986798631) (lf 7986798631)) (lf 3539297))) (node (node (node (lf 2483101701) (lf 954857689941966892) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651620) (lf 7084369473998944649260) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223433) (lf 1130538757407031332) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415221) (lf 8781695096670051434518) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10537246853) (lf 8264898035527627112476) (lf 10537246853) (lf 10537246853)) (node (lf 1098981675319574692) (lf 963869282075787316) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5973385289) (lf 1098992668690514000) (lf 5973385289) (lf 5973385289)) (node (lf 141304224719085) (lf 936857579513495600) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118209782145159) (lf 100067235512366) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107757) (lf 85221278351368) (lf 8389107757) (lf 8389107757)) (node (lf 141302345441489) (lf 747672308155727880) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260711) (lf 1153052360986968152) (lf 3260711) (lf 3260711))) (node (node (lf 88859811120685952419553314) (lf 6641602578033813061672) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57730333745223) (lf 1107970730014720014) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257833) (lf 1044913185855242254) (lf 15638257833) (lf 15638257833)) (lf 3162487))) (node (node (node (lf 1543577607) (lf 1135006073083625524) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060943) (lf 963864884029276204) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 1130537658029604902) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 972867685371478052) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1216014783430647814) (lf 819740899323330588) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 135802505322647) (lf 9298077847537477845046) (lf 135802505322647) (lf 135802505322647)) (node (lf 778267) (lf 140751984877656) (lf 778267) (lf 778267)) (node (lf 9445881521099733975230) (lf 1108004263508508720) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 729097) (lf 117659824472116) (lf 729097) (lf 729097)) (node (lf 4228309039) (lf 1098963530357309448) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 1153030365385375752) (lf 1925351) (lf 1925351)) (lf 3473729)) (node (node (lf 8486285992611741450374) (lf 6715425583125804515368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906183) (lf 1130522263658627092) (lf 128107668906183) (lf 128107668906183)) (node (lf 8389500973) (lf 6125057704176870785044) (lf 8389500973) (lf 8389500973)) (lf 3408255))) (node (node (node (lf 11208417415) (lf 109956397858883) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 8264961095818015064110) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254343) (lf 134150821412912) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310421687) (lf 9076734923155465437220) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1543675923) (lf 1134992876326469660) (lf 1543675923) (lf 1543675923)) (node (lf 532521) (lf 1135012667535769664) (lf 532521) (lf 532521)) (node (lf 9224371956932425629850) (lf 1108015258960576620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3219847) (lf 8707836089169320017990) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 116561118134336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 891797947766325260) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 7674584201973245181964) (lf 15638241445) (lf 15638241445)) (lf 3178833)) (node (node (lf 57727649128485) (lf 7527136365566029725736) (lf 57727649128485) (lf 57727649128485)) (node (lf 128656552321162) (lf 1130512368188047382) (lf 128656552321162) (lf 128656552321162)) (node (lf 1957999) (lf 9076861015148939018260) (lf 1957999) (lf 1957999)) (lf 12080144436)))) (node (node (node (node (lf 1204357) (lf 900812295390167080) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 8264925065921484406828) (lf 11745468587) (lf 11745468587)) (node (lf 61028197523471) (lf 1130512369127571492) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315726385) (lf 140747555078166) (lf 7315726385) (lf 7315726385))) (node (node (lf 1155085) (lf 10469621788) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 9371765743541136310324) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 1130538759688732742) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140753864818904) (lf 8560181054193896308774) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 117110136348821) (lf 98967589650476) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056363) (lf 130852286586990) (lf 2056363) (lf 2056363)) (node (lf 139653010940118) (lf 675614714117668872) (lf 139653010940118) (lf 139653010940118)) (node (lf 3440925) (lf 8781713142954398154832) (lf 3440925) (lf 3440925))) (node (node (lf 125906229469349) (lf 17046683726) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 85221681004558) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 7305649321597894688782) (lf 15638257863) (lf 15638257863)) (lf 3211625))) (node (node (node (lf 9463472261) (lf 819750800632234030) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 7379562415175108132908) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206733) (lf 891803996086911014) (lf 15101206733) (lf 15101206733)) (node (lf 16443662549) (lf 9076861016248450646038) (lf 16443662549) (lf 16443662549))) (node (node (lf 13758603405) (lf 7822194192156302082076) (lf 13758603405) (lf 13758603405)) (node (lf 1098981675319459988) (lf 9298122882434240004148) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 119311441764553) (lf 140751448268880) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445872513899808129212) (lf 1071965570347876400) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 963870385950048390) (lf 11677581358) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559197) (lf 1130512367248523272) (lf 12953559197) (lf 12953559197)) (node (lf 9445746397716005191888) (lf 8707610875103090622472) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457325) (lf 1153051262549065832) (lf 3457325) (lf 3457325))) (node (node (lf 100617059377319) (lf 774711500119310376) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852041) (lf 698140415546802196) (lf 48933703852041) (lf 48933703852041)) (node (lf 1049465172316979368) (lf 7969885230639977381902) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3449251))) (node (node (node (lf 2617368583) (lf 900819991971561526) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169894) (lf 8265096202707324796972) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308436063486623764) (lf 108862053597232) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 69826975031351) (lf 1098968476816900132) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9597722761) (lf 864776895597117468) (lf 9597722761) (lf 9597722761)) (node (lf 1107989974220161174) (lf 8265096208204882935862) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810635) (lf 1071984265065775208) (lf 1810635) (lf 1810635)) (node (lf 141304359002337) (lf 140753058463792) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1286299) (lf 105565330604086) (lf 1286299) (lf 1286299)) (node (lf 12953575599) (lf 140747891343368) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 8560262102494514708488) (lf 1925283) (lf 1925283)) (lf 3162439)) (node (node (lf 26940786663461) (lf 7896017203845363302440) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638077641) (lf 1071941933398343700) (lf 15638077641) (lf 15638077641)) (node (lf 139104127639757) (lf 8560027921910960783380) (lf 139104127639757) (lf 139104127639757)) (lf 3539327))) (node (node (node (lf 1122313) (lf 1144024267454660680) (lf 1122313) (lf 1122313)) (node (lf 3288719405) (lf 9371810776238875213870) (lf 3288719405) (lf 3288719405)) (node (lf 65426780905495) (lf 17181138992) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805189939383) (lf 1153040262869221412) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14161191059) (lf 9298167905236374257692) (lf 14161191059) (lf 14161191059)) (node (lf 516139) (lf 8265105220901695832128) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 1130537662861443182) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 8781695123058330501190) (lf 3514795) (lf 3514795))) (node (node (lf 15033958556) (lf 139650862661696) (lf 15033958556) (lf 15033958556)) (node (lf 14295834757) (lf 1044920335097200652) (lf 14295834757) (lf 14295834757)) (node (lf 2007269) (lf 972854491231944716) (lf 2007269) (lf 2007269)) (lf 3424599)) (node (node (lf 3288670217) (lf 7822320299542938452008) (lf 3288670217) (lf 3288670217)) (node (lf 12249124497688531386380) (lf 1130522263792844822) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 69826438094895) (lf 738672805482364950) (lf 69826438094895) (lf 69826438094895)) (lf 12886237248)))) (node (node (node (node (lf 1335431) (lf 1144006675268616232) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 7379508371979579588652) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 1044925283906158628) (lf 1712209) (lf 1712209)) (node (lf 1657385143260282928) (lf 1153030366324899862) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 9887652997285959254020) (lf 138548935098396) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7852171285) (lf 8265006135112823734324) (lf 7852171285) (lf 7852171285)) (node (lf 9076798001593970114710) (lf 972891879123910736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 1153035864956862502) (lf 2089211) (lf 2089211))) (node (node (lf 954862087049461892) (lf 112161729380396) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575925) (lf 698139315229851656) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818520) (lf 8707538817509052563464) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178789) (lf 1153055658985029712) (lf 3178789) (lf 3178789))) (node (node (lf 6641602578041397330052) (lf 139652204838996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117661167575174) (lf 936833944174329870) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040911015) (lf 8781388847497343172622) (lf 16040911015) (lf 16040911015)) (lf 3375473))) (node (node (node (lf 10000375941) (lf 864790095440904244) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674276) (lf 8265006130714777223212) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 972868789379727398) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 7305658340891777351716) (lf 16980549861) (lf 16980549861))) (node (node (lf 112711552835717) (lf 6715398554930970476572) (lf 112711552835717) (lf 112711552835717)) (node (lf 7986405399) (lf 8265006136212335362102) (lf 7986405399) (lf 7986405399)) (node (lf 14564384969) (lf 1062968269717995608) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902529086) (lf 1044949469739221040) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 188437) (lf 138550143057966) (lf 188437) (lf 188437)) (node (lf 16980091061) (lf 972862740790706184) (lf 16980091061) (lf 16980091061)) (node (lf 942183) (lf 972852292208689160) (lf 942183) (lf 942183)) (node (lf 3178809) (lf 9076897092324469669996) (lf 3178809) (lf 3178809))) (node (node (lf 127005875314855) (lf 9371720700947792756776) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101532535098593320968) (lf 747682760227078164) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16040943819) (lf 1153049057485979662) (lf 16040943819) (lf 16040943819)) (lf 3391869))) (node (node (node (lf 4765048839) (lf 1144014371850010678) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 9298167914032467279916) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443449557) (lf 118757658394672) (lf 16443449557) (lf 16443449557)) (node (lf 16577880279) (lf 7969885242734605287460) (lf 16577880279) (lf 16577880279))) (node (node (lf 14026924169) (lf 900805692616146972) (lf 14026924169) (lf 14026924169)) (node (lf 3691421737) (lf 9371954895824997842998) (lf 3691421737) (lf 3691421737)) (node (lf 1827019) (lf 1108013062084804712) (lf 1827019) (lf 1827019)) (node (lf 141304358772929) (lf 140753326932016) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1279038238836817932) (lf 116560447045686) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114325167) (lf 1130484879725854732) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 8707908112678497615880) (lf 7315726437) (lf 7315726437)) (lf 3293511)) (node (node (lf 3288670247) (lf 7379517376979811090472) (lf 3288670247) (lf 3288670247)) (node (lf 15638012041) (lf 140747891441684) (lf 15638012041) (lf 15638012041)) (node (lf 139104127590573) (lf 1098959680723877908) (lf 139104127590573) (lf 139104127590573)) (lf 774708756574732316))) (node (node (node (lf 13490004103) (lf 116553870327875) (lf 13490004103) (lf 13490004103)) (node (lf 3288703017) (lf 963865983540903982) (lf 3288703017) (lf 3288703017)) (node (lf 135804250415315) (lf 972886377069330459) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577896665) (lf 1153049058962374692) (lf 16577896665) (lf 16577896665))) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 1135017065582280776) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 1130538762775740532) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 1153051260267364422) (lf 3293449) (lf 3293449))) (node (node (lf 1368227) (lf 123158724870216) (lf 1368227) (lf 1368227)) (node (lf 125358554317000) (lf 1071941932861472780) (lf 125358554317000) (lf 125358554317000)) (node (lf 7449944167) (lf 1153035863212032012) (lf 7449944167) (lf 7449944167)) (lf 3539291)) (node (node (lf 92919941079177) (lf 9371846801737359360040) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886871693) (lf 1130533258909286422) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144045712696983726) (lf 8560027923010472411158) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 13690830915))))) (node (node (node (node (node (lf 548869) (lf 16912769148) (lf 548869) (lf 548869)) (node (lf 127554691580068) (lf 1134999473396236328) (lf 127554691580068) (lf 127554691580068)) (node (lf 15906611405) (lf 140747891458070) (lf 15906611405) (lf 15906611405)) (node (lf 7449976937) (lf 1153012774138593302) (lf 7449976937) (lf 7449976937))) (node (node (lf 1006739467) (lf 94568469331996) (lf 1006739467) (lf 1006739467)) (node (lf 7717969971) (lf 9371954891426951331886) (lf 7717969971) (lf 7717969971)) (node (lf 135804116164807) (lf 1062958374113345606) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248985305) (lf 936839987327270950) (lf 17248985305) (lf 17248985305))) (node (node (lf 5704687637) (lf 11274928168) (lf 5704687637) (lf 5704687637)) (node (lf 1564843) (lf 1135023662652096590) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 666607514862911496) (lf 8523620447) (lf 8523620447)) (node (lf 3162383) (lf 8781623070961850581072) (lf 3162383) (lf 3162383))) (node (node (lf 88253503491431971867082756) (lf 123158993305676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 140747891376140) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 6051207674188580175886) (lf 7449927751) (lf 7449927751)) (lf 3473761))) (node (node (node (lf 1089541) (lf 900814494413422636) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 8264952087519248678956) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750395977) (lf 1130534359360454692) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 8707836062781040951318) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758472331) (lf 756690504540028956) (lf 13758472331) (lf 13758472331)) (node (lf 134702859460773) (lf 9298059832039456702516) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288983) (lf 1130533262801600592) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050675347516) (lf 1153049059096592422) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5838921751) (lf 138550008840236) (lf 5838921751) (lf 5838921751)) (node (lf 4094074909) (lf 1130493675550572552) (lf 4094074909) (lf 4094074909)) (node (lf 17248821471) (lf 7969732104954111623176) (lf 17248821471) (lf 17248821471)) (node (lf 3162407) (lf 8781713147352444665944) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 139653010145376) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 1062934733740933134) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047028777) (lf 8560036925811680657422) (lf 7047028777) (lf 7047028777)) (lf 3195253))) (node (node (node (lf 1351813) (lf 98961281540148) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 7896107278036934131756) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1130533259983028262) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 1153012775078117412) (lf 16443416757) (lf 16443416757))) (node (node (lf 1215997189164187654) (lf 7084360458003596869660) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135801968418983) (lf 7822338321638029361206) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008925627905638600) (lf 1108004265991782488) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304358887647) (lf 1044953867785797680) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 172041) (lf 112162266251316) (lf 172041) (lf 172041)) (node (lf 4362592311) (lf 1130533257969762312) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 7969885227341442498568) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 127005875298439) (lf 783718699374067752) (lf 127005875298439) (lf 127005875298439)) (node (lf 119311039013063) (lf 936833944576983060) (lf 119311039013063) (lf 119311039013063)) (node (lf 68726792478765) (lf 7969669061156398088212) (lf 68726792478765) (lf 68726792478765)) (lf 3539325))) (node (node (node (lf 10134610055) (lf 954868679756505152) (lf 10134610055) (lf 10134610055)) (node (lf 855780147877691534) (lf 7379517380278345973806) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406036) (lf 138004547862576) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781975) (lf 8707800041680603316260) (lf 16577781975) (lf 16577781975))) (node (node (lf 1712265) (lf 954848888547295260) (lf 1712265) (lf 1712265)) (node (lf 4362510377) (lf 954868679756595264) (lf 4362510377) (lf 4362510377)) (node (lf 1728667) (lf 1130537662727225452) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 9076734941847163109446) (lf 3162371) (lf 3162371))) (node (node (lf 14832345237) (lf 109964048269376) (lf 14832345237) (lf 14832345237)) (node (lf 140750441922748) (lf 747682759690207244) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906709733) (lf 1153052355618258952) (lf 15906709733) (lf 15906709733)) (lf 3490125)) (node (node (lf 57727112241161) (lf 9297978760649094119464) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 1130494776001740822) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 1153040261795479572) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 11544059948)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783718705078321192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554691563656) (lf 7379481350381815316524) (lf 127554691563656) (lf 127554691563656)) (node (lf 61028331806791) (lf 90170355744804) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449944113) (lf 1044917583901753366) (lf 7449944113) (lf 7449944113))) (node (node (lf 11476787339) (lf 105563585773596) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 7896026217641687826484) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068439) (lf 1098987171132375110) (lf 135804653068439) (lf 135804653068439)) (node (lf 140753999134936) (lf 1098969576328527910) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 117110136283283) (lf 138549740404776) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466523) (lf 1144037459110920270) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 8707529810309797806088) (lf 15101321431) (lf 15101321431)) (node (lf 3424537) (lf 8707908152260916215888) (lf 3424537) (lf 3424537))) (node (node (lf 99517413531813) (lf 14362001486) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 738675560569667598) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 1153003977508569102) (lf 6912794663) (lf 6912794663)) (lf 3162467))) (node (node (node (lf 1409392645) (lf 963864889196724268) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307651596) (lf 7527091331768779194412) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396644407632502292552) (lf 140754334023716) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 68727329169461) (lf 9076843001849941131286) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11610988677) (lf 6641602571436743295004) (lf 11610988677) (lf 11610988677)) (node (lf 1098981675319574676) (lf 1008905279020580916) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510288969) (lf 1130537660848177232) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345131228) (lf 972886377069330480) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100065692762246) (lf 105564793733166) (lf 100065692762246) (lf 100065692762246)) (node (lf 8389107741) (lf 137997836484616) (lf 8389107741) (lf 8389107741)) (node (lf 15101272273) (lf 7674593206973476683784) (lf 15101272273) (lf 15101272273)) (node (lf 3309863) (lf 1153055659521900632) (lf 3309863) (lf 3309863))) (node (node (lf 88859811084653856798556166) (lf 6715389554328785485864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964745) (lf 1130538755930636302) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241481) (lf 1071934784022118414) (lf 15638241481) (lf 15638241481)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 1135006070465912884) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 1008900880974069804) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610133) (lf 1107976778201088038) (lf 64327403610133) (lf 64327403610133)) (node (lf 134705544077493) (lf 1044925280483147812) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11745222795) (lf 8264961085922410414108) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 9371864823832450269238) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844098957338) (lf 140754334449752) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 9445881521099197104318) (lf 140751984590896) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1261056275651919880) (lf 123157382692916) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8523341879) (lf 1130537656016338952) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 7969930263337716285448) (lf 1990887) (lf 1990887)) (lf 3506497)) (node (node (lf 8486322021408760414342) (lf 7084360464600666636328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502125705) (lf 1044920335634071572) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315497005) (lf 738671705970737172) (lf 7315497005) (lf 7315497005)) (lf 3441023))) (node (node (node (lf 13355901063) (lf 963880282359513160) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 864786791201767470) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 138005084799024) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805995245751) (lf 1153035864822644772) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 82814444134824463330082835) (lf 9298113862040845713436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1405158271735988264) (lf 1144019866924728384) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 15101305045) (lf 1130538762238869612) (lf 15101305045) (lf 15101305045)) (node (lf 3416479) (lf 8781623065464292442182) (lf 3416479) (lf 3416479))) (node (node (lf 1581213) (lf 117660629778496) (lf 1581213) (lf 1581213)) (node (lf 14295867593) (lf 936833944040112140) (lf 14295867593) (lf 14295867593)) (node (lf 16443613413) (lf 7969732107153134878732) (lf 16443613413) (lf 16443613413)) (lf 3391829)) (node (node (lf 2751766537) (lf 864783492666884136) (lf 2751766537) (lf 2751766537)) (node (lf 1679437) (lf 936833944711200790) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 1153052356423565332) (lf 8523735119) (lf 8523735119)) (lf 12215148598)))) (node (node (node (node (lf 1335429) (lf 918826693899681832) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 9297942734051098345516) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 1130517866685792292) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315529777) (lf 7674737329858134196246) (lf 7315529777) (lf 7315529777))) (node (node (lf 42333143932939) (lf 116558702215196) (lf 42333143932939) (lf 42333143932939)) (node (lf 1482805) (lf 7379562419573154644020) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 140750777180230) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024123) (lf 1153030367398641702) (lf 1024123) (lf 1024123))) (node (node (lf 810733704834072708) (lf 100067101294636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056347) (lf 698134917183275016) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 7305586267904576503816) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 9076861048134287851600) (lf 3473693) (lf 3473693))) (node (node (lf 99517413499013) (lf 117661971955796) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 137998239137806) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 7674584203072756809742) (lf 15638257831) (lf 15638257831)) (lf 3309929))) (node (node (node (lf 10000343173) (lf 864786796906020910) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884133) (lf 864785691690139692) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206729) (lf 1130512369261789222) (lf 15101206729) (lf 15101206729)) (node (lf 16443662517) (lf 1153051257046138902) (lf 16443662517) (lf 16443662517))) (node (node (lf 13758734477) (lf 7895981168451274506268) (lf 13758734477) (lf 13758734477)) (node (lf 1499191) (lf 9298167918430513791028) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 140754334384208) (lf 14564384981) (lf 14564384981)) (node (lf 9335178535360133824700) (lf 1107994367903711280) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 117659959222406) (lf 116559910174766) (lf 117659959222406) (lf 117659959222406)) (node (lf 16980123837) (lf 936833943771676680) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 1153012773199069192) (lf 843877) (lf 843877)) (node (lf 3359023) (lf 1153052362060709992) (lf 3359023) (lf 3359023))) (node (node (lf 96218610196615) (lf 7895981175048344272936) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874249) (lf 1130485979774369812) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 1153030365788028942) (lf 16040960235) (lf 16040960235)) (lf 3187075))) (node (node (node (lf 4764852231) (lf 918834384642531382) (lf 4764852231) (lf 4764852231)) (node (lf 91277957880799342247591950) (lf 9298113870836938735660) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14564368595) (lf 138001997414448) (lf 14564368595) (lf 14564368595)) (node (lf 13798732086116386390070) (lf 1107975676205858852) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1171597) (lf 7822284264148849655836) (lf 1171597) (lf 1171597)) (node (lf 1107986125593821334) (lf 8265105215404137693238) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056413) (lf 1130534363923857512) (lf 2056413) (lf 2056413)) (node (lf 141304359002305) (lf 1071986461069115440) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1269907) (lf 109963377180726) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 140754333794312) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 8707836055084459556872) (lf 1990819) (lf 1990819)) (lf 3211591)) (node (node (lf 2751782949) (lf 8264952085320225423400) (lf 2751782949) (lf 2751782949)) (node (lf 14027399305) (lf 1098963531162615828) (lf 14027399305) (lf 14027399305)) (node (lf 139104127639725) (lf 8707601874500905631764) (lf 139104127639725) (lf 139104127639725)) (lf 10940022812))) (node (node (node (lf 4899282953) (lf 112155421147203) (lf 4899282953) (lf 4899282953)) (node (lf 3288719401) (lf 900815588220796974) (lf 3288719401) (lf 3288719401)) (node (lf 103366625961301253300994070) (lf 17181925424) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9372058511608756486326) (lf 8781695104366632828964) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12013723795) (lf 9372080982320913285148) (lf 12013723795) (lf 12013723795)) (node (lf 516123) (lf 9298122889031309770816) (lf 516123) (lf 516123)) (node (lf 16980353237) (lf 1108016360619688046) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 9076843028238220197958) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 112163608428616) (lf 303139) (lf 303139)) (node (lf 15369674957) (lf 1130531059214909452) (lf 15369674957) (lf 15369674957)) (node (lf 16443547813) (lf 140746883989516) (lf 16443547813) (lf 16443547813)) (lf 3277145)) (node (node (lf 7046832169) (lf 7896107275837910876200) (lf 7046832169) (lf 7046832169)) (node (lf 14027432139) (lf 1044920335768289302) (lf 14027432139) (lf 14027432139)) (node (lf 140203773485231) (lf 7305649325995941199894) (lf 140203773485231) (lf 140203773485231)) (lf 12885450816)))) (node (node (node (node (lf 1204363) (lf 783720904101576748) (lf 1204363) (lf 1204363)) (node (lf 15771984011) (lf 7527082324569524437036) (lf 15771984011) (lf 15771984011)) (node (lf 53331750412365) (lf 1130531060825522212) (lf 53331750412365) (lf 53331750412365)) (node (lf 1990771) (lf 7969930271034297679894) (lf 1990771) (lf 1990771))) (node (node (lf 9887797112474035109892) (lf 139648446742556) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64324987297813) (lf 9298023803242437673012) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 1130522267685158992) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 8560262118987189125158) (lf 2056435) (lf 2056435))) (node (node (lf 7822230220957683957892) (lf 11543363628) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575917) (lf 1130484879457419272) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818512) (lf 1153003977105915912) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195173) (lf 8707908156658962727000) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113757855906) (lf 123159664394326) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126457260597382) (lf 1130517865209397262) (lf 126457260597382) (lf 126457260597382)) (node (lf 16577781959) (lf 9076536752677232869390) (lf 16577781959) (lf 16577781959)) (lf 3408241))) (node (node (node (lf 11074117765) (lf 900818886352863267) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 9298023798844391161900) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 1130522264866586662) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 7674593222366639472676) (lf 16980549845) (lf 16980549845))) (node (node (lf 112711552966797) (lf 783712102304301084) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258023) (lf 900819986267308086) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622493385) (lf 1130533263338471512) (lf 123709622493385) (lf 123709622493385)) (node (lf 14093884496544902398014) (lf 1062963868517138480) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972877333) (lf 139649654702126) (lf 5972877333) (lf 5972877333)) (node (lf 12684992669) (lf 1130522262853320712) (lf 12684992669) (lf 12684992669)) (node (lf 843843) (lf 1044909887320358920) (lf 843843) (lf 843843)) (node (lf 3211577) (lf 1153056760375722092) (lf 3211577) (lf 3211577))) (node (node (lf 127004935774343) (lf 6641611585233067819048) (lf 127004935774343) (lf 127004935774343)) (node (lf 14027399367) (lf 1130494775867523092) (lf 14027399367) (lf 14027399367)) (node (lf 16040943787) (lf 9076861011850404134926) (lf 16040943787) (lf 16040943787)) (lf 3416479))) (node (node (node (lf 9597689991) (lf 900825489529700416) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 9371954890327439704108) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564368533) (lf 138003205521456) (lf 14564368533) (lf 14564368533)) (node (lf 16577880247) (lf 8560181053094384680996) (lf 16577880247) (lf 16577880247))) (node (node (lf 1712271) (lf 9298059818845317169180) (lf 1712271) (lf 1712271)) (node (lf 450613) (lf 900825483825446976) (lf 450613) (lf 450613)) (node (lf 2056415) (lf 1130538761970434152) (lf 2056415) (lf 2056415)) (node (lf 17249050849) (lf 140753461166128) (lf 17249050849) (lf 17249050849))) (node (node (lf 1279055281468424212) (lf 117659958689846) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1581121) (lf 698140415009931276) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 8781695088973470040072) (lf 7852597349) (lf 7852597349)) (lf 3342663)) (node (node (lf 26940786663433) (lf 7527091329569755938856) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906121) (lf 140754333892628) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307497500845) (lf 140747420860436) (lf 130307497500845) (lf 130307497500845)) (lf 819744752848519196))) (node (node (node (lf 11342520453) (lf 123156241842254) (lf 11342520453) (lf 11342520453)) (node (lf 4362477613) (lf 1008901980485697582) (lf 4362477613) (lf 4362477613)) (node (lf 122610110881991) (lf 972886381565771846) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249001705) (lf 9076861023945032040484) (lf 17249001705) (lf 17249001705))) (node (node (lf 1946329107) (lf 100066832859176) (lf 1946329107) (lf 1946329107)) (node (lf 1548459) (lf 1144024264971239496) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 140754334679156) (lf 16980353181) (lf 16980353181)) (node (lf 3326217) (lf 1153052359779008582) (lf 3326217) (lf 3326217))) (node (node (lf 1400995) (lf 138551887888456) (lf 1400995) (lf 1400995)) (node (lf 116561924391044) (lf 1130534357749841932) (lf 116561924391044) (lf 116561924391044)) (node (lf 7986815079) (lf 8707836057283482812428) (lf 7986815079) (lf 7986815079)) (lf 3318163)) (node (node (lf 128104447402149) (lf 8265060171711282511912) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832771277) (lf 1071941933532561430) (lf 14832771277) (lf 14832771277)) (node (lf 131407344877742) (lf 9076536757075279380502) (lf 131407344877742) (lf 131407344877742)) (lf 639043))))) (node (node (node (node (node (lf 90119) (lf 16912449603) (lf 90119) (lf 90119)) (node (lf 1044928033423917192) (lf 9298122875837170237480) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14832738445) (lf 140754333909014) (lf 14832738445) (lf 14832738445)) (node (lf 7449976913) (lf 891795194289455126) (lf 7449976913) (lf 7449976913))) (node (node (lf 9597722763) (lf 95667980976156) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 7084369478396991160372) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 1130533262130511942) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443580633) (lf 972868784883105830) (lf 16443580633) (lf 16443580633))) (node (node (lf 46732801187861) (lf 116559507521576) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564827) (lf 1135024762163740750) (lf 1564827) (lf 1564827)) (node (lf 6376054863) (lf 7305577260705321746440) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 9002983999846767853648) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414894044227608610) (lf 138552156323916) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 47834058006599) (lf 140754333827084) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 6124994650483552600078) (lf 7449927719) (lf 7449927719)) (lf 3490145))) (node (node (node (lf 872488965) (lf 918828892922937388) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 9297969755648862617644) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448841) (lf 1098968479434702884) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 8781623039076013375510) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95118293049483) (lf 7822176177757792567324) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322458773) (lf 9371846808334429126708) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 1071971070926241872) (lf 5973401673) (lf 5973401673)) (node (lf 1711436586065756220) (lf 9076861025044543668262) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10256777044238822162438) (lf 139649520484396) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107765) (lf 747682759421771784) (lf 8389107765) (lf 8389107765)) (node (lf 15101305041) (lf 8560027915313891016712) (lf 15101305041) (lf 15101305041)) (node (lf 3211559) (lf 9076861052532334362712) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 139654889193596) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 1071941932995690510) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282128667113555558440) (lf 1153012773601722382) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3277173))) (node (node (node (lf 1105927) (lf 963869282075574307) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 7822338316140471222316) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309182611) (lf 1071947981182058534) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461525) (lf 891802890870849572) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1216014781350232070) (lf 8264952078723155656732) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 105015642742935) (lf 7896125297933001785398) (lf 105015642742935) (lf 105015642742935)) (node (lf 778323) (lf 1130538760896692312) (lf 778323) (lf 778323)) (node (lf 9445881521099734106334) (lf 1062968266563715120) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5972860937) (lf 12080234548) (lf 5972860937) (lf 5972860937)) (node (lf 4362592303) (lf 1071941932593037320) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 8560181037701221892104) (lf 1990885) (lf 1990885)) (lf 3375425)) (node (node (lf 6715398561535624495238) (lf 7895990182247599030312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107132035271) (lf 1130517865612050452) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693645) (lf 8707538824106122330132) (lf 7315693645) (lf 7315693645)) (lf 3359103))) (node (node (node (lf 11208351879) (lf 1135012670153392192) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 819750794927980590) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 130852286480432) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 8781587017975575740452) (lf 16577781943) (lf 16577781943))) (node (node (lf 114358739894408) (lf 963856087936253980) (lf 114358739894408) (lf 114358739894408)) (node (lf 532533) (lf 963875879145553984) (lf 532533) (lf 532533)) (node (lf 2056395) (lf 1108015258624950299) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 1153035867104346182) (lf 3187075) (lf 3187075))) (node (node (lf 12684861581) (lf 112163071557696) (lf 12684861581) (lf 12684861581)) (node (lf 581699) (lf 85221546786828) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 738667307924226060) (lf 16443580645) (lf 16443580645)) (lf 3359055)) (node (node (lf 3288670245) (lf 9371765736944066543656) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 85222217875478) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930401964) (lf 1153049057888632852) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 11677491246)))) (node (node (node (node (lf 1106053) (lf 810740302842593320) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 783720898397323308) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 137999715532836) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449747505) (lf 1071939182068629526) (lf 7449747505) (lf 7449747505))) (node (node (lf 13624270987) (lf 109961632350236) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 8264961099116549947444) (lf 16308953267) (lf 16308953267)) (node (lf 135804116066455) (lf 1130537660177088582) (lf 135804116066455) (lf 135804116066455)) (node (lf 135256306680024) (lf 1107976775717486630) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 99516339626117) (lf 139649252048936) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 1144052852273938510) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 1153002877594271752) (lf 17114603743) (lf 17114603743)) (node (lf 3375389) (lf 8781695128555888640080) (lf 3375389) (lf 3375389))) (node (node (lf 95119098552453) (lf 15033172046) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 747682759824424974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 6125057700878335901710) (lf 16040927463) (lf 16040927463)) (lf 3260771))) (node (node (node (lf 2483134469) (lf 1008900885470511148) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 7896026213243641315372) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 91269867372582) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724904574675183108148) (lf 1153049058022850582) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13758472325) (lf 7379472334386467536924) (lf 13758472325) (lf 13758472325)) (node (lf 1098977826827436180) (lf 1135006070466002996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691792317210438565960) (lf 1107999867945271376) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445872513900345131196) (lf 1044943972181000240) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 117657878806662) (lf 109962840309806) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953559221) (lf 891787497707888648) (lf 12953559221) (lf 12953559221)) (node (lf 17248821465) (lf 7969741112153366380552) (lf 17248821465) (lf 17248821465)) (node (lf 3326247) (lf 8781713156148537688168) (lf 3326247) (lf 3326247))) (node (node (lf 88859811120682653817520134) (lf 7379472340983537303592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 140747891392526) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241449) (lf 1107963581577953294) (lf 15638241449) (lf 15638241449)) (lf 3277175))) (node (node (node (lf 4764803079) (lf 1144013272338382900) (lf 4764803079) (lf 4764803079)) (node (lf 34637770711055) (lf 1135001672419491884) (lf 34637770711055) (lf 34637770711055)) (node (lf 1531287650886656082) (lf 1130538757541249062) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 9298262528114529304756) (lf 1062939679261065252) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11745222791) (lf 7379562406379015110684) (lf 11745222791) (lf 11745222791)) (node (lf 855784546461073558) (lf 1008906378532208694) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827037) (lf 1062977065811017832) (lf 1827037) (lf 1827037)) (node (lf 9408965512754617893054) (lf 1062977062656868400) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 1107970729612066824) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 8560226073697495678984) (lf 1892515) (lf 1892515)) (lf 3522881)) (node (node (lf 8486322024707295297670) (lf 7379508369780556333096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 1130531059751780372) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792429645) (lf 7305649324896429572116) (lf 68726792429645) (lf 68726792429645)) (lf 3473791))) (node (node (node (lf 13356032135) (lf 1008916278633300040) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 7896071250339426730030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254295) (lf 135250333057072) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310323383) (lf 8560262117887677497380) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10134659219) (lf 9371900838335818137628) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 7896161332227578953792) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 140753327317100) (lf 15101305037) (lf 15101305037)) (node (lf 3449251) (lf 1153040265150922822) (lf 3449251) (lf 3449251))) (node (node (lf 1843357) (lf 123158187999296) (lf 1843357) (lf 1843357)) (node (lf 15369609417) (lf 972862741059141644) (lf 15369609417) (lf 15369609417)) (node (lf 1941733) (lf 8560027917512914272268) (lf 1941733) (lf 1941733)) (lf 3424597)) (node (node (lf 7046766629) (lf 8265006128515753967656) (lf 7046766629) (lf 7046766629)) (node (lf 59928820162573) (lf 1130517865746268182) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735087) (lf 1153055654958497812) (lf 8523735087) (lf 8523735087)) (lf 12214362166)))) (node (node (node (node (lf 1138823) (lf 1008898686447255592) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 6715425585324827770924) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465358) (lf 972867689868099620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7047094321) (lf 7969885235038023893014) (lf 7047094321) (lf 7047094321))) (node (node (lf 42333143932933) (lf 117658213859356) (lf 42333143932933) (lf 42333143932933)) (node (lf 3557072917) (lf 7822284277342989189172) (lf 3557072917) (lf 3557072917)) (node (lf 9076770979996205891734) (lf 140750776918086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 7969930279830390702118) (lf 1040507) (lf 1040507))) (node (node (lf 954848892909928580) (lf 105564659515436) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150015983770) (lf 1130480481410842632) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457315920) (lf 7674521149379438624776) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490077) (lf 1153051260938453072) (lf 3490077) (lf 3490077))) (node (node (lf 125906229502117) (lf 123159530176596) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044231) (lf 891797947900542990) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 7969732108252646506510) (lf 16577847527) (lf 16577847527)) (lf 3342697))) (node (node (node (lf 11074084997) (lf 95668451000366) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 7822284272944942678060) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329734856) (lf 936839992360697894) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576213) (lf 1153052356557783062) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95118293049477) (lf 9297933718055750565916) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691307031) (lf 7527136373262611120182) (lf 3691307031) (lf 3691307031)) (node (lf 123709622509769) (lf 1044953871208480856) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089087) (lf 140750776483888) (lf 2089087) (lf 2089087))) (node (node (lf 963870385950048390) (lf 117659421818926) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058221) (lf 1130517864806744072) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 891787497708060680) (lf 942181) (lf 942181)) (node (lf 3457327) (lf 9076870070726705397868) (lf 3457327) (lf 3457327))) (node (node (lf 127005338443943) (lf 8264916056523206393896) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745161) (lf 738675560972320788) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 8781623034677966864398) (lf 15906726091) (lf 15906726091)) (lf 3219847))) (node (node (node (lf 2617434119) (lf 1135007172595253302) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122169870) (lf 9298122878036193493036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443416787) (lf 114359611818032) (lf 16443416787) (lf 16443416787)) (node (lf 13798700558169410289718) (lf 140748494602276) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14026924173) (lf 7896071240443822080028) (lf 14026924173) (lf 14026924173)) (node (lf 1107989974220062870) (lf 9298122883533751631926) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810587) (lf 1099005862830047336) (lf 1810587) (lf 1810587)) (node (lf 17249067233) (lf 1099008059235991600) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269899) (lf 112162400469046) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 698136016963354636) (lf 12819292335) (lf 12819292335)) (node (lf 1089999768121016482) (lf 8781623031379431981064) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3227975)) (node (node (lf 22542605918217) (lf 9371756729744811786280) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638143177) (lf 1130537656821645332) (lf 15638143177) (lf 15638143177)) (node (lf 130307900154029) (lf 972858889278455828) (lf 130307900154029) (lf 130307900154029)) (lf 10469531676))) (node (node (node (lf 9740205152082650513412) (lf 954875276826345539) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362477615) (lf 7896107279136445759534) (lf 4362477615) (lf 4362477615)) (node (lf 103367511432038939215151126) (lf 936857584546742342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249001717) (lf 9003056033251550101540) (lf 17249001717) (lf 17249001717))) (node (node (lf 14161207443) (lf 94569274638376) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558540946620442) (lf 9298167925027583557696) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832803997) (lf 1130538762373087342) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 1153049061244076102) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 13422411848) (lf 319523) (lf 319523)) (node (lf 14295867525) (lf 1062934733606715404) (lf 14295867525) (lf 14295867525)) (node (lf 1876133) (lf 1153030365653811212) (lf 1876133) (lf 1876133)) (lf 3391835)) (node (node (lf 57727649128457) (lf 8265042157312772997160) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906480331) (lf 1130531059885998102) (lf 15906480331) (lf 15906480331)) (node (lf 140203773452463) (lf 7674584207470803320854) (lf 140203773452463) (lf 140203773452463)) (lf 13422362659)))) (node (node (node (node (lf 1335435) (lf 810742501865848876) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 810742496161595436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465229) (lf 1062939682415673380) (lf 5436465229) (lf 5436465229)) (node (lf 7986913395) (lf 9076734915458884042774) (lf 7986913395) (lf 7986913395))) (node (node (lf 9887797121270128132100) (lf 6420223628153316507676) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 99517816152213) (lf 900818886755680308) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 1044949473161969744) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 8781623047872106397734) (lf 2056427) (lf 2056427))) (node (node (lf 954862087519248516) (lf 116559775957036) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362575901) (lf 698140414741495816) (lf 4362575901) (lf 4362575901)) (node (lf 193520556769360) (lf 6125057697579801018376) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227941) (lf 8781695132953935151192) (lf 3227941) (lf 3227941))) (node (node (lf 8412490009117514285188) (lf 138552827412566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575462789254) (lf 972862741193359374) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577781927) (lf 1153011674090078222) (lf 16577781927) (lf 16577781927)) (lf 3457393))) (node (node (node (lf 1155205) (lf 900818892459933748) (lf 1155205) (lf 1155205)) (node (lf 1062952877763674252) (lf 9371810775139363586092) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309199059) (lf 1044926383417786406) (lf 16309199059) (lf 16309199059)) (node (lf 16980549813) (lf 7969741127546529169444) (lf 16980549813) (lf 16980549813))) (node (node (lf 7527046286980775231620) (lf 7895990175650529263644) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 8265042165009354391606) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272277) (lf 1071975468972752984) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544365527102) (lf 1071971067906097200) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 188425) (lf 100067638165556) (lf 188425) (lf 188425)) (node (lf 16980091053) (lf 1044920334828765192) (lf 16980091053) (lf 16980091053)) (node (lf 942147) (lf 1062924286098276360) (lf 942147) (lf 942147)) (lf 3359035)) (node (node (lf 100617059360903) (lf 6715398561528040243240) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564270279) (lf 85222083657748) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023324234301610) (lf 1153052356020912142) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441021))) (node (node (node (lf 10134560903) (lf 900825483422752832) (lf 10134560903) (lf 10134560903)) (node (lf 105015105872015) (lf 810743595673223214) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443482325) (lf 127553751547952) (lf 16443482325) (lf 16443482325)) (node (lf 17114783975) (lf 1153030367264423972) (lf 17114783975) (lf 17114783975))) (node (node (lf 1155209) (lf 9371846795140289593372) (lf 1155209) (lf 1155209)) (node (lf 4362526761) (lf 918839882334961728) (lf 4362526761) (lf 4362526761)) (node (lf 1826971) (lf 140754334580840) (lf 1826971) (lf 1826971)) (node (lf 17249050817) (lf 7969930297422576746566) (lf 17249050817) (lf 17249050817))) (node (node (lf 1279055281468424204) (lf 123157516910646) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1441187619047702576) (lf 1130485979237498892) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258149) (lf 1153049057083326472) (lf 7047258149) (lf 7047258149)) (lf 3457353)) (node (node (lf 57727649128487) (lf 7822239234749645635624) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769480) (lf 738675561106538518) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127393965) (lf 1153030366190682132) (lf 139104127393965) (lf 139104127393965)) (lf 900809546141335580))) (node (node (node (lf 13490004101) (lf 963886874261880899) (lf 13490004101) (lf 13490004101)) (node (lf 4362477609) (lf 9298122879135705120814) (lf 4362477609) (lf 4362477609)) (node (lf 135804250415303) (lf 1130522267014070342) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249001689) (lf 1153051257985663012) (lf 17249001689) (lf 17249001689))) (node (node (lf 46731190509587) (lf 105564391079976) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548443) (lf 9298122893429356281928) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 140754334695542) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 1153055658313941062) (lf 3178765) (lf 3178765))) (node (node (lf 1466531) (lf 139651399532616) (lf 1466531) (lf 1466531)) (node (lf 125358017413252) (lf 1130537656284774412) (lf 125358017413252) (lf 125358017413252)) (node (lf 7047274567) (lf 1153040261258608652) (lf 7047274567) (lf 7047274567)) (lf 3375457)) (node (node (lf 128104447402121) (lf 9298077839840896450600) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906513101) (lf 1130534358420930582) (lf 15906513101) (lf 15906513101)) (node (lf 139654017663150) (lf 1153011674626949142) (lf 139654017663150) (lf 139654017663150)) (lf 14227767363))))))
set_option maxRecDepth 524288 in
private def p31944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8e286cc669092d42ee84e9029056a42ec73550d781921c1c3ab50d58a8a17f2869ce3d01b239246ca81db048e276c4e0904506ae43461858264a19f0bf413250cd856e06ba865c4090705430601f90c0a193422483d902982ee40a282dc5930796416a863c54f004543161b382bf20ca427483dd07b0eb5430e2b2803f07824306204837ea17f101c1fc84eaa17b121427550bb890604ca85cc04f21110b1616282c9062d07360bd81cca16f195c3d190b58f6a1eaa859ce690d0639b2858c1411cc142be0bb804d2053162c81450ad8b6a1792855c5b50bf9425602790950d0201dc73586fb05721df4396909ca153163c2fe50a788ce0ad409950a5891613aa851d0871cd5428610d8316a13f398c84d906ea127010c849509d82ee16340d7509b8d1239b284cc7bd0f02146284ac0250052425284bc0770272009484acdd108ba15a4849c3d70701424612381aca11f0914068508d8eb641ec0d6508b82c200ec7f9508986ce1624235838ea10f19f473650858c3e195a841c00f0ae6116c1c05081801e006483fc45d022d41f609f8df6a0f71df439650798ab6169a83bc5970cea154430150758b4e41ce8008790a0e309240d6506f8296398224cc3c30f75125e24b84d9093141b60378f9ea0d710f424a50698c4215cc2ab50678ae6116c8045055857e41526b5c02b004e35aa832c58908e60e3a831c77d0df5418602f808285af1674031839e85ab0b5418182d69fef05d47fb505582ee415282fc2450bfd41760bb8247035a03143d6c7290e0f1eb4383505b89020e7a82cc013001e04b282bc00f025d41562c08057035d414e034839c856719843318130855f0acc17d82ae9f0f01bc7c3505188fe0e6254ed051153a0cac50c505186420c6c18e8a26826b135426783590d9504c609a801902613f4e3318fd28bd303bc08a45e78bd215142f3504f8f821cce3d08732a09b15fc2d3504b8aee068a824c2cd0409411e22c84eaa08b0d5c167504381de04ba820c7450f2d40fe2b78f80831305d40178229031140f6077811aa077044c156503981de021c0114ebd9d7a3afc3028ebaa06f05ec0e7c59f039d40d61a98f92a06713b427783828e731f343d98738a06310fc313502f8eaa40b63db87a4a05705f410a8022a027013c8095029857206ba813c01b0aad40962c6838d86ce0e32811c36700b60e3a3d3c7990f4d40861438316a03f0bfc1888238a03b010c08b501b82f6166c2ab50198c021bda22ac4552011405e03b871d8e3a1edc37c50158c021e423b5d0010ed5404e1b3838d202301dc3a987b50ded403e1da83a7166540361098264a0170a5c5eb476f8f661dba7a9c6951ea540261ec87bb80720e02312c5570d3a189427546ed8f761bb4803c7810a3540161b38388a0071c6c800c7b50ea53ffe15c89da9ffb05d40c446a58d2a1a927fdc2650bf93fe6381871e9fef0a5c2af803103153fd632586b09fe703bc08b46db8db6146a7e2c3471f8918de32386370aad3fc619585d10d513fbe28e86db86be1e1c3c4874c8d671a6c1aa850f0db61b2c2cb833509e21acc7f6c5b5023d3f9e2878fe69fd71a6427a863d0d693fa62e48f529fcf1a6c36d8fe586aa1b327f1c4f90d65047e34c86b10d6618842b6855682330464009811e8dd7010c1be46e9801a1bac3744fe18b760faa7efc69b0cb21b2c26c86269fbb147435f8fdb9e9e1dfa386c7b30e193f661ad86ce9faf15a41bd4fd58abe06227e9c3590d913f4622b845f09d53f3e14783169f9b13cc2054fcb8c8a1a3a7e4c28705a13f1e021811a9f8b0c841af4fc3803a04ba7d2c1531f493f0607781328d9f1a6c3674fbf82f201140114fbd887a13aa7ddc3c11f553ee62b7840507053ede10982389f6b2ea45d384ea9f6715dc022837e9f631edc38e4faf89020f141cd4fad878e3eae2c9839c9f5312041e2839e9f4f03c418b409182ae02423bac7990ee93e96275830102d53e8e2cc86238b42099a150c2a10aea188c3274f59803a04da351c6950d451da67ac87689f4316d42fc4f9f8b420e727cec59f03993e6e0bd81ce9f3303d40964f9781de04b23b3c7670f921dfa7cac1110216008a7c9c21304d53e463b9851c9f1f16841d04f8d82f616840e747038f5a1c0a7c5c7c90ecd3e2634c86b29f0f16840e647718f921dc27c2c7110f011bc637887688ee73d443c046ef8dde1dca7c1c3311edd1b2634d86c89f0316d42f1479b8f36186a7bfc5970bf13df610982669ef7084c2ee819104753de62a685510bf13dde2a185450bf13dd637987c28f8f024c2e08f6e8f371f1c3e4879a8f3f1bc43cf4f6186523d827b9c6970a1617b435c4f7182fa05fc18b4f6f842608fa7a2c6970bda3d127b6c3e709d53dae34c833f0bbe1ad2353c6950d4d3da63a487118f7a1c427b3c18d066e08e27b2c43b08ed3d8e07d862908c93d862e586a89ebf0a1c7aec213066e0c5a0aec15102b93d6e7a887488f1b15cc1c0474f8e3618063da87248bff17fc2a586008deb1bd43a746e78dce1e342a04f598f421f3a39bc7a10e6d1cd63e487349eaf03bc0114f55887a11927a9c61b0d521e747a8c7bd0f753d3e3e487c69e9b024c11f4f4b85f60b427a4c33905553d1e19b823a9e8b0d2428586bf1e870d7c38bc7c70f921d1a379c6f30e2d3d0621185030a393cfe0a8831f02b9) (ReplayFast.packedGroup 6 0x1c223b0c7bd0ec11d0e3cc87ae8e031edc380400d8f6a00322a0c78f0a8113363bd84cc8e831de426647098eee133217bc74105ed1b963a182f681db1c24076400d8dca00327fbc5510bc53f962c6805b081e0e327f1c59907313ebe02a90e89f53016c84e4f9d875a42e27c6c17920953dae34e9030831315840c44f5f80b640927a4c6991fc539b60f78ff69cd71a6c7f24e6980da3eba733c06d1f5103e60aa80f88c4f1a74313421f82fa087a363c69b0d8d1b2e34d86ca8d9b1a6c36641cb82f6072a0e4c17b039105ae0a9816a834705e40d141a182f206820cec1790339067e0bc819e838f05ec0e345bf8d3e16fa358c6990d611abe34c86ae8d5b1a64356429382fe0a4a0cdc17903351ad634c86b49ccb0cb43534e6380d63e72730c59d210d39660378f8c9c7b13e47b54df780aa016c6c74c1588020dfa121c30b060a0b420d7c2431cb206bc02a8c14871315fc1b390750711365621e84908ea7187c317424384860f0c3cb42438f2e090c02f839d0b321d4c7334c15a20a36523a9cc151cc5090e3cb8df71c7a018412180d91b2a01447cf81ae848737dc0a18e610f2e0f343a980591cb108f611e82fd048539261e1839c9c7b37dc71e80570ea6426c7304dd180720f0c04147538f2e06bc73187531cce30563068e488ea70f3403186558b320e7216bc3cd08fe0b5a22ac5b50bc10b2e165812c835f195473090df0f2e11547318e4903be30546fb805f1cb215fc32a8e6107561834733803501de06bc3da87910b4e41e48798e6d0ab2399473486ab0b6a118c2f1811b21961d4a60ac65521b91eae2b790c08f4b0d5c7af46559c9211540d28e630f2e168c1028655074600e488491031cca37dc2b7813b20de0e0232ac4551cb21e5c84b8dd10276440c6fb44559cc639643cb8c151c7a018432a83a30756398401c90671c921e946e8813b1bee39b433f860d0c26399c73285b50ade115480d83810c4e12d416180f502651e963cb80391cc611741c0856f0c26399232ace3d0f4a374432a8e610286442c6fb4753866e1ade81582388cab392487a8e6b1cda39641b38dd1212a398c0fa904d0f221ed43a990651bee15fc1c784670f2e0184077813305860ad43d580350d0a39a430f86550d6e428c2608ff31e92046a35bce631cb215fc1b38dd1212a07d482687910f6a1d4c1c784670f2e01846fb80ef026606cc35b8e590f2e03646ca90e90bfe399a3d2ce3d027605246fb8e610f4a0b3424181308f4b39247358e6303ea39b40a48e611cc639642bf83670f2e1a142978e690aba0a6c879861f0f261e443db87b50f4a1d4c317838f0896119c1ec84c48e5f1d14397472583c643320d7c17706ce1c943a981af214e0e3a886c4670265442e7308e5901de442c3ad877d0f2a392473183ab0afe07d482690f320f218342ac8e691cca399c23185b51f8e18d480d510b8f2e018473183ab0afe0d9c1c7908908ce39ac1668132a213184c731510787ce102a84bd0950f2e398c2bf81e30b4e1e443da8725219a37dc02f80ef212d42563cb85592129441606c8796a20700e41ec9060a20314447ec50ff83c640a480a85a69f3b05ec1668f9c82cf059c05f50fd8f021db63de876c9a470d9c691504788c2411a3cbc7971c9143ee0bb81aea19b05dc2c090cca19700fc865508d82ee43a4128908c839f01ac0bd82cd039d432e731857f209a41e42ac90cb1cc943e60218022a0fb058408a4d2388da0e3a3cbcd2302961e5a838c17720e11e5e3cb8e611a4641f43cb8d23027e37dc03683a11cc616643068e66a1ef1604848507d890241f26b5c06907411e5e69181451cc2348c72c813f1bee013c73183af03ee374422e908b1ad601dc37e87450f2e43cc73486851cd9426684c876ca1eb19fc73650f38aba4132878c5b50d8617e285ec5b709d51bee3be86fb00ed424e0378f8ea083410437e4489891242f282dc06d20b5421e036848f073d414627984649cc7421c731859320a20e8c84990b380c60e7284fc3a30739424e84f8d229fbb14147ee5087a126348c84390b31cc1421e84390931a46018471e805f1bee0adc72c858d008e398c34086871cd639a4239861f0cae1ebc3cc872b21ce076c72450939cb2414473183ad1cc21f2484950b3a10e017c84dc1431bed421e72c909b1c9241447308e6307460eb469190ef1c7a016c2c681db210e39ac23582b920521cbc3a287b10cae187c8595087a10e398a877c03921db07fc041509ba136398a85dc03901051c163da8704a163007406850a3806a020a3e4c5690f911ea6397862f0e8a1ea284bc05b2175424e0a28dd08f931174849473f8f921cfc17b506f88ba3742828ce63214641bc0348d9500c6348c0368df700de38f402390b11c920f2c2c981dd212e1bec3be872d2122162c8288e6aa1a716bc2ab506fa14641bc731509588ba4022848c17703ba4242837d06f00be37dc86e806100be0f7403c8e3d1bee0adc869506f9a46396484a906e8e171d143855095a0fa01ac71e81e1212943ae2b290aca1d31614209838ca1cf0adc84e50a3a13e348c73190a321cb164c1e7839c9f0f05ec7c350e38f5a0322870c66905a9428e84f8d231cc60f6c72c909b1cc2438c71e90e1213639840e890a32193016c86450e39cc207fc870c083006a437e0a48dd0a1bb050c73050db8662)) (q (ReplayFast.packedGroup 6 0x364e0d78d931fe9367610d85569b33118c1c14d978a9617826c9c0cb00c23e3a6c7c5bd0eab022410f40e983b61df2065c0cb035e01446c880e91b2e0f7486e40e98196363c0d7805101d2364c6c883a30c2e36646cf867d1b3a1c960ed90c881d336441e790dc819701441ed81af0196396c71c40cb80a20f6c02883a31ca606bc7f287570e0e015420780e9048e032a074c0510746394c0d78fe50eba1cbc7268055070a03a43928dd281d33f943aa817700aa0d9c02f80df1ace0214821812f1b9a03a485c4e5b8c2e3902729c1af00a20f0c1ed8ff49c7714540b94df586b20c5a6e7cf790ce9361602f90429b0716641d047ad80ae1c92394c0532119031e2da906880a306bc39480c700c201446c287ad010600d46c147ad83fe437a028c0c700c243bc0638061217606bc39487ad018e444402880611faa07447fa840f1b9e38ec02886171bea39ec2c4878708e60aec34287591cee1d0c8424e3b8286185c7374dcf8286373a086c10d01f137d630b8e790cfe39ea6e7ce4d1c9615fc1c690010f22419c72987bd8aba169a063c7ad0e521ef40638d911bea363c6c281db1b9e050c16a86811b2d37d687b8d931b1e16346c2805703a21df4396875b071e11b487340c78f7a1ca40638df10286424471f40c7835e1eb46fa840f01be031a6fac7290f7a43dc6fa8e5f0d12396a3dec1af0f7a437a6ffd0fb20f60e3a6fbc125071d35a622e83808f7b1eb40d790ff040a037c6fb840f1cba38ec7238d69214e160404287bc9bef41744f84dd39bea103c8624dcf93ea04944ed4d9b848e06b23d6c7290f5a36140d78dcf1b361f246c1c13b1b05366e6fb8d9900c641cc3058d9a8f5b1eb403090ef0f5a01847ea8dcf0e5206bc8748dd3074e37fc262852f1cf537fe22e8fe89ba73fd40d74dcb8b1a091c81247ad9b9e374c39486891bfe1eb43e4813b1b951eb66e790ff1ba641240d7840f0d12395c0ed87aca1eb00e4865c56906fd1eb63448e5f0b1a1eb472b4dd3a1fe1ca40d790f520ba43a4887805101be432c6e980850842425a887c5810b1a397287ace3b074e39027f4c13b1fd1432e6b783a71ad1425e123906e9b9f06bc86590971b9e365c87b83a51b25432e01c80611faa020c0ff8fe6a12f06bc3949097221e432c87a8e5b074a103c71f858d0f59396e0a18e5aa12f00e40318f61212e020a888cdfb0c2e37ca862cdf100a637d46fd8df303be4312887ce4b074a391a885c37f06fa15cc232510984fa3d12075c0eb005a0214374510588c61e3287fc063073543de0318f60a197432c1d28e4b03b638fa87acdf9074a37d2879c3e70121304e6088c1309d543a66fd83a71be937f615b82b91bf91ca601c8728a1cf365c3448d9ea1c715942d950cb9c76076c72340c780aa3f943ab8707018e032c04282471acd429e72e8e3b03be391a84dc053048e16040d650738b320e7a6fbcd99074e364a6e9ce47074e39326e7cd97076236623d6c053048e06b43d680ca8e5306bc6e98dcf0d12017c1cd90490e52103c6cf472980be0e6c83081d103fe037c8248df706ce41cc02f839b03fe41246fb86891b3e037c0ff81d10e513d2e7a58364a0e71f2483947298e5242463448e448e53163412381ad0e521c1c06480850d1235c2839c5690d02426a824c6891cbd373e0d78dd300be0e6c04180df03a207fc8248dcf20e6103c6cb8d8f2192367433e8d9ea0e7432c0a490432121373e1cd8dcea09306bc6e783a51bee365c7258d6d1c7e103c12380850b1a41ba6e7d0431b9d374e02f80831ba641240984dd380be0e6c6e990a71fea037c0e89073081e437e6c890dd8c2e3662853c05f214d188634986210d21429e82190a69b9f396c0a48dce9ba7017c82184211ba5433622e84c49ba7017c1cd82051fce43741d38dd320ce0abc73b829b219a1a2c297842b1559437602f839b1fe943361668130a19737dc6cb8e4b1c7e43162c6824720cb41947af5073a0e6366473c8d6f00aa1624042838d0eae1c1c06350738afe185c72b8d910d0a0154729838d20e643ca860c56f06fd42e601686e8a14f429c30b8e6f0292374a853ce4b0292373284ec5af0d021a1c3138556a13737346c88e391ace39540168177010a40a41bf872707da1c0437480fd0139425e1028fd51fcd42560508022a12337dc6e68d831b9642367f2858d048e4192843c58f1f4141d6207840d1b3541be06487ad03593f9e7f38e5b074e39ba832c75d0e5e06b282ed04b1c9a076c720504b83c607d471c50318b36072a812d0e303613fd672386171cb93fc615a81309fd3374c1d38dce9fcf0ec41d28e5c9fab16841cf4f618b260e7a3dec05320b91ede34a8fe88f6b160487f47b38b0a42323d7c3d721751e861d590f28f33012487b478f809a42423c4c05b21891e1e1b390648efb016c873477b82ea3f523bcc6951fe11dde34c8ff48d671acc7f3418782ea061a0c2c1750309062e0ba818a82bf05440af415b82a2056a0d8c177036106a60bb81a8871f0d9c1c741ad82ee06b20d5c17703551aee34b86ba8d831a5c36046bd8d2e1af235cc6970d711d4634a8f6087170d9c1c5439186ce0e42354c6950d511afe34b86be8e331d4438c47418f121d023b2c7890f0d1d163c487648dfb1d1437e475b8efa1d6a3b1c7a10ec51d7e3d0875e81db1ecc07647098f7a) (ReplayFast.packedGroup 6 0xbdc73e855f1e62158c8934d9381aa03b2676c50f0d951cc60768f3701c235841d18ceb1df20ebc3988f3099d701a432a47319e6e163c8a042f79e6e03846b082f70e620e8c32a8ef9075e3cc42c7856b0b651cc617b8f370e623be4673c599074242e489e473181c2358488e8f3705ee03b41278ea7228603bc2c680e11ac20134874812f1f2e119c15a8dfe8dd71bec39644698aee0f4460a42f781da01948a1424f80ce39d2076d14f210a3a9c0708d611b7a01246738ceb01da360417b913b1e4e1f2422e8f3108d239f4015824d00ee0e8c1da90a70dd509362af802b0b02012437c86f71f6218043bd818b0f3239ec87d828106460934127873f0e6208b2234d0851d4e453c02182f722763c9c22e80ed1b0236f42bb91451ad20e042008ef907463c543948ed885ef421475380e103c23582141d1311e7503b68a78043210a3a9c6de80e11ac203b479881e50b020bdc8828f3b0aba0a0c79383b7226e41042d3428381da3cc48a7804305ee441479d855d210a3a9c2c080e11ac207946de808508ba0e041be857707da39f42348727050511a60708d61004e1c047d8809d031605646c942f78746421475380e11ac236f40768f310b02079489b86f70c020a0e3c78ed881db36f40708d61004e453c02190851d4e1f2479391511df216341d680ed07a63c54207901303ae33b473e40eda29e1f2479380e11ac2454477c83ad210a3a9c2c683670ad23cdc2c78dbd010a009c02180fb02ee01246738ceb06fe0fb42d981d1226e1be437b87010dd21804800809f013a06b47d48d23071e0ca4126824f050611a407682f6a2a3453c1e087c91e4e03846b08fab00da0504719514f81c244746b05125852e061223ec57708f9421684291251e61453601e80e6a0cb15dc0229064a29701042ba82a7034142e62409142a10b421477c90b91db144e601f837ca17301bc85c8617077a3c526b4c3bf1ad142160708d611db207dc6de83af0afe44ec79391390056009c73e8d812296100484251398afe03846b083af1db207dc6de9013081e3c541e8914d0ab2157c2ae8e7d22723cea8a6c0e11ac20ebc6de80491db207dc03b90630f2a41328a5c0e11ac23ecc8a283d108ba3c546f5840f0052404a8a4c48b0741451e2af90e4a28b15dc0228382a28744447195141874644fe2b485b2a26f009c02480769e6f449479891371e6d44f689d8f269fab12041df8fd4a27703840a58d60a273116c23ec045070111e623e847909d544de3068ed8a26b43a407080771ac144ce1de8c14a263118c1538383016a068a897c45d0dd544b62b483d3182944ae0219104982b00fc60a507383fa41ca838c58720e143be3e490eea25301bc7dd512185324482893cf3b1e7b1a0c79e512581c235840a581451e4e1f246f5512380da3eaa88dc587004e446a890c5630315444e2c28027222516fe1f285bea23f0a1c169511d828a37aa88dc251223301dc88bd019035944562c29113881a404a877c14b1e4d33b60e880e11ac233b467491111c6643bc0359072a223038409f8d60a21f16840e550ef9d4e077476c50e981c235840f98ed8a1cb00bc1118ffca18b119c1c84fe980ae0adc87d40e19db2038479880e521093e3e2ba81a081c303843448f3c89470a1c1ab82d281c3038425183c91f1e3fa24f8c4cf0929128e0708063094627c473e90bb806e020a7fac3371edd3e3e81280e089473b640708063010227c473e820121723cc2070c9f11cfa3c9c77c80e11e620eac06f84a303a207ec7538ff51db21ca485d44a3a18a27c473e80371f1e068419b84a29f1f27c42bb8e7c894743147b78f271df2038479883ab1f1e27c473e80371db2439475384a31fe9439603080828947077c12389c081c343147c78ef913e239f401b8f271db233b467482010ad6068419b90e71d4e163402d90e5074a3c547d980db01c210cc6de8d811ede16cc12380850b1e3cdc20980c914fa1c1c2518757072143967fa90bb13e239f4100856b1f1e3be406f90e4a1cf080401b806120e543962078ed91b02021472d8f3721bf163c2d950d78c8a3daa862c9f11cfa00dc76c80e51e2a185c7988201211b15ac0cf4ff581b236f27c7ced907b60f548428f3093e3036485d8ed9218a38cc0f38dbd00be435c4f8840f08223fd477c49f1a1ae017c7938ed91f1e3cc47d58ef9074a1ca484689f0a1bb037c20550d79db20f6c30b8f30a18b050c79350bb81ca3c5285cc60d1fe9429e2008f149fd33fa4798509188da0e941c7508d83fe3a9a842c6171e2941ce2ca856b20cb07340e581a10f4a067a824c577034140c62bb819ea04b018c872419b806e066a7fac6551e6d278616a82b713c13fa678a8f8f8c2e3b6273dc58103ca06b273cc58d00b6092420690649cef098c2cd8f9a9ceb098c8184d93852a0462691c0591a45032e318855680a301441ed80cb21be06ba065c0cb07b601426b7c35106c9359e28d87090f01032e02883d91b2601540d7840f0196018402883a31ace39bc726808101be35bc0428e5b1cea166c0e581cd048a03243838757071642242368e79059a37ea72dc0551f5e092c86b4d679b26014402a81af081e032c03083a30afe0e343ab87071cb6166c04080df0396091406480850c2e359a72dc1af1ca3185c3058e509ca70a1c1544dd38b3e072a6cfc28f1ed5))) (q (q (ReplayFast.packedGroup 6 0x418c38f8703044e0a0489b8007013e0fbc5cd8c77078233aa5edd1cd03d21584872872320c6471c04b802502ae3eb45ed8281226e013c0268b9723aa30ca5edd1dd14420eb45ed8043028a2f225edc14500861a245ed4a2185fe089c188823f14421a2464a4a21991a060417f84d7061a139463e804305622f04232829d089a28828eec6830d0e052c66451dba3b631dc1d98c7ca3b70ea41d68c9aa3b30fb47eb82ff0d0619147f591d9052e2f6a8ecc5c9144d473604b815502ae3efc8e651d782ae475613180d0a3a7036413551d1808a00e459151cf828a2f028e6c14500862eda8e5c0dd163147260269070a38f025c304803900862d1c8e2c14517a5470e0688fb4a38309240ee89a8812f05540ab8fbf012d46d606e826aa35703745d2482da38246ac5bb4097a36a025c17f8311047e05541838157004605ec13391b9237a46b48e0882d16ed47061118227183d46f68de824b048e311a8dec4e909be135c2728b8f04923ed28dcc15701a146d604b82ff062208fc0aa830702ae318c5b38c67181a08a4011817b04ce30bc8d6825101a22e4a04bc2ff062208fc0aa8157012e318c5b391b1181a08a43f28022a36305540ab8fbe905b2d945ab8b61048e08948d6482782aa055c4134097905a05540ab8097044a089c4138b60a23318545b64ffb86220c1c7fd508f82ae03441229118904f05e401145c782aa055c4138022812f20b417f8311047e46d4274815509ae055c7df80230a9e20a484791bd0816209c8e0880b237202041d181530fb6171c20f8b6d166a06bc63b8097236147068dd83db237f46fc0e981e9164d46fe60481dd164546f61e983d5040e202c8ddd1bb03d6077c60451bb9836074c61f508f82ae05540118549236a13a426b837f0816055c0aa80230aa6153c18883070bfa0374132482d85fe0c4411f91b502aa137c183815716ee310c01181790a9e154c60f822303a6202c8dc8c85105246ec4128387211e20b43938fb1228e4394667856319c617e433086830d9546ee0bc82ff062208fc27484d72376209c20583d307aa081a8ddc1790102081c1e9841f194546e61ce91b787860f04103508f82ae163402d8d9b035a423c5d251b582aa055c0bd8022a367052c5b751b1809e0a028d7c61316e546b60aa8157103a008a8d5c22516c11dde27a833b0eed41962d0806f20c946a604c815ea34f107404c815f1df20fca8d2c69f0b7613aa8d1c17d02f609928d0c5050d2e0544384519f8376081a8cec21904d5192631c86490aad466e895816a817302e40b5519989c2136c24a51978a0a25ca8a8c69522a146562db83eaa3270d04358519188761284229518f84e617bc76a517389fa45ca8c6c5750345462e1ad826d8cc21444365426984da0c14134518983660b528a8d1510d51461e1ab81b3230b090c13351838ad6068a8c0c50f0dae0d6c36647178e2e1af28bfc35304cd45f622280f8a2d70cd47c447bfa2d61efa85cc0fb217145ee33186caa2f306cc13351778aea15c435a5175841e09cc116517386823e228b8cf4f22390fce1f183f2a2df1b748b6c63f0d6145ae3b78452a2d306fc822516786921af288ec50b22394596193862d0d4d457e056915ea2c7084c1ad826aa2c317bc35f515f8146008a8aec18d0405456e14382aca2b318f48a1515789b6102a8aac21301a1454e2b78380a2a31d043e14f5b9eb61aa23cdc5ed0f35453e270840aa2870cfc36e84f10d6145063a283f08e731ce435e513d87c60fc289dc57306fd44d67a786bea263075c7445127837e033c132511d8bda1afa888c239220b15c40d050f7865a170435450ef831a0aaa874c43d092542e631482ac882f0f8c20b50b180ce008a6dec5471b79429e05a823ea10b01b47cb479b8f361afa6e7c5971b9d413e2e58751209e08aa820c59d07311da63b48414a02f17cc35f4f578202057279ec30b04753cee182823a9e6f1d043e84f3186a609aa793c6530d793c567bb90de839316540e44ef98ec61c5276cc59d21651d163a287c29d4f0fac2754e7d8f821d8c1f94e75847238ce10b85e09bff11946f5c043218136f62a885e09b2706cc1324d818ad606726b0c06d0735339e2b58037033d1cde0f390e481db0f3c87b40e181c2358488e80ed01c243bc6b042f780ca3d5a141c58d03590a0680b90e481db03846b080ed009e0a02076c0ed05030bdc77c40ed81c2358439b80250052009c6f58d8105023cc42bf80e11ac20ebc39b8025005237ac0138d8105060e3c3c8860101d90a060708d611e620ebc2bf8280850703846b08f31075e15fc3ad879505030a0473e85771e6243a43de82828e6f03846b08f31075e15fc89a86f70c024004076838e8e630194858813686470194097411d867a0472076c46701c2358407691111c6605148218dea81db43a4076806700ca3a9c71981251f51095e2af802b0df21bdc7d886010ef6062c73d8323041e095a372c02b202e451a140c0e10302083414042f781da01a46738f3684af16040268e7b04ae43ea140c2f71db1095e140834b04ae1cdc37242f78e6203846b08f3701da093c753804d21d20bdc73e802b00ee1be47d88dbd19d6364c6c0914707823cc26decef91b7a3cdc076824f1d4e163439880e11ac20bdc73e802b009a43a403b86f920c63ec43ca91210b4e3cec79e8f309b7b) (ReplayFast.packedGroup 6 0x25e003856509ae13941ff83d31bd60dec2f391c7012d467e17f84d7233d47de015802716c1475e00391d719e9404602790111f3947be2c785f8a3bb3efc11c51d785fe0c448d88238a38b19f45a951478d122d4a025c0070622055417f8157228e012c7df823919e9012e8a3804b0746471459a83a7240e2cc28e2c04b228e0e8c1da83af240e31da8a3d1c50096095c8eb83b5228d471602583a304ae001c901860d07fe37ac8e251d78c1a2d1a311c311060e055c068862320a5012e0aa81571f7e012a7d6c60d1911012e0258257000e0c4417f82390c1a3eb45bd8cf58ade33d27d6c2570c1a012c8fb81f723ba168c7d691ef009e1b9460b83d1041a24027d6c25703ee13a426f84d709ca475c7d68c230dca012406e8fb4a3af475c60b4f9f9f3e081a902c45b06f5012e12b804b0c2e2db2025c15502ae3efc02551478c1a329a025c25723ee07dc8ee920523de48248a3860d23ae1c8c83186170096329a904c2570c2e06ba903cceb01cd481601381f702ae15fc02790130dca06bc889840f18462e3484780d104c630228f7c1f70b4613a426f84d709ca304c372860d009a01246448c33172e083412751d783ee1b94306804d009232fc61d91d7173d012e013913700ee013402591ef17c6475c5c45203968e183412b520181ba2cd28ffc0850826396a8fec467025d47ee2cb90f0a3f307ac8a351f784ae001c188815505fe055c7df82390c1a2d1c2da856f0bca0ffc8f5c617166947961b88022a3bb095c0aa815702962c547df8b2303d6451c3068fb1168e1e4c0ab81551f7e2c8c0f5855f209a185c59891dd1669476602185e899eb0ffc8564c4d99ea166c2cb8c4c99eb33d42cf8c46902b013c1c748138b6a406a12bc25723b2205462f8257000e47ac8f6817902f6303461782050abe07bc2c088130b4e1e448f283c318a547b601c815502ae008a8f5c03907460ec48dbcc571ccf15bc5884257902a317c12b8e6703f22cac01b91b69ccf205462f825723d6316c003831105fe47b401c8b2b076a0ebc62b8c53008a010c1ff8239177e399c8fac54b0bc947be0aa8481025d47b612b8039102a317c12b802518b62cac8f691ef00ed47ce2af8045181947c60ca8238a3df1be47d88045008630347368bbea3db013c026804b18a630bc7ea8be6a3d715bc00351b783de303212bcc5b000e095c5c2c56f07a22c461ff837e84af205462f815702aa008c2a48c57218e095c1d183a70702314c25a839e84af315c62f860b02f230340bd8c2f03b22d9c0178b11029e2e14595804d00ee039c0608256970b317c0bc8c0d02f630bc0ec83d9040a204a40ac15502ae2e1401180070aca0c4417f84d702f2154c11c881518b6178c8cfc687233d20565b38179181a00bc0bd8b85000e20540e891eb074646dc1ed8c531656013c8f286f700ed47ae0bd8c2f02f2303417f83110472154c2b2830709ae0c342f183810c7a31ac358867d05a20aac637829923d30ae441c4815970a431c0038565102a479e1d185b2902b20545958179181a05ec61781d507b6204a8f2c17b185e016c2c68179181a055430090011a460e3c5f38467026e0ad40ea8fa8902b2d9c0bc8c0d005e05ec61782ff062208e45c290c7000e054c03981d7009a202c3ec90e301320e8c40a843101ce0f045ed8c52a18f05540ab90c6a3c7099c06851d982962caa5c2d1cb170947462da909d0b65471e17f84d707fe1a1c2f3919f8d121ac22b0c2b91395025e31e8464800f025c2b080450072303459581ed05fe0c4411f80970ac2318c5b38b85008a30341148043177e00e4595802503121c7c391870320c6472c62f919f18ae0fbc1da809f000e01da8cfcc5f181a0624391906316560f448cf8e6718a6013c1d780769ccf399c8e3519f98be2cac8cf83af18a63eb43028c66a33f30341148b2b02aa26bc09c919f025a2f9a8e5c68918e5471e09c8be6970b00e45958043177e051c62d4561812e15845c251af81ca328a7d6c3c50ca92e1601c8043168605145e84a2182a628845234561812e00e42b04a21820622c22b0cfad05fe0c4411f809714422e1411391c70ac2474402191af07da135c2728fd723b211922b0ca21012e2e1488c8227004a47442b0871f0e06472c8f0c085013d471e510911907a646be3098b3e9f5b025c51080391f5a446630a8b349f5b025c8e38a2100722e14113802523a205d4021856107a2195459883672232037458c80851f59446602a91ca8ac3158439b4fada3c22c6a5c2c0391629288651091af14422e145b58fad22312e1651080970c262dcc0f991e3075a2dbc3448b84a3c7009402780770df23ec48d88b610ac220b47fe8b60a3bf013c0ab80d104c62d940ee8bdb8b1a423a510d1c7012e28845ed91df009e478c3098ba1237209141318c3f03ba16340d687271f6206240228c1aa3c7013c1b38227004a021430980450086306c5e6817503d206248f0c71b0e3e003438180fd0135477e8ee8613190147762cc83bd073947561d183b519d632028e6c10317812f6e51086150c26327a510c227238e025c01282ff062208fc274815309ae0c348e6818102ea15840f490e50e3647745ed840b14420d9c0278281075232ac02182b1178a0a744568a1d012a03f40064a21a3ba01cc01291d50746039c6758a20a3ab07a42b090e50e46)) (q (ReplayFast.packedGroup 6 0xbfc26f84e507560e1c59f858f0bfe42ac11f8b43044e28443308490943b125487f4a0d8ade00e41ea8b10809705d4072804a901b270413d8a0c82eb012c0ba817b23d9171e3068b7a82eb171c0ba4427878633aa12bc4e909be135c2728b6b0446304a0bac42705fe0c448d882390096095c003830704ca203450e91bd148646ec523802f04462d2c8fc871f0e0615bc01c817501020dfc1f691e1172e00e48638e4896972e841238c3e948f30241238b8c948716d48544a1d84ae2034183831104ca109c17f91b10472012c50e854f103a088c7248c10948330248dd909b183528768f6804a901b0c1c1888265084e46c4025825716d62d945ab8b6103a6091c406482b8da21ac2406c15502ae00e48638023073a02044064427a362109c02582570622055418381570b8e09944158b6516ae2d840e9840f048e271441b807d004520ae18885c705fe46c411c84270096095c183831104ca05540ab8039218e008c2a985fd237a207441b822320e9188e1888307238d171e06c804a884f012c0aa8157084e05e401b8022884f30dc5b6804b04ae0c4417f8307047206bc11181d301b209945cd8247135201f48d6417582aa055c4058022812b0364132404b86220c1c0ab8095009620ac04a8427166a05540ab817b21f2287204bcbc502722fb2025c095084e2cd412b81f30b8e001c2da82570096025404b81750b1e17f42138b3518ee013c3118311060e29041328bdb186d290600385b504ae012c04a809702ea163c2fe826301cd171e04a8097084e2cd412b804b02ea001c188815505fe055c8ed91dd116111360ee858d2025109e22685c70c46107c213462382aa055c7df91f6884f171c04b842716d60ea412b80950c4616145bd91df01cd188e0f99012884f171c0138257012a11341f6804b012e05d4003831102aa0bfc0ab8fbf047243ac3078427184632240f4804f202614d414045c7889a0fb412b804b012a025c0ba80070622055417f81571f7e08e48759018889b05540ab85c7089a3efc591444d85fe0c440c082390b8e2c5412b8223000e012c04a809702ea15940aa8153089a2c6c52085b50b1e43ac2f18623008628841b6811694832cc40aa8157168e103441490f8889b095c22690189057478c073444d85fe0c440c08239162a095c11180070096025404b81750aca05540ab85b50b1e43ac2f1862314420db41eb83711676008c415844d16a61aac5a54a21840616ca458c5651161171e00382570096025404b81750aca0c440aa82ff02ae171c1d491db1f7e08e43078c89116316d48cf85e28b8f095c04a804b012e05d42e38b6b03e605540ab88b11f7e2d82458c04f000e159412b831105fe0604015823900ee1bdc800860f16f616d42f1862316ca3f942c6908f16ad171e04a8fbb04ae3f540f482ff0622060411c91b5012e054c52188b10b8e2904073804306e6291c5108bd31781290e17f8311030208e412b8095000e012c04b81750aca05540a981571486008c0bd85530fb62094073836d1056178c646811717a532360f480271866325402686ab0502158c6464a4385fe0c440c0823904ae025404b815300860dc41bb88af1486039c8e68bd383d2009c0ab804f22260a0403b85350df23ec40c280d1211e041c5dd8bd3036639da8dac15502ae202c4d891e5135d3f5612b80950096025c0ba800709d20c4417f84df09ae13948d88239182607cc02780270aca444c03b8c230dee16d480085e30c463f52872c4e90622137c18384d709ca055c13391c29fab013c8df91b49f773eec37b900104ae088c1108027012a001c025809702ea15940f98fd521ca444c8d88c230b6a178c31191b598123f942c6908f1719188e17f84d7061a1394311901aa1cb088c0aa81571f7e30427eac0971fa93eee12b8223012e3eec7eac04f1822209c02091ce9f77095c0138fba979b2fa409c8bc082eb05540ab8b7302ea088c5e64fbb83e601da0bacb73167e327c640815502ae05d45e6cfbf183505d60ba804f0752009c0ab81e9222601dc1408cd30df214d438091e11742423c0688263187d05d602783a9004e05540ab8fbf183607a41408535083e404a04bc04b012e3eec59f815702aa05ec0118043179a04e45fa8fd502e9427e0a98172a033183c5a34f9f80ee40648384a1d828a2f12311c6310c4e19f435840979f760e1404a804b04ae05540ab8b73167e327c61f802703ba01343078cd31f7e306c07391d5050214d484740958096095c8eb809716e6334c59f8027012a287484f8c3f03ba0134838872d20c601dc1d1862317423e7c02190c6a13f05540ab817b21f13e7e84f9136943b02540258097167e095c5b991d719a60c440aa82ff060e055c50e862304d62e8412590e51f7e08e460d82231f3e26a2872c1d103ba443c61f4a1d979a0f140bac147196d0256025809723ae0c441838c81236a012c04b8b3f23ae334c8e0817b04ae2dcc003831102aa0bfc0ab856f1f7e0ffc0118239008602540ba8cb7075a47fc0688ba082eb0f449024095979a306c11181e902ea013c1b3802705fe054c1868cd70562158c14e90e5143a22b407e871b012a00328e0d1d70096025c6698b3f04ae2dcc188815505fe055c61f8fbf0472306c10382232381025e188815505fe055c8ee8096a4072d946238c3323fe2e3a8e3c2672371) (ReplayFast.packedGroup 6 0x91c5cd429d853a001a5a1c1f903e6317a14ec1d1168620b414e809b16ee07cc09f8be696ef0a740e88b43105a026c025806b03c207cc617482d807a20b25a1c29d16862cac0f38b22968707b40f98c0c94eb46fc6178c0d03ae2caa507c06b025d282e60b817b02aa055c021802300d605045ef48bd80862c42416c571046e067a14ec29d00be048a14ec29d006a2c4441647f780f6048a14ec7f70aca074417f830d053a20b41ee808300ba419c80482ad034212d4072868900a2079c639482d81be012c030882d02862f8c0ed8be6905b316c0ed8c3a8fef20b43fb8c5f03b630fa416c7f703ea078c61747f780c2048a069c0d300951ba6128841312650a760078033009505d60aa81570aa6008a091c0e501be05d207ec5970bf9001e0038ca301fa0f545a183d1029632ea07ec0fd02460a745d2806900ba0194374429d8fee310c09180fd001e001c651831105fe0c1c18680c1117a2fe402f806d168632141d783ad199e32ec89687c921062f446718a0f183e0904158829d18c60994123882d1415283e3e4912d06220bfc186823f055a3e3245ec0071946039450747f7824603f4037806100d61ba66428b4317f20ebc1d68ccf117a32ea091c0fd008e003c0038ca306220bfc53a8ce9168633bc033806f00d62e946428bf906ce038c631823f16ee009c89b80850df23efc0dc87f712aa048c3744fbf935e40c44164cef800e328c8d58c4319d22d0c53a80fd008e001c65180e318c62ddc1239137010a425c37b4a75800e328c53a8fbf19de333a7dfc1f718c533be07e800f000e328c89681d106220bfc631823f03d2423460f4ce9800e46ba53ac0e516851d3e3a78ffc81fb001c65180e30095001e07e800701be2dda07ec0fd174a2d0c0248a75183e00ac63181e920b601dc37c8fb12242338c7df8c85081e404c2c48ce90cee33ba7dfca75183e2d0c0158c6303d203f45d2804920b601dc37b8601000e2ddc188803f060e29e462182650406426c12389c10782333a53cc15502ae05ec037802294eb05540ab8fbf14ea2fe48628c6294eb29e464290ad20fe310c09080fd174a29d463150c594f23214856907f1886019402f8ba5168607743944a7586220c1c060840f048e01c4132807b14e929e6036806314f142b68568b4320b70ed41d9905b199e32ec5fc88bd8f9222f2856d1b10746001c5bb803d00c632141d38ccf0402423405a90f4a0ff46c4030806b14f32fe4507c13f168522f609c8bd081fb001c06a8b76800f283c5a188bd174a024c003806501f9283e45e8ba5012641fa45ec093215a2d0c45e840f190a018c00348bda18a310c060841b09d2135c049840b06220bfc0a98307047e318c1328247117a29e404c8a0ea18b42b45a1809300c2001a856c0c10836024c03980e6a0b70ea41da83b3190a333c82d8cbaa0df09442c3841120dd425e38280c4a103033c025507f80ba001a83ac069237140661d491d4904f01044134fd580ce03427ddcc57194e41c461b4e77865a1aa26e5cc57081a314a646cc5f075e314a5edcba1074e2e5a5e9cb470822103c6444bc180de443a3a5c7330e952d1e27484df09ae13945cd8fb5081a2e5a58ac40f13892c460aa815320fd1c1e2968172878f0ea488940fd827e2fe204dcb2b01362c6407e80dd22322d0a07ec3c70096026c58c806900ce2c9c0328b2b06220c1c3838b4704ce09248e280fc8e0f0f1c025809b0e0e2c62523d0f1023d1c1e2c787068eaf159400d830d09ca163c8e847078b6a033c2fe43c781362c645958b3f0c2e480207ecb1f164e2cc426f8307061a13945a782d9093611cc15f8a6881372cac025809b166201bc036830701820c441328b27048e03f458f8b27060e0c3416781db056e26fa07ecb2b0096026c598806f060e0304188826500da137c27280fd0b261d5c5a180e7078e18245a38b530bfe0e6436187068eaf026c59880fd0b262cac025806f060e030418882650eae0f1c855901916691d5e07e809b1662012c036859309be13941cc8b530cfa1c1e344849481fb012c04d8b3100de082a064cfb3013b0ffc11f409b948e2cec025809b00d62c7c04e813b163502760a990808137291c59d838506ce2c5404280c11656012c023831102a60c1c593826500e205dc2c6824701ce03242098b470bfe1c1c09882b503621c9c04d90811635026e380802d0dd203f404d809d0442089c11183ed16862c8c2b890ac8e0f054c296817309be0c1c24186d90d950326123858d1b96032415a870702621d5c8624a478182039c0258b11164e01ac58f846d093a137c272838509262c54595831105fe291c122824b168e2f4c2cd90aa948f012c5888b2700d62c7c24e84df09ca0e142498a47178211b458a8b2b06220bfc5e9c23f1686089c4904bc186220304183826b19ea0c44060830704d616d402581c3036a006c00782ff09ae0c3427282390ae2406c0d083ff0bc2192431390f10d61291e025806b163e11b424e84df09ca0e142498a47168e104c53d4a479656166c5238b3f2156184c5a14a47893a137c2728385009601ac2498b1f08da29ec58f846d093a137c27283850926291c1e98a7696232cac0ed80c100960694183831104ca2cac123858d162a02140238d9b212e1cb4209875b168e291c8448b4f0bfe1b0c5a94a47893a0e1458a8b2b0622)))) (q (q (q (ReplayFast.packedGroup 6 0x26cc05f82370f2e2edc2b78383170a118c60b8a0b184e290480a87a08807185c01f829d000e054c0ab8403009e01dc37c8fb1081202fc31b82210ef626ca31bc29d009e01dc37b86010df23ec400385b502a6135c2728157017e088411b877b035e29040bd859b0ade0e0c5c285e1141618dc2324403853a001c0a9815718ee100c06b80bf172e088411b8049182201dc38e877a8e0b0a74003815302ae314c027824d00ee1be48318fb10f2a1c1420480bf23e64132382c29d000e088411b877b181909360a9815704990a063bd9003071903f606280fd0e0a3eb414e800702a6055c02780770df23ec4306803f050210243bd8221017d26ce204815302ae053c05f80d7046e06ba382c007004a00ac30682808af713a40a984df09ae13940ab86e518250a060a981570dca308a0a7c15302ae1b945c640fd81fa031414e800702a6055c6298c670afe053c2bd824d804a1c120a7cc5302f6019c0a782812025053e0aa8157004a008a07ec0c5053a001c0a9815701fa01342c0814f18a6319c3d98b93049a0a04809870580563034372c409046e02fa140c0d71b950936026800f004a423a0a7c0fd009a0314049829d029e18345898281001e009401e80771846093487242818c1a2c4c0268093053a001c0a7815302ae0a0420180bf01ae08dc5d38c230056093403b42818c1a322414e84e909be135c2728ca70e5203547da40fd98c630ba062c04b018a019c07e8281190a30ba140c29d0096031403380fd000e333c140870500ca1b942c0804b008e0a7403b86f70c0239ec4d9824918a617c480949b38096019409f8bfc8e0b012c0238c5f16e630fc66980271f3d0a06025800f191a0a044e18c8085030ebc14040fd818a037400385b5009603140328067199e0a744d990810e0a320461f8bf50f1203f466d4705999e03144d9804b00ca011c007829d0e0a1cb4831875b00ee009c0148b6b16ba2d64588857f1a462dba382c29d199e03144d99081000e16d4025806500ce03f43828c3317d241546484705809603140328067008e0a74382802700ee1bdc8008b570c2e30dc5f68789195d2d5e5f3878718dd26ce80c8c9f075e31da382cb7316ba2d945c083af0f111b96013870484af37dc7d440c5999e031412b86e519011c0626f8307061a139431386ab0d951b965cb8c53053a2dac0038281226e1bdc300909b18661be43808027010a15c4025801b001e0c342728fad0b6a166c80d85fd0bf206d40d0819f0442027c1f685e113663252140c3b5183e31da12bc0c5199e012c023829d05020ebc2bf86e500d61c14013807720261be437b90630e0240043ca8b571726095c3068ba684af01ac5c48b930bd6185c12b4b57809601ac00385710036003c18684e5010a103c209825717fa16d42cd901b0bfa17e40da81a1033e088404f83ed0bc230144d9c6490d86189a12bc57f008e0694003857100360bfc26b87871a4631345ab89b3197e33142da83ff04ad2d5e0d28c4d0afe0a740038ca7195e16d483487bd195526ce0078b85000d1c1609f8b5c8dcb15fc1d7804b008e003c14e800706220c1c13286e5004e2d9c5ab8b650f321ecc394872d16f62db43ad85b5170a0e3c07e8b6f08d62e02372c073009601c42bf83af008e0a7403b86f70c0240041c784670dca1c145c745c79756165c2e38bae8dcb0ebc2bf804b008e0a7403b86f720020e3c2338601060e0c44132807300e2003c7d786e5185e1c167f88fa88dcb15fc14e83af2026103c003909b240630dc2da85fd189a40445c28c3a8503012c023800f053a001c62f8b731742009c4e180770dee18041408bf500d630fc2c6878e8503317c5d08b7300960314667807302420a0403845c78b6a1b0c2fd4281800e003c4e191ff19a6166c2da80470ae2006c1408221033e06d42fe4281800e16d40428027053a0bfc26b80770df21bdc3809001013e1e1c1f68cdb04af291c2f040c5999e012c023829d000e0c44183901f23ee323403b86f91f62095c140824504ca09ac0da80c518be306c5b9822311ed03160258047053a47dc03b86f70e0a407c2e38b8d018a2d822e3c04b008e0a7403b86f70e0a171c5c98b67018b021406245c7853a001c372861719ea2db212bcc8118a6095c3bd8c108503012c4d98073040e06f4023829d23ee001c6678c8d00ee1bdc800828119c633a42bd86e50b8d338e85580068503012c0398207037a01ac023829d23ee001c6678c8d00ee1bdc800801b18be306c5b98ba117ea0a048ff87870ac6334c66d80c7818e335a646d01f0096003c6468ce3075e270e4e183a9193d338e64083b518ee33d47d649b3a3ee407c667804b001e01cc14e800701ce338c2bd89b31386095c47b49c3875e0eb45c28cb693670a7466791f719c615ec27484df00e6039c80f804b008e054c26b84e500ee1bdc80089b3138633bc6748c129387227c4d489c1086a10c419489c9234e270a677c04b008e47dc03b86f91f6215ec2f882730ef6334a674cb8d1f5e308a4d9c9b304e627122bdcc8d18a62e4c62f8c670af6104c8094ce380e6039c80f8cf5000d333e025807300d2039c025800f000e32ee1de8e669947161c83881ad04a22e4a642cc3f18c718346234be3877a2f8a621c06901cd307e1d18be297f33e443544be387fe3eca5e8c5b5174b16642fe4b77986e) (ReplayFast.packedGroup 6 0x55426f84e502ae0e1420783a50e522c9c0bd803f004601ac58f849308da2632069c0850006031459a8b2b0c2e2cfa062c0850499025e00180c5010b021402e80d2810b0c1c1888007004a048c030826500f2018c14e808518fa316c5cf8c3b141a091c58a8c9a810b025c091806100f2017c03180e509be13940128493060e0c4413283a3053a001c3d5808518ee05d45f6846d138d0216023829d000e0e941d88b9716d630cc64080850c6e41bc6444097853a048c03d8256804b025c0128063024503ae05a85e0812f000c012809707962cfc59583c523d5009600180eb0136038c0758003004a47ac59540eb82460394012814f053a0a04075861718ed03ae14e814f004a0394140830700c20c4402e826509be13a402f800709ae13940758b9b171e2e241d38e790f12171c7da40eb853a053c01280e50502018402f804704ae0d9c14e8007074e30dc5f6856f20121eac0bb909b08ba2db439380eb17890a066298c57074e095e03c8900804b00940018b3f01ca00946408003167e317c14e8311060e327c091806100ba095c5ed82651696103c03c89c4829f1fdc0a7425780c2017461f8729174106b602d87b2829f0e8c0128003053a026c5958b31049a2cd40a781ad164d093600180e3013506b639480d5163105d65bb8c56829f2cfc598857f02f60e8c14e800702aa054c0ab8b350ade00fc2048023070602fc023806708ba088411b8b1916362c8c20780310501031606a809a804b000c01283dd228d00960038565000600942ca85b303fe451a012c0070aca00942c78637116216cc02582370093037c1014025800e1594001829d06220c1c13380250092025c02e91bd00f223e204bc003000e1eac04d4049800e1eac025402586220c1c133830d09ca2cac6298c67185e0094025862300662e4c0ba90c7082609442d98837213900966298c6700ba1ba45c94003800e06b40018049004a025c37d91da812f001c00180490746009403980c50f561f2402580e700ca025c1d48bcc818b0314012404980e6012402580690e02039a07ec13f17e1031617f83070d120d940a987068093000c1d187ab000d000e0038025035a1bec001824d029e31dc0248007004a031412b859502f615942da84090aae03f42f042578006053c06281ad000e095c0c0857a84af053c0018c33009a09340628007004a0a74608802b00ee1bdc3009071191216d42c780d51ff5053e06280252186001a062c0030096031463b806d027e2fb2062c04b00e6310c0258003049a009400386370093183c6444003804a0124013802900062d643e491b28007001c01281ad00921bec0158003049a159414e8257035e102406a814f0e52103c72d8c09184605ec2ca85b50bf21784062855684af001c0d6815302ae1b92024c1ad004a001c37d86f904ae013c1c2824d035a009414e800700921bac06a80770dee400429a8b4717a63ebc6534535809e0a7403b800702a6055c29a8221081202fa375c1fd1059012606a86eb070a404c5a38bd3009230da37cc257000e00942b285b50df2178405a85e28df300942c780070b6a095c2b28311060e03f42fe855581aa406c13240fd8b1e16d42aa80fc818b16d417f84d701891bae2c2858d188d095e027829d00ee1bdc300804b004a01cc00386370e02039c03380651f7644548008601009e311c5fe858d04ad18de00d85650b6a163c2ab85f909be0c1c18684e50cb21b2c3418626849b00948e5870118ae001c0d6863718a61bac012829d18b609345b38027222640446338c6f0b1e43c4639424d800e06b431b8c530dd6013c012829d02a6055c1268409017e088411b8c0d00ee404437c8c6f1f623ff42b1867918d51c0600381ad004a1bee1e98e668dd70e8c1d491b68c6f06b400386370dd6316c1d98cbb18ad1bae31b83a30dd601b45f381ad004a164c0aa815302722efc08b84b5073118de3758069172606b453c8c2f009a009414e80070c6e316c1e5875718ce446c6518b670e5a093437d46378dd601b431b46eb804a001c861804a8c6f05045f345358df21bdc7d89001071a14d42c28ffd1845100e06a804a835b003c01f804a81fb0bfc26b85f9018b291c3804049809a069403b86f70c0240048388fbb1fca3222012c007018a00941d187aa804b0314012804918bd031e0bc803d0045012614e800702aa054c0ab856f007e10243d58383017e088411b8c1b0056012461f817b14f2008c640804700ce01ac03b8ba117ea1be437b8fb120023ff47d787870ac6334c66d8c4d018d01260158073009a01dc37c86f71f6218047fe85350ac61e3c0d68cd71742091422d80d720ea0f7a012c0c500e6001c0a9815701fa012420180250056102405f86eb046e1e5a201c04901fa031400386370e0a100c01f8a788e0b031407e8049000e1bac653860d18ad1bae2b791328c6f001c14e800f008e01bc0348cbb18ae18dc61b44038dd630dc02684028dd70c441838bd101ae0992201c581080518de5cd86eb0f31100e14e800706220c1c5e8908f04c90126062803f018a01242048006809303f453c8403018a0a740a98157017e088431b877b0e46418c03b804d009203545c74637800e055c0a980bf046e185c6064403818a001c30b824c81fb031400380fd0e0a100c012802b005215ec30b8073053a001c0a981570812)) (q (ReplayFast.packedGroup 6 0x2ea892c33f0c621ac288dc33f062d446611c85b50ae2178288ac08f07d5444e2e0823c817702ec11c510f86aa1b641b25101851e0b4287cc1b306ae3df287ac4470c4d43c634e8291062d43be2a785530bf11b0628486c0a1cb18f471e50c382ba399407d90c2a1ab0c9c5ab4107820e3dd48b24b0d82f205ec102408589ea021253eca7d161a2a12858c6df06c929f62f785ed14f93d2610290b1041509be2f5826e987f0d6461f40cb89f23d2435885d30bb2032a863c5930aad1ab631e86ac97a345d45e891a8a18b16c410550b9a17214d2861c6291ba53d2e1a886d90cc63d2a85cc30b0dd541fe196907ea16300dc8c650ad837e0992850c2c304c9426e1468316a12f084c7b79091847600f47b5c56b034109663198f6a84ab0964179825496e715ac11e43258b2a2dca083c325020e05723e3c32d0e223d443d987c70d51423e1a6911ca1030114824507f8e223d440ae829b1cc941ee1a98364a0eb3994837c7c30de62902320c6410aad416e01e803b0551413e1a4911c84570c741154b618bea2d82825c5b5208b166c2fc503b8abe062a818c00f022d399e19d8e670d69407e15680410555406615581930bc9405e19d864b09ea1ad2626cc4d15760b8c4f7501583c634d21c9c39307bd404e2078eb6a02304944ce50038ada178a0ccc10f03320aba7fec17d02f6099a7fdc1bf22d201941344ff18ae2178a360c6530d813f9614386430c6a2d2a7efc69f21413f762a585e29fb73ef403582649f7f13cc6e94b718d3a2dc27dec26b04ca166c0e6482b867618fc4154fbb89e63ef27d6c63f0da21e3a5edc4fb06722f6a7c8c44509d53e3618e835e9ecb05e40bf82aa9eaf18a407d91909cf7191427b8e7a9e7b0d648bd4f3b855215d41564f2780da04ca73dc1131ba5399e1558571171d08b65e8822c9cb715c47c042bd869e1cd415e4e3986920d7a6fbc0650259374e25a8f54984703ec6114dcb8cc60b4a6cec1ef1d11366e1a789a49b33347c0f78d3099d333a472691311a7933a667481e503e238e26c9c31f1ad3040c0ae4cf580ba01841324cef9e760d92674cd2103b234aa673c383228a00fc11c4033866e06540194ce38b2a08325a1c4430cb618d45c94b2b96862cfc0fa8b2a99b70d348b84cd7850e0b3a669cd411bba04e47094c1b865a306a5e9cbd30f65333e7a786e4998b32fc0fa8b40997f2cb40fc8c60995f017c0964cab986207845964ca7861608e25acc4f716b12c362f88b0c99470a7c18b4c918f861bcc37d4c8d9c52322609f8d58990b0a1c33182d09903017c0994033806608e263bc0611ba531be03081cc98d73b2476286051d8d319e1d185a698c708341028061206d2d761ad8b5c98bf14245234c5789423d925b2c4f716c9314e1f786a8986f0a1c5fe87a50d3a30da626c2eb05c2278a623c28901de0aa2621c3210d4d30fe33886ce987744744c74c37850e1e941ab869f169530ce2cb8674985f063411e4b5d8bee17d45ae41358da2198c09a86b0984f142c80b4c2383020aba60fc17f16f5306e3548f750f65305e267915698230c0c1544c058d3e085c18b4bfd866e065c5fac64305550af615e82528cdf02f43374baf975e05725f6c15505123d725f3c32d17a605725edc10f01712f4e7ba8e6497a31ccc38a4bcd80d6072a5e2c109021e008a5dfc4cf02d52ebe7b4835e97570d1c49c4ba78b6a08ea5d0c33706160a7c11c4b9f8a8643525cdc30b05fa0c445bb4b9786160bf41554b938516189a5c7c2ab055a2e36020819e9493172c5244b89851618d47ef4b818cc244025bdc28900452d7619b8f5d1ee20a2c2ab466f89f605aa23bc66f16b910e621c847696ef3dc46ce831696e7019c0e64b7185160c5a598cb3105612dbe18b8f71042e155a5b6c19704792dae01f838296cf065411e4b65822605aa5b0c5f70aad2d7633585568b7f085c2df4b59866e044c05e816a96af17243544b4b8aae2c9c0e082d0968f0a1c5054b3186160902593c65d0cce155a591c18d04192c6e109823a963313ec8cd4b15865a413a589c6971fb9031e2c680c696230eb480847058c8a1c12523c34f22c129061928f5694170cdc87749c3806244924d9c059212122c60298d9a906f07bc82547f7865246a2372c34d0dc91ece196815e8507016c14147a18b3245223cdc0431ad11e660ef909a8f0f01643c342578ae2095a0bac57302e91e5e02290308f1f13f48c947578402339a39fc3db21e91ca60228f8c8e4710a428e471d8a0a108c3cd4707822205aa382c28720751c0619687111ea2057485c8e648df7040c37cc32d02b91bae0d990448dcb142479346bd8a1e0d6436546bb8a0a146a31bc64508c9188e280851a89972dc45b784ea857b3d3c35f86bb09960af439f45c7860a0be411d457b8a363f6c35e453586ae364a274c30b05f6063411d44e584ce09ac04390b0880b0cdc79e82aa87bb0cdc0c68f3d21dd0f2e021904722a50a06205804509e60a021e2c5df1e910a062bb838084af00f411b81a2849b0fdc20284ea82ef15b44094175808636620a7c06103fe1eba069c05f1f81031e691907b1fd103160aa8157018d026e25d8690812f003c1ce40858c7a1ac2012c3ff0bc1001e03280d08007001c00180850136034c01290c3166100960428003018a2cd404b8b19004a2cec595809b053a) (ReplayFast.packedGroup 6 0x17bc589473d8656172c5fc473b8d362d7229dc5690b2216ca289c33b09e245ba246c1030df23e1491540c783aa031a176c3371eba30142fe42b3a3ce1a0433e82b305da144c2468ea08a27144c1d2853b248607fc74a453ba04a0ecc8948d348a273a6c246c1ff2252490a176c5130566479c0e883a30ad219e42c886810cfa1cf4921803904021cfc1c08b5305da3c2c78d81af1dce3b0c2b1853b08b2050c710873b0cc21234823824d07ca3c5c2fc86091e311cee06982b51f521c9c7d8873701be35ea29dcf0b0292378a176c67d0d020acc39e8b5324861cfc2b483a300720e0427991e70402144c0e886790a763cb47778e731d9a0a642b1873b0e3618047d4877d056a38a417684651ba6110464042ed85da034a39dc1870e6e08946bf87ab1e510bb633e86810cf23cb41008e730ac60a64766844b03a23224246850d1c521df415b873b0e4e0bb47d8835d0e6e05cc0b08d7e9913116439f824d245e3ca229dc681056619f439e92430e7e15a41d18039070213cc22591e70402144c0e88679074a3bfc91d8e5f0532158c659871b0e4218043d3862f0a763fa470d8c95091a32246e94c95874a3bfc64a81491bbd32561d18e5f0532158c659924300720e042258c949967061c39b82251aee1eac77d4c958e361c8430087a70c5e14ec7f48d851c3532261d1924300720e0422c8b53049a185477d4b53996632541d28cc88e7b19f434082b3074639845a990250286322239dc73d0e7640b4300923096a7388471483b3204a3472289c2b3074615a433c85910d0219f4180869d0d3e333467e8cb50aae0ecc1d2817902f63d945aa8c99185a31440768e61053219a460382b710710ace072867d0d0215a41d1924100860e041bf845908c20fd42898d5916aa2d4c0a184eb05663472289c14b027e33346648e2909d60ace291848d0566144a921d243248a3bbc1d48f0aa48b0eb41d98ee6a48735646a883a51a9549069208d590292343a920c14b028a37926f7c297053237ba91fc1431a39479e2b4859123cd48f61f2840aa477409475b523983aa3a4291bc1431c4148ce0139232a46b0134919c1dd00ed408e2c69022a46318bc29d8fe8a45f1854766522d848a0a0a915c49f0c451c5e1a485090e2e476a914c063010546fe28291bf22cd489e28690e8a44b13642994d33a44a34a40ea8d32a44b07b40f08e42a44707cc0f68e4ea44301840e55031803240c2677c33119dd487e05a823ca43b17344dc521b865e47b41b250998a0242648c84f5589da12c47aa4b31866e063459850bd8ade178434f90bca3e709f47c651a7864209f42e58f5b1f1945ae36f916aa2eb18fc8f950f58c361e7c3c247bf8dbe45d2364c35b0d91164e2c983988c8f176432386b48c5b459431687be9ffb0d3c2bd4c27867e469a3d0c34f184d1c1619c870485230a4487a431180da1e8217fc3110006170417f823e89cb3ff42725151864245424f0c12113c146f60329042a13b16ac84e50f182aa43c289ac505226a146a74fc2ab1b5344ac1544da39d3e368c6db82491b513a7e74f91bd1d0d486619586a6a42f07d40f981e71a4d485617c82d2a427254c3728972a423005c00780bea41f141428089a0a41b1c4437d520b8ae60e0a904c45b0559481e7ba8778a40b01ac82152038e221ecc0498337047e0c2c3804f4d8e021ecc1858f4ca40316842ab4b6b88122daa8ffce63092107c60f881d71d3147e62a1839e89a713842698464a3ef0ca40ae51f386761ad28dfd1bf0fa144d689a877ea3db0c0c17c82aa81e703cc08b51df82f2477a8f5c4fd0d6933161a48b12997f331465f4b6586722d92086c441021947962208136a1af0a2c86b4cc583e633128eac7010f013a268ea8e88a3c70c7c0af51df82fa08ea8eec7791275476e1908e38a3730ce45e28c1f2371159e2b3856b05551ce62b4838085831ce41604aef8952129457751d786a20d4c72c46498676192435a457b8a0a15ea8eac1f503e6076c69851d18672307c15682ab02f22f128e5c179239502be0578022821b0a2408651cf855e0ab419b819e96df0cdc5b751cd85f21b3a8e5c17b0405471e38887f69e033b7c78083af1a9947162b7837a96d715bc5b5466b86b219ac88048b7863e0c7419088b69beb1a6c1438df49b3347140fc81e31b3147168e281d503da36628e2ce4103c2349a697d1c5238e07640f88d2ea38f34940f28e3ea38b39bc6a981d71d393a268e28e8903f234aa8e2c1e103c634f28e1c06500ce335a8e0c33902a62dee7b88b7b062d46fe3b2851c9d3f092c1238e9ea37b09447644d739ae608a472551bb868e3f147c68924a37305ac01184d101f1190669d81451bad18ce31986409ed31fdc7b48f8c8d5b13d43564bd1813217345e851b78ada17928dad06f0ea146ce82182d4a02340444af51af8aca3e028d6c1b3048614d28d5c57103453e6e0358f9aa353184476151a78bb618ec3574ddb85320a5c6ed4183830627ba337c33d0cdd1c1e27b833d016e1c1a8cfc06b1f31466e0b5914b0471464e0ec8d4e8d830d34360518d8cd204ba8bdc33506a242c28bac335010945c61288e90a2c3010411c515786421aa28a4cd3b1a7a0eac69b46258b3a18928a3c105232144de0ff8690a26319a425a868c9493292458185cd14b529262e48a48878b0cfc1e240bb831e))) (q (q (ReplayFast.packedGroup 6 0x11f41bf906708960ab40d180b5047e283424783a719620b5c55e8c39178e32b415c861f21f60a6c3d4448f98aa185c63c4427883231fc1d880e518f10e461c88e95074600dc189830109aa138c2a1841918fe0ec43338c7901a611f45068c1508ca08fc32281a288330eac1d380e519390e461c8867f19310e461d3867f07210e7e60a823e8723039465a42d78ab615746568a0d19c9036e3068cf880af014c0fd820103a2310463080571906016c2c680db05ae0ad415c8cdd1d2a150c2cb8cd520e21cb43ad839101a63a6c1d18313060213542718cb9074a328423e8a0d182a119411f86450e510e462338391081a3bea16bc309061e0b5c16886671d290b5e6418c6118820c4c18480e5194203641328ba3048e103c53340db840207ec6208c6106260c2418782cf17ee0adc06c82651746091c4954057840231840fd8c4100a60e8c02b80db0492091c66a8ceb1745036e06c8c4117ee0adc1878309059e0c4c13281a901ca036a0d4c69f0d361f3a02bc20103f6310402983a30d3e0c4c184869b061e398466e82d10572015c06c826501ca1f3c06dcca1174633542088a6680af080463081fb188209241238cd5084e2e8a029c20101b6015c0298c8280af036c10081d10f1218040fd8c4118c2400434d805b0b1a0a0c7d4902320e222c412282b51976119c83b8cd480a7036c10081d10f1218040fd8c4118c2015c5fb869d0d360b5c5d1824700a622c40d490290af20ad42478cdc85af08040fd80db18c207443c4860118821a7c273831509ba13540bc842719aa161c12481ab05ae0ae43128cdc85af33546308571035b182466840578d3e1a6c02b8fe9056e41c42bc81a91bbe335206dc789200218040fd81d106120c3c0d68419059e036c2c0879905ae3fa434e84dd0d36138c5c5805d073e300c3de8beb0926016c33a90710b2e2ffa1cfcbf309ba138c32882b9219212540d58beb0492360c5ff42d78f3216041cf8b8b05ae300c15c8fa903562fac12483cd19d62ffa16bc69b05ae2fac02d8283204641c4122846720ee2ffa1cfc5811fd1036e0fd830f0612106416781d10f1206b4800869d0d362f941cf8e73186a01643c3838f071a313c23386750b2e33246248b91081a036c61c439f883207ec5f2830f06120b3c0e88789035a42d4189839f0b3a1664627826718920aec56083cd14ca092c6bd439f9cbe018c34f869d02f2155c2ba8c4b1732313c15d861f0cae119c237839f079a30f272fc57d189e2e6616b8ac1828630f220cc4190af23a5220cc1d103f61e240d686010d3a1a6c20c8ac10f3243ec15a8cbb17321674247c48f0ce92e6680081d10c0241c487d82b50f32139c34e84dd09aa1a6c2718b990cea165c06c8fb49733119c1c780d9173132ee0e887890c0240a406c8bac958310640e881fb0f1206b48008309061e2b0461a838f08ce397c77f82d119753bfe34f831306121a6c2cb80950c05397e6648d7a997707ec0698bbd186a07443c481ad19761e4c8169001189e422461e808108fa419c2258c4b0aba187c14d862e958307ec184830f0f7a0b445608bbd07863584240814918792b0602f8f968833106456080811cc12b060e881fb0f1206b43008e5f01b22b0272fc1fb186a01546bdc0d9172110660e881fb0f1206b4300841901b22b0461a805517212b063cc805b17312af661c805b18f1106606c8418884f02046754419883207440fd8789035a180472f879905722eb220cc30f061207ec16881d10f1206b4300869f06261a6c20c8265157a109c3cc82490f9e2ea2213c69f0d362e4412587cf18911066187830903f60b441898419157a109c1334abd810229923e7c5990c051066187830903f60b4434d8419010233ac5608d7b1891106604081d103f61e240d68249061e0c2416880c1070a1a6c5608abd0a161e843e786f10c2e10620d6c60106120c3c6188581035a0b4463882b920523ea40d5805318aa2e5434d83c3084e2b046348d7b8be62af20d6c601200206b462a87bd8b3a3a520d6c69b05063ea48118245056a119c83b8c69035a03645ca478983f608040e881790f221e246308c311af631c42c087bd18da1a7c83c906918ca165c5068ea198d2182c62c4d7b8b021ef4636907918ca3a548338a0d18ba3164864860b18aa166463447898f2207ec10081d106120c3c65d8c411af6320c02d8ea10ca21e2481482d117ee1cb43ad902308ce04c277dc0e519413a8610081fb03a21e4465d8d7b1906337475085971d293a866208cd5035a39e45d180db19413a6e33f8cde9d2b1a7c34e81790aee155a6bdc20103f635ea6efc2450c0535ee620869f0626139c34e831509ba0c2426a830f02f215dc1e186250aae337416885990572099c66a824914c932ee01b869f0d3a05e46bd85770aae1664309860d0c2e338465d8ca89af7377c6bd4e738afe160461a4ddf806e1a7c34e81790aee155c2bc85971bbe397e3098c45141a185c61c4ddf9bbe184c30b8e5f2192321c5068c789cbf03845068cb09bbf184c3de8ddf0c2e35b26efc3d920ce0dfc67283ff0c2e32b26bfc60d191535ee306861319c228346bbc617195135b665e8a0d1939332680086010f3231247d78c34996711f42179144992b005c1f54c89844a35b2640c5731ea92d7621485c917f1162623585890cad2d4e18590a08efb) (ReplayFast.packedGroup 6 0x3a542ca81331681009e74a8577004e2cb4546860f1682163c5a4402797163a54064802900e6185c30786f719aa33846248b950b2220b45be8cf7004e1134588842319820f5c3c3847c8def3a542bc80c900521a6c2c78cd1188220b45ba802720be2bf2039c04f17163a5401480c90d363194618882d16d2009c5ce8c61026601cc03b86f70c0248b42ff4b9d8b1e31a465583c696fb2da473c8b7c9733078c8644b9598d207746244b8b9d2a184430a860718c2163c634407380e632fa5c2c45d05592e0e668861718c906a612281a888d30c2418785910b2a324c2348c3496bf184c62a4b5b8296333257ec1dd009a445c91a47cfa0da1f3a56bc69f06260c2434d85f90bfe166c13249c58b36180a3dec1e318611ed63428cb48f0f130425f89f688d30b440f08ffe873f016c3da41e583c242ba0cfc5f10bde2bf2064c3a31f660e8c23e878708d200a4020856b033e0e7c0f283a306260c043e480c90f471e8c5998c79076631fa3d1c7a3166e0e9459e47a387520eb464e478780524204180830f0c8a0ab2234c787073e07945a08c83075a0ea406d846919411e1e0f2839f0aea0e8c374c02906260c043cb8fb3019302d40644575a01e2cdc1d78c78873f03941cf81e500520c24189805d00c2099434d85ff082631e462a855b8c1e322a209c3090626099434d85ff08262e5461886e918d1104e34d85ff082630e43078c4888271a6c2ff8413173a183c5d444138d3617fc12384131952103c4994413848e104c0ed89c4873f0e8c56b438587620e9464142d798fe32e41d38d6c83cb0e8c0f2839f03ef00a43de41e583ca06b63c48029035a1e5a0f2c3a3076a0edc2ad82d703ee07940bc85770f0e30c216bc38500521a7c273831509ba13540bc857721023a5423e87870c4a0a542cc844b05ae15d46548cc119ee116c679861f0c5e1e8c30090551cd22ffa2bac5770c0a18342ba42d785ae1814624455b870a0e8c014908108fa19142ad439f9d2a16645a483a30f122d043058b3700521e5c2bb831306022f8c1cf41fb96922ca4189830904ce2cb40ef81fa95af00a485d47bd80c642ea3c4c1790ad618aa0fdc249137d014e34e869b0b3a07ea014c05300521e240bc85771d2a1e1c0dd81bd027e2fac0a28f9717851e6e30b8c548f0f1a7c34e920080a700a43c481fd00a61a7c34e817916822cb459985a10aae15c43098b448053014c014878903fa2d04596869f0d3618348228b488e63120c560446986020c3c1e8846881f303e423e446988d211f207cc45d241100a63c481fd06020c3c01480f907460eb41d4847d19723284234c45b08ba0ab43de40f98f1207f40148c61009e0e1434f869d0aee406c66a87310eba1bf407c802716ea1e64234879a8e6300a43c481fd1d2a167c66e869f0d3a15dc80d8cd5037606dc2bc88151f5e1e1c2338ba30e622fda07cc78903fa03e2014c78903a21a7c34e857f075e15dc80d8029004b1a7c34c9079026615d43068ca9004a33822bac69f0d3231940128c588267185c3058c6880531e2474a859f037a06ec0db869f0d3a15dc80d81d1075e15fc3c89001102a119c3ca90630266052c0144133875e15fc027879120020e3440a8467081a103c09f8ba90e622ffa014c04f00ee009c0148b5b024204cc56b80ef0aea11a45e34b5b96b62e0c3c38b5e96b72d6c3c38cc708d232c25adcbf308d22fba56bcb5b1f822d7a560c69d0d36167c1668674951b1a7c34c86170c262cdc0128b44943b2cdc1d88b3c8f7b1ca4022831306021ef22adc55b0aba33946568be3191d1ea65ca879520c6013403b802701aa2da206bcba901ae2df22c3cc41009a318466a90710e5a418c9198b75007a1d6c2c381790aee11a48998cb919063d7c2098d2317462fdc3d48065004e00a45ba9039179d1f3e34f831306121a6c2cc8ceb04ca180a3dec469170a08fa3d4cc41009a31847cf8cd4835b3a54630859919aa1ea45ba823703591ea674a859919aa31841898301012608fc5f1879b8c1e32823c4c0530f12082a07ccc8303a201dc1d183ad028a11f407c8cb88f33052c65c47898b563a52315c69f0d3a431a2c0c14b198515d60a58145179511fe0a58c3c8833482423e42d7987230d45f18c4483f711fc33a40f988ba2f3a06dccb9075e2cf202bc653189e0adc601405383f6014c1d1805705ae03e476c80db061e0c24167869d09ba1a6c27184930cea165c20c8d7f18a910661d5857481b73a541878309059e19fc3328c750d3a1a6c33a867f0b2e036a07cc2d700ae014c1d181fb0402074407c841909ba138c24d847d20ce112c22e8581180604ec5ec458186020c3c1568309059e39cc2c08be5186a2ef462582bb08e60a6c5464581857216046008bb517d6157414d861f0f523ea22c0c7ad0e561d0c2c0847302762f0a2c0c2b90d3204ec56b8a8d0cae18ac5eb44198746106423e8beb02762f0c231868e81f30b5c02983a309ba138c50e82d700c600dc18984e7061e138c0bc80df01b2024401180f9091f15dc3cd42d780a60e8c16b848f090312046b0448f85ae015c74a8599091e15d662e860d1981123e16b8e950b32014c02b83b101ca109e62c83918c1a32a216bc05700a607ec0e8842707460e4423e848308ba0b5a1c8c309061e0e4416880d3084e0b5e73983a3006e0c4c180830f0aee)) (q (ReplayFast.packedGroup 6 0x326407481a9004a30b463a81e7158233fc235913713e906a66668143180d03a60bd869f0d3a0eac069ccdf0b2a15a42ab40c7999a00946168c7503ce034c60381a9193203a406387271f6229920d4cc07056e0c2418781a5059e1a7c34e81a90b3a06ac159856910a6155a0d5c1a5004a30b463a81e70d3e0814349881120d106a660381a5199a00946168c7503ce13742718cff092a11bc7b0820513c1034e63a81a90e4e1cac7d8874301a6398467f858b05721a440128c2d1ec2119c32b85370e6e037c5c340d398ea33340d4872d0eb61c9c7d88025185a079c64c80d3072233e45328faf035529960128c2d074a0eac65a8cdf225a28345c3818919e122c601289bf14ca0acc63140d3834a333426e8309061e138c168849101a605245ee4391834a3bfa0d4c025185a079c0d48c990b1a22c40d5c0d9176106a60128c2d03ce398467f858b05720e440d581a919f13c6e1ab8213050e1e945f6815705fe416c01191c321590bf618582fd055107ee02287971fea4122057c0a5015d02ae05590948143028408a41f783f607da578caef15e13bee2b8881295e7004c82b4af195e212845794ed981f63cfa2f9c34f0be644d2765c50f0d8d3a761a8911e9d371414523477d869e1df274acdb122e23b7273ec3531ef939e605882389cd703ec0ae4d3f8daa39aa694cd3f1c9e07cc6944d3fa446079c69f4e739c9a07b469e4d9da0ba079c0ea8d9c9cd30cd48584e5f865235a26efc22518b91bb637686a89b9700940d7822518b133ce1898cf29b8b10ec698c1050c5907a60f481d303d634c26bfc4fd0c7a35f608d816a9af70cbc6b74d71844a35c26b6c34d16252df65be8a409ac302c40b54cf7a1ea147a679c0250475335607d809302b5332619d916c97a30ca45e84c358daa0cd461a4cbb828a3712658c32116ad32b67d6817299531b641aa8c1099270d5433182d305f6324636c8d6e97d70cf45f54c8b8da20f12642c35d02e5320e13c8f8c989f471c3c04c49883a1472378c6f10f0a1462622cf85148130d61aa836498230cbc1b24c0398220d925ffc41f07c639f25f7c63f0dbe1e3a5f5c0b11edd2f8e1ab86691f910fce20f83f297af02cc5b24b99850e2e6258ac20f04e62c525e3c4fb016605aa5dec34102d52ed61ad8f7c97530cbc8ad4b9d89f220aa5ccc63f06760ab25cac28706b2372a5c5c351059d2e160c682ae96fb3e1428f4b378692469a596c34f22692c461a4857a95fb0d6464241a184020682369c4f10a1e1b4c2994abd8a1a1242546c64f0d2527ae0f581d31d390f561ea8eac93a3143424948a786a64032416c2231af91ef687e84508f6b1d9439147a9a3da3f222c3c5c10b0d106620c86f88f37481c3fb47898662443a392cf511cee170490146f784ee3f12374d1411ced161e6488e768abb0a1c3804521a41a1e02247c71308ff1dbc22844199eea39da1f7c62901f62f9a1ebc09318350f5676584731c150f4e6bc81af04463ae21e3c5b50b7209aa1cfc54323e90e4615c8249035507ee0828101114d07de4e88103114104ce19585cb0d5103e6111802f07de06247fc91e081af44ec23240c987fe15b41bd845f08ae1aac85e8521086d00a67c4917309e205ca013c045004a29e483240258d3a1a7c06485771d2a009c07c8025193a00a42258c5901ae3284099901b072104ce099849902962cda099cc3903ea31e4864860d1962165c65440d7804a009c62c80f9193a3a5406487890b22165463c8cb10e4a30e2014c025004e03e464e8e9509ba0c2418784e3005232843c485910b2a1244168814302922fbc0a58bc701a62cda014c025004e03e464e802901ae452c0a48bc681af009c01280c91d2a00a4840829501f23274656855d084e16642cd859718f22af40fd8cb0813b1994248402580521e5c012914508020c4c180809c804b3a54099859f0b2e1ba41e983d5019232fc01285871681009637483d507a632fc74a81330b3e165c1de85790aee03240fb80250f22180406b8c351916472462a40d78f22400406480d718d230c47d787a881af03243c8804f0f2a418c30080f919920e7c624923301ad0e7e838847e83ef2cb43068b4882671ba41e9802921023f2c07cc02921020c04187813307a203e2099c1f7004e04cc65041f780524204180830f07ae1f2420c4133804e07dc656855d026507de01387b48267009c74a802921020324180830f0c520ab42478c7918b21834654859b0b2e30e41cf8cb0804f00a48408301061e009c1e3813320ce2e12099c1f70dee3a542cb81328f0f27ac17089dc8def0f1c0fb85a300523f2c840455b83ea1ef21e3c1f70aee1a7c34e83c7203604ca226cc8b19ee11ac660441398aa31c42358c5c878f07dc0998577004e40240fb83c70c2e31721e3c577004e126474a859703ee032430b8c5518622e6463841fb8c3e4224817862e83ef009c1e383db18c20f6465c81f719063a542bb80c90d3e1a740fd8c412036183c66a43c7804e07dc74a8029008a0f1c20d808300ba018420941fb83b6432473c8cdd0b2e33520fbc3c303ed06b61688b51057207ea039c15902e5009e0138e9500e606b41e3cc8318aa163c2ad4073804e1e6c74a85990265009e0398e95004e1a7c34e85772036165465f8133171600a46688cd5105a0f1c5ba40738d3e1a742bb80272036) (q (ReplayFast.packedGroup 6 0x306466185732256032460a82a9179632f412084cb033f0a5c11489aa81f32ca41db8c3c818f009418783010c520aac2d182090ab60c240638b25167a0a641d5819f166639841678b21056e272a063c025061e0c0431482ab0ab60edc1d78c1918fe00ac234912101f21c6c73086010f5a2fca04ac0d30b46009402b82090ab60c0418780950556273c06382990e6d031e2c08b4c812b034c2d1802500ae082434d855b13f60c3c18480530cee0b444ed834d0c52025417089e8812b1a6c4fd869913f2034c02983010dc227dc04a81330d4626bc2e08cf2812b14143dc87c31e9e1d9435f860b0a39015e06985a300a60094189830106120c3c2ad8205018e07941418057135e19dc15589cf0e5609cc04a880c850700e4184830f018e0b3c01285a3040a156c26e84e3050619dc1c2922909250e16012830f06020aac01c81e506120b3c2d182050ab61a7c34e86990d3619d42a1859706fe178c1c28401035226ac343872a870b139c26a90dc8507168c34784e309ba125401c81e50b46009434f83010d320c3c895900305520e4487f8561035210042be8283070a3f9a2b0c69b135a26ec4da89ab0ca6061202bc69b13f60c2418782cf13b61374271849500ae27d2063c0250b46081406344698532330a226c299191d104e15d8be481f30c3c18482d1187a03e4663419f96a200945928309061e2ca416880f983aa1582069c0f900a61c7c34480530ad2034a0a7c025029d034e34e869f0e06034c2a785b2829f079c0f98b2481a71a7434f870321be19f434c87310d061374271862b0aae12442ca81e50e4e034c39584131956274a069c1e506260c242ca826709c61374248869d0d3e1c0c34d814f01a61e8c89681a903e626ec4d489b50bde1132069c59506260c24133814f0d3a1a7c381869b101a11a40cf80d28e07472c3814737964a052c60c4731804a0c04187872d8d060aaa395c025181e0a64636429b804a1cac614829b17711cae14c900a8e4f15942f141a9804a06a46078b690452319238fc71f01f11c862ca81ff18dd1c7e06f80e50ad2139c1898301004a08e434f84d50d32178c205873e8e0716ac8694185804a30ac14b8bd881f3014c0128301061e1cac39382050e5a03e415480df179e009460e8c6103ce0c4c273830109ba135434c869b09c62dd411c8fa50446270c5138a29115a1c840a4813b02061e9c65c8bf70a5e1cc45128cdd0a0a146c3c08f511cca158c3a940f98e5a1cac0128c1d18c2079c0128c1d01b2037c0728ba316ea328407c802f044633440c2871f0e0647841f68dea8e4f009460e8c6103ce0c04187872d1d3e1c9a396c025183a0a6414b8cd922562f3a395c025183a31840f38301061e083439582ab19b20a64393cc61004a30740f289ab044a088c393472b96821a143cc472796ea1eac66846878c1a184c5068ce08cf700940f581df181518960128c0e8b1b28741da83b7193915f66308c59074e3152241c1eb03a631021c2c283044a0e1465e439189aa138c88542839b9632920d4c025050606a46104283844a088c5bc41e5804a0c4c18082390f5633ca0d5c0df047106a61138b62829f2d243048b4481a7009418983010476138c26e849118d22d24660844d01a60eb452240e981d217c42f68a8081d32c242f78a7a81a70094612822519c1031e01c906080a7031c5aa80e919be014c0698c991cc2053a069c025185a157c0f6802b075e41340a58793199a3ec41414053804a30b40748cdf0abe034c02980c716aa07b467f857d035241b464c83af209a04fc0a28791180e2f7480080ef221a20520d4c0e919fe1a2c66f8025185a031c5aa8c5103ca1c9c7d88e6d22562f72074c0c716aa2d6c074868119fd03a60698053004a30b40638b5503da00ac34f830f09c61a1c67e91210e3618040f28c5102f6165484e81cc81a703a40d480e902f61a7c34e80d3018e2d540d5814e85070e440c541ab8afe0094616855f018e2d541d7805303da41340a2879117ba400407791fd102903a615a8025185a031c5aa81ed00560c241878c5105a20b3c730828280a7009461680c716aa07b40158309061e014c15a80e903563144167806d050732647d487271f6244840a58cfd199a19e41c8903b19bd06ae0298025185a031c5aa81ed0d3e1a740dc806f038a3264813856919be0ebc48040e986120c3c168806b05a5014e0638b5500a601ac0a7405380361a7c273831509ba13540748cff0506326402986250ad206aa141cc510b1a03a467f8025185a031c5aa81ed00561a7434d814b199a19ec67e91210e3618041418fe9180e01942418bb10cea09442cb8cf881d331440238025185a031c5aa81ed005640a4393872d1f621d6c8908cfd0e5601b40748c988e57031c5aa814f827e301a074cb551f3a420c66640c7804a30b418984dd06120c3c2718c7503ce031c02e806100c6017c5d8826518a2326460382cf048e0adc4588cff093611cc53440c786120c3c06380e90e6e1cac340814f05a11cde0128c2d05321a1c67e472b81d2031c0128301061e1a1c15587af0d0233fc34f830f09c607fc84e91e918a10e460128c2d053219ec67e40e999be31d40748617196906a68368c9881d3184c5068cf0818f031c628906d02f61a7c34e84dd09c606a407484910b3e398c2ab81ff035715cc34940e9999a) (ReplayFast.packedGroup 6 0x15bc2aa454da42e39cc0f781f91a41138e197830f004a0aac32284e289cf08146ce880a89c70d4c197836502e205b4271830f004a0aac34f83130d321a14341867709ce33cc075823889cf0c3c01282a901f60aac34f83130d32400c27381a920b6422c06f80d5022e447c10680191f79139e3148699110a139c5f38a5b09522952273cc5d1972184c65e44e3861e00945fa44d58cd246b2265c28722d112762cc8435073909be13786ca8937007400c91d088d31294311445381263d9a226c3211eb60d7a05cc34109fa044405c4427a1fa114a208c2130821104e1098f93082309947b78efb047110063888f512185075e27e91730f1e0a0c8db404d8e223d4437c8f630d4d00ae01581d7009a1d3c87d4231846208d418b439189da14cc26c91d908c90e262c88a20870b448430f871b216a195a184c50f0bfd0aee15d82b71d1d0b5e70882b91c010b062a582870a9a150c5a542858b961d443e087c30e661bcc1158c230df10a0e19f9125184e3e242ea855684df165c7f68f888483198c35e41e58b1e438a0d6c069073506862da85990aad067e2868d94831700fc5b58383031315cc35a41878b6e061604583ea81f30cbc60140d3873a152c1f540c98a22198436340c7818e36dc2078eec818f10342088db28143018c724405d806e068202bc2b90825014e0128c2b053233ea023c45d1f8d00be01780470cfe014a023c05700ba034c02380a1018e03642ba8ceb01920ed421340c9804a168c102830f061206b2063cc39076a036459440a181ba015e02e80d3008e156c017849d0b46014c012831306120c3c33f868505a2081413280570142009418783010556031c4e582e713b10286189830904ca009418783010556127434d8c0b1862312c5c882990a5e27344eb89bd13aa0d24125913480af0c4c1848265004a168c102830f06020aac168855b0dc202840648c0b18960a644ea842b00ad0326012830f06020aac063c025057231c46158cfb175a0a6412389bc81430094187830105561a6434d89cb13ca279c4f1872b064e184c04a405d808e034c2d18025040a034c023855b005e014c050869b01a6011c2ad89fb0d3227e4017849d00a600941808309061e141428d877f0f023d3c7a8805d0ca20b444ed86e513ea1a1425a82ab018d017634d80d3008e156c4fd8505005e127428d877f1e9e017418983091ffa1ae413789c080bb1a6c06980470ab6168c012805d041227ec34c89f9005e127402983130602035411c89af03520cac2e08095014314bc4fb40958a0a1bb202ec0d3008e156c01785a300a60094180830f00ba081485182a9139e1a1414d404781a6168c0128047041a32fc04a8900808f034c02380e51d4218346bb4047808e032204ac053005e14bc012830f060200bc0298685055619fc050906d0d3e0c4c26e869909c6037c11c80950536244c0d4856f0bc5032634f869b13890286023805301a600bc83685a3004a32fc1068575201e14ac012830f06021a14155867f09ba138c02b80950535015e34d89bd13ae1df44ea4047808e015c1278ad6812b11747e384c501de126a02bc04701a641b42d18313061209ac06c8cbf01ba15d4480404781a6168c0128313061208348e9869d0d3e05ec0db85570d363dda018c03906f900be01780d3004a07bc0fa8c0e805f015c836802f012a015c0bd80d30b46009434f84e70d3a137426a84e30062304c2bf80a1019203e42cf855720d2156414d904d0f224004691838f17c2011c1668f9681f30094347912b02922ee2064c057005e00c427184e7004a137426a8c130142034c04a85a306020c3c064865109222a8c6d4868e8193015c017803109c6139c01284dd09aa304c05080d30afe0d9c04a817b034a1a7c34e83010d321a6c1878c2b0b3e155c83485590ade0aac8268389184220f45528aa715461e4428584930cd204840e78a8916360d3450d82c10b8a0a1437340a1804a119c235846d18562b045f0403181a6015c04a817b004a1a7c34e830109ba1a6c18784e30abe02842b9912b0aae0aa42bc859f0b4e12443c98fb10192273c5538aa3031606ec0188a890ca62f62064c0d30abe015c04a869d0d3e05ec05085730aae15e42d3879120021e4c7d886992256138c26e859f092218a4017869b030a0324844846b000227d45808aff07121dec0db921914ee1ee47a787a081930a5c5e140a181a6015c0bd85a30d3e1a74050856f0aae167c34740a181a6157c02b802f012a168c0508c8719ca15fc82682990f261e447d890010d1e062c691800117f60e3c2338ac08143009418783010556034c2af8057005e0254064844d053615fc82680430f261e447d890010312348c05040db81de41f2050c17b05322dfc600806b01de028401140c9804a0c3c18082ab012a03246798a1a8193025434c85cb154900be04a80d3004a139c26e84d509c630642af81ef019231fc82687931f6239b45e5912b198611a48908187005e132c3d58ddf197903268368056818f273c8b289f2812b034c02b809520da168c63f80db05ae184c62e4095876e0eac1d8906d166631e45068b5f190d015e06985a300a60094189831506020c3c2ad8057041202542c680f9018e07945928b4d0ae644ac0648c1505522c745a28b170482067a0f2c0250626139c18a830109ba135418784e3076e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfc2ef90a680af015c6df82471d5103ae19880ea89071a6488d442186b60c5a208c33d1cf103ae2a9854902fa05e411c80eb23bd0cce18f8bae86031c443c0846885af13bc2198532859f1b5c13642bb85560fbc15442b78e222902159c50d096214ca142c5050d7d053e254851a803f13f45de401ba396014c0bd817d0036053c06c826504d20d6c877401b961a0acc341867d2396006c01080d9003e04b458682b30cfa16c434191cb01ca03642a9854f02f605f40bf81790a6a0b448f683590b4e17ec14282b710de108c43442b78856108443e428582f206bc75f8ec10532180200fc05302f600540be801b02fe05e400f82d5052e214441082bb23a20aac8f687dd0676099442b8833041e0a12159cb0d0b62472c029817b02fa05e406c82b70566053c132853523da0aea159cb0d239616c415b80d901ca014c2a9854902f60054010817f02f20acc2f185e50f1e13e43588cc905f20c6415d811505a2198c33480511bb618aa159cb0d239616c415b805302f20acc34082d706020aec3e482ae85770b3c15d4301961a1a040bd8015004205fc0bc82d105aa0be48f683590cfe1abc2d38411226205cc195811b178e18ac35e8ddb1c9d0b5e0bd817f02f2208c18082e705a247b440f42b3961a472c2d882b701ca037c029868d05ae0acc41242d78d1a2c342d891cb0a92005439f838109e6102c26d8edb0d5a0b5c27182e10b96219a16bc6ad0ca22c342d88f3d22620acc2ba42b78a92005433c82b705ae19141c0430190460b8441042d780a6169c0b942b781b2037c029817b02fa006c010817f02de0adc17c833904ca0b440a7812d052e0aee41c82e710a10ade15b82d705761f9216bc015004235fa15dc0530aa615242f18b190d7a171437042b780a6154c2a4863f0bc62c643f287f30d7a09f476d414f829e207413e8834829f09cc13b882280a7014c17c814f02da0ada14bc2bb05ad053e02982f9029e05fc0bc835110420aac1a9883306aa216c2a9854f0a9218fc14b42db82f605e491c8e56852f17ec27185e3231d08a619585cb08562fe20a7c0530fd20d4416e87ec81b736846d782bf1b11015e2f58e95049609246d340538666169c11483010d321a6c2a9854906ca178c0298297161a139c40c881b102e14142e58b830e79014e2a985490d32178c017817b002a05fc341867d0b620b4416d81a90906053c40788110536014c06d805689071a64395856118c9053e06f814e85b7207c40582db10410cce114830102fe05e4199872d06c90cce5868229052e0c0434c817f02f220640b682ab05520fbc3ec429782f605e414b8c61181e0764618429782f605e433d8483183908a60be817f04520cd418b84d7000617048b54229852e1a1c11483328d8f1afc303851c866720c419987db065e207c2d3882f20fe1e047a0882889cf05ec0bc84e684530a5c11486868d7b172c2e688788d0f05f400d817f02460c5a114c363052e1a1c06f822889c7172c42b422982f208a46b88d75045305e411482271cad0a5e14b832f2396138c3f1429786ca05f40bf8363052e0c5a343c0030d0e3dc2352ce3f03be39ba343c32f0d0e138e17484e305c620e2343c6870fc60ccc19783190aa615241b18b0d0d7a18a42d385b10bc61b8435287e10d8e1f7a352c80520de1a92373d06f1ced1af658687d50aa615242d385b10bc61af4370c849107e1b1e072842b1e2d1af600a802102f2045435cc1011bd20a646ea468782f605e410187e28c031804427467f80360084097462b9076213c7a2884289c705ec00d802102fe0d44271817b02fe2e2a300c5ed1085171617387f28b4f1fa417381710fe5163621785328b0309fc7a2457d8c7a374a167c2dd05c220ea15bc2dd0afa1fa214bc0150042054c2be81150b021fa4010801b059e04b40bd81790b1a0a5c5ef82b7181116365dd82b717651606010801b059e04b400a81530afa045418381790fba20e40808bb717660b9c14c814310a22f545e4868506c90b3e183817b003600840bf82ce8afb0054010817f02f20aac1548645022d15d6438887310ba1c5c43645618b96212a167c2cf09c74634168441190960b9c433440385f20b3a186c41f082d0a7e0d98fc881fb05540ab80230806468a062c353065e0d9410980fd053e0c3417f82a9055a0634062868319ea2cac0b880b501aa038c132806b0abe10444fe841f14051046481841d12090a7e14f80b50822138c21184291301138e10984e3053e0d4c1978f7117da03f406f80d501c6457c132806b0abf157c68b81451b85157e09d813f1a1113a6135881304c910461a9832f06ca1b7c1a984e31eba1e941978365082213a437085548ab317241f1841f0dd115564af82e31215104614f80b501fa0a7c11b82af0ada0d4c2f080d5078d0a7e27187a506a63d74109832f1ece08e40ca829f183e03347de429f865e084c1a98b71053e033c208429fa06a019c73e40fd8426138c197835301fa2e8417f831681fb02d41a982130aaa3d1c19784e3053e0c5c0628cf5031a477c78d803b17da05841b280d501c6099408b806b1f0e137c45e8fb307be43a433e855901fa157c62d81f31675157e0a1855b82962c7a07ec55b01fa2cea2adc55b02962d3a2adc46b1211156663e814317d1155601d84e306a62fb410984e5065e17042da800316e2) (ReplayFast.packedGroup 6 0x14fc17884ad10be0db429c88608a7f2054282800506d60da434b81511ace12cc38c853d82923cfa29cc41d10c513363228ba88013040c00444b3800a20540a8836b06d21a5c28284cc8933199432d8020889f03ec2be4335866a1b54358442588862e4a002c6bf000a200a1f8c33d1ac1001600287d680ef108c03b42f1895221920c5c18b0da2032413685b506b62e920c5c6d122e5053625484a51102139c43f4127894a200203bcf410ece2062005c5030ff9001600284a510020014254816d0fea1ffc73d87ec800b12643eb880b102a00140b6800b0fea0dac282851b0f021db422786290f7a03ec3f982e10fd61f943f7400b8fea0dac1b486970a0a359c178851b0f023d4435382f50af614fc29e853905ce0b8485b862e800b126440087d702da201c40588150a0a1f5c24c818b01f61bc4002800b0f7a0fb43b4842b1035002e00584b30a3e1dfc7a782e7209e2112005c51f01f61e043b680090efe3d3c827887a80130dac228400581f614141b480050012145c3c0876107e217040ba871a800b03ec282800500131ef443b84b305ce2102002c4250a0a14fc0058009000a14f428d8b110f060b84175870d0cae1ec437e870b00ee049c0a646f19016205428288630bda1bc20c5c7d706822f1c3eb857d03151ef61b587bd0a3512ce25990170f562d92259c4fd087a192c08984b308c9206e43a887b06da21aa405c4991012202c40084e70fe9202e35f880310021ff440d83591015206e28186610a221b3c2f586f188461bc240cc36706d2140c20a46f186ce0da43788414893312643eb476988461da224cc499103205b409287ff0fea1fbc17387050fd5206640a850106ce0dac23a86ef0f06146a2abc4f50aad14661a0856083170d0427e818b003e010c0ba83830ade1c6a24cc8150a322064284844b08ce1afc1b3881b098a31ec24c881d1671206e28c88190a120d9c40d881d8a360dac1b3877f0f021dc43b684750272114240dc81b18f60f64597481b877e0f0c59c449980c647e424c48198a121a5c1b583691acd205e35f8803083a1ff228cc7d70a32201c40486bf06d60d9c40185010fe6188c3f5877f0ee211d40908125172a1fba28cc815101214041b586d10f1e18a4227876d0f02146421187fc902b1afc401481187ca008239bc50d0e6d203e01784ea878b1b741e247698a160d9c1b48768901b0e641cd8543001e0dfa402c13b1e7d16762ce90528fe70dac69847e58672456a3edc69706d60da428587da8fc709dc190841f10091afe3f286bf0fe6201a35fc7e5101a20241a4816f0fae05443f186be901b1f94120880b85c21fba402c5f10f6d1fce28987ed85ce1faa3f4c7ff06d6123e081848f1b251f960b887f48fc7142c3fe47e1886a1b4a3efc5c10e351f7636e85328ed3413c2f687688b1b13bc2c647db9e6e44723ecc5c91ced1afe34a836b06d213343a091510dea1f448ed86090d7d1f5628786d70a651ebe1979020826b0cec31f8134857f1674050402b857e00aa3d3c16122c2046a3d1c179223d1a964f586a483c3357c0f08ea48f330cb45fc47918ba60082316c4a922ca18b43e184c70eca053a3a3c1d520511c0e1ff91c484df0d5419a84f904dd1b1e6a081e11d211ace10c80908c930524682463380823daa300c74d0eca1d1c7a783490a0a1b1c22645e58dae3b2a2e2c5c90899005600a86328827005420945a7802a1c0a137c01504dd155e00a85c4834300540d04283802a0a0a0ebc01503ad0b0600a82c08aa7005478d40ab802a02aa057c015015d0bde00a82f68a9f00543244549802a46e223bc0151789032e00a80ca85b70054300417f802a2d820bec015186d05ee00a847682f30054593411f802a3e52075c01522bd014e00a9068809300543594023802a047a010c0150aad006e01180158f2201240bd817f002a0b4416d80530dbe03aa00ac17b003605e46ce80490d060be48f685a70f320b6c1ac817302fa05e420885a702f6006c6ce80490d0607442a9854f0a92005401085b30dc61c6c2f28bc706da046a3ccc36100911e460bd801b02f2367433e8049803605ec0bc804903b6079c722477b83b6079c68f42db80360bac171885080930b6c00dc01b0f2205cc3f1817b02f201243bd401b8fc6006c0be817908211e4e28683a08f23169c3f1817d00363d9c0bd817900911dee0be817921b6014a3a9c5cb08463d4a3a7c30709be1b3239bc43d09621252319c63309ee3e546e947339f0e47fa35ac4f90d691cc60ca8c1e8e5b082c01b82048e570b1c16183168cff01bc33f47278cba0a3c169471f8c522f4a38dc34123d51c5e119822f05891c0e0aa915f05fd0c061808a408de70d5c34e869b1f261a7c10982650ddb3ddc80d441386ae084c13281bf0d320cfc209915f02aa426a209c33f0d320d5c10982ff1f9e104a370c31f0db51b2e28886610da20d6c36546bd81622d92357c0bd0cde177c71e914b047908c601282308d0f0c0c5a9467f804a41ca159c4ed056515f627a857c833f12c40cf449b8026126a33dc3511f91191e27c864686270c1418943fb804a439a120c6d70481061e1fd818680bb15ac02e45bf8bae16fa15ec697057918ae19e919a8c030d5c7f2431386262e6a2e2c33506aa09ba2bac28f0c4d09be36a826f1a7d1586368808489cf0d5436c826c89c7)) (q (ReplayFast.packedGroup 6 0x14743bf8f4f12e61e844b4412b825609b44988881130e0c8417785031301220637f831985c2255a136c12b04da0c6449d832110ff2d74281893286331bfc170892a84db04ac136831890fb147428f85030952262a2e2c2e112c10c6618c834704ee171443e89250f161bd4374431984ee0d1c28885c510fa1e2c37a82eb05ce0b841af890d129e258418c828715fa06345058c3f03762184437487d9e82264243dc2770b8909b6095826d0dfe1dcc2818c490f161bd4374882b85c22452136c12b0dfe09b4281877385c22562136c51d0da2032413685eb05ce0bac3c2879f04ee0b8430d88fd127e17040c685c6825704ac176c87712ce25a44b8851d0f021d842e4913c81931b44064412b8dfe20aa087c15306b219c42888c3f0d360a1c6fa810f02120bb4815859b02561dca43cc88d148225022fec18d1f9206ec2fe482b92a638ec27e882b05ba250243bc50312d10cce081833290eb0c84177487385c2299a374c34704e23e32264c32d0b922d7426486e890e3040c54b445b88b61d32437cb430c86008201ec1a3008200f400f46019ea21802019c037006a0bf40194825865a2d72363c6c703e62092436c0390705180687b860090d717bc59645fd90c217f2015c58b005521a63098f1680af015c74a44178a06105a433c5b50b1e17ea432c56d0561218e6c88dab03b23682430c217174d217e1a885408faf125c2489059087a1f5a05dc2130176084c7bd81b502fe43c4054485d8aca2dca42dce8917820f7a42cc3e901211fd685587f490af078c74248558a2230fa429c13f1c3919ce33982d490a3085404847f58fea17f2427c05f00c643a2336c66d0041124e0e78492909b08fc2b885e0909716542d946a58d4a392c74381d91d892126848823e83df06bc0f781d51d31211689184908c93084c19891111f051906320814b0c91210e2a18d96908334ec0a18d12907f3af441e8f0d0c1a3c4a41ec6090c263c3a41dc1551f4d20e673a823c906b06345cb8f669067396481b849690631884546482f9bae04ec70548299bc2353409c8e1c904b076c69a4823921e1df447c482189a21fa484284908ae308fc2b88238903f15042ee481da1e2177240dc1bf0256438240ccbc10d1216545e690d8902f3964344867d0b2a3e6c24b481588521df2290c521029d202e01c83de90130a1c3348357223e0ab480f8ff2900f41647f94805887a1244036906a90070d241a28962900317745b647ff89f2153a37fc5110da23cf2002c0050dfd1ff608089288ff700e486041f982aa3e42054c1f90152006a3fcc3df0ad20e0a3fac217047d108634d821308411fce11f823d008240aa3f7c5bb22291fb6095812900351fae5cb8238861b17b418647e989a227c23b9c28705b117762ee85d7004107e63b9801a83c307e40f047e78c7e38f23f2c67705591f6e0128ca28faf13442228d7c8f7b16a42d680208f070b841738a928c5b041431640d381a613aa3b9d02b21e51dc60a88aae8ed300742228ea6816f054449940a7814e02da3b3c151128d1d4e11c823d0aca38ca355c18d1ece08f43558b9682370064007811a8e83163c134470d82a6084c3d380f109051c2e1118d788dfb0cfc04246f1863a12a436d40b7816e006a364c28d0035197e3688c27050644940bf865f0d911afe36882828cb319640bf469581ee3c9a2eac5db0baa008233ac63f168d19961ab91788cb7167c33a462f8a8e3fda29dc68d0a761a4a15ec5ef041e0af43dc44ff869213fa311c51d0ee61de2300c7111e9915f6281898c83f307e480a455785c228ba2a0c69d1f9d003630f86570e861502002c0050019150600285408a7f13bc21784c30fa913fe1a38a8089eb054455544b386561d4a23ac32716b9116e3b284a90a3d113e1a2895c86d72e5c17e862902c2444c3514369895226521b3ce9d240a19ea15dc337031a0a1c15d4335869209dc7a18a4685e309dc30086f685df09dc1a38fee82a3108c2f68cc4829b0a1c8ea412788461cf203bc63f0dbe486a005c60123b500266278722800b2054002812705de202428886610ffa0bbc404881500ee17ac2f88fd90fcd0016002881502a20dac1b480091002002c40386950299002600280090fea20541b583670a02188c3bf87810ee21c4440284748017205417883350016146a19ac00500121fd43c08711089e3cfa178c0090fea1fa4002426f884a0082004c33500122054273812680132054002836b06d20024403869502a205360058d668013001440a815106d60da40a6833500120bc42ab84ff1acd002619a814d00120cd436a814d000a20540a886bf06d60d9c1b48d671996325c1df84e70989002640a826f0a3e1e043b687ff00120012137c4ff04de205c3fd433585de20220a6c7bf05de053440a42f189ea1b5419a845b19950bbe40a800506d60da434b81510a0a359c25684a909661c64520853f0ff21ffc002881509661c64177815f02ba03ec178850506d60da48d087810a3a1a5c0a887410f861efc1b6857d099a213462988408afb001440a84b30e320bbc0af834d0a0a0dac1b491a10f0214740a886970e821f0c42c8c5310a914fe002881502a20dac1b486970a0a359c254853f0fb612b440d453f902a1414002836b06d2468429cc7810e450bc640a8505000a0dac1b491a10f02147434b81511ace) (ReplayFast.packedGroup 6 0x1dc0b9430d831a20d466a82ae80ef02dc44e920f1342129428d87810e220c3403b83e3018a26b21f1c7810e2229044a840778262483c4d084a50a361e047a88711127a10a44dd89ad13a6258c09280770dbe06344828e12861b268490784a50a361e047a8917b13a5002605b851502e614141f184a50a361dfc3c08f4f1ea21b94186817d08521df43ec800912550c3628284a50a361e047a8877f1f1611c4214877d110e0c3420988850c4645ec44d4413818a104c365889a88e31414252851b0f023d443ec80090a0a129428d87811ea21f64214877d22f624ea1f1c8970a0a10a4391877d0f023d4449b87d900110bd634b83e30bda3dcc88e841508e20bd438446cb93822d5a2e1c8971482252a18dcaeb0ef228d218ac941228e25aa160cd8505a90a8603d80e682fb1b9444540c182fa0c542a940b7945627cc06080b705420b0436585c3145e0b8451691a715950b0605b89f3145603042e189f9018228ac15082c1063a246a160c505018227cc51580b70542170c160881b063612a44ed86da903739ec25145c383321fba251c2e70b850b061a48988833319a41ab815306720b041438b430946206c7ef802102520b6c79d819900360aac10c82a28fdf0b9c4a242a1816e27cc15086cb170217d42f042a1816e084c4f980b114561fbc06082a109062912150c213016214543718a45042602c419e823f0bc216d42a587b7004a054c1ab86690f4a43e418b8a0305421a2c34684bb21c5291617382eb05c22a2c7b389dc945f0d144ab4a2b8fde03044b34a1d8d320d5c109833f0aa620ec08a49f985c22b32464c2e1119127ce3f78e3a93d71b7c66447ef8182139c4c4816d018227cc4c08f410bda1e046b6871112ae27848bd87ee93c3224452089448fdf1e044f58986845b173413e822c85e70bcc51545cf8fde28741f542f3a11e28d2116c31d1ed20bcc11642ed86ae4082060c9f905da0304214851f0a3a12a428185ce81830bb406089f9016e1e047a889e117021b2c21485f50bc2105c65885031321178619e80b11ede20942f04a27a3e6244a510c2eb031a24324f0c2e112c605444ac49db85c221f613e8914904b0cf410980b10ae11ede1098410882f0b8448a862312c10bb641289db018220944a980b70efe3d3c21484170d960bb220bc973211e25a2060c9f9016e030420b89e117021c8c2f58503085221f473d86ff13220c843db827d140624722e7c5cf1315105e060882513b503064fc80b70efe1e043c2878b1f163d443cf86f5144210a465882eb0cd2030424186ff082e47cc2e6827d0692186c48784d58bd6461a20bc8f7053e289a060c669121a13548c380c1082e2642514c29f1ccd289e173891294431e047a8876113f2054c41280b7144225c4241891712d21734214913c94431de45ab8917064e05f44a04a1d8436099a088c1110216286606680cf003528362e6913c8e1b06cc04090c48907120c1a0869906ae054c05887a50e1a007a241c35702a6084c20984830e0e1b2606680cf0d91280e19e821301621c1c2088f6f0ae244142f085b521f111d63118475143127ee1ab8153067a084c0588beb0a8215c427449f9904a38ea4f0c9f10e45276e43b8722935f0c8418f889a904b05b42738825016e0d4c4ed89a7113a1b7c3df84291822266c25489ae93b70d4c4ed80098a0a0d4c00486df22f63044391877f0f023d3c3888a41127e423c4f0400980121c8c0628781056e253a4edce6911350c36060830d112500260048924882f17ac20b4825816e139c412889d0a0a10a45ae873d13820314442482589ce1a843cd8825124e141421489a90f31209627386a1018a209428289db20de2542259c5f104e612ca4fbc1f9003508b63fb8099045927d603e820690333e1472f40b793ea206405b84e7131127d640c8931103217bc1a78b1313e7108c4c049eb865e05b4143870111212066214881890ff269c3bc8926903302dc0b689eb103224ec443832d10fd27ae05b816d016e139c40c89eb0a3a27c62818505132527ae3c08f510efa274a4f4c4ad125d279e256897e93c3251c520889293b7269c86a895093af05b444e49c1865a27024e9c89d0fb2269a4e7c06b025927162cd8bcc938724343ec888293830c9c44449bd929e2df444d49a98b921734492483da3ba244240cc429016e1b7c4d488190a2a10dc2ff8f19137a20f449e49bd8efa22f24ddc89d135f2df44a84493892612424d6c9270fee22724d4c429103202dc25d86df0f7e26a42ff877d126a12a445e8f2a93531b7c3df8993127a17fc2f8899b09523caa482c275104522f649985ed127920f63be85f11325206627380b6902f206440b4717804a1c5a20bc41d082d1f6e30a883c85470a8c3ed41278a06049a3d7c3510f5d22c618e9108915b12846e248818586467a3efc2130a6919fe53c867e853f0d5c14f42c186ae0b02200c32d08010c1e252909881fb0c1c07e4553866e154a136c347069224f205bc26d1302108c05b45cf9cf60b9c4a345c385c22a2a18dc2e1158909b621480b68257108c2148ade801b170c2e7800c816f0c6c136812b016e24f218dc92d04db1df418d826d02561f7a43dc2eb121d1f7e1a389a710f6262218dc26d02561df44c4899304ee140c62485f105de1e1418d831f0f3e254444e861b0c7e1f7a136c12b232e))) (q (q (ReplayFast.packedGroup 6 0x1e143b68f510f3e05ec27e83411f5a1b442b08f890f1e0e7c31481d70b6a3f4c1548345127e451c4ad42a985ce289a0bdccb10852105c154892513520bac331827d121a135430d411382f61e047a88cb1133e044c368878f0c6218ec0bf8fd3089e47cc49042a9924a1ba441e411385ce044c7d68a230dd22982089ca570dd229fa014c12b067a00341ae8009016e09e40588113003e13f47d686d10dfa03ec014865f0d62170431482a90a02129428d87810f0a1db43cf91910852262c49a82770be2186a154c2e7129509e63a6876502f61404391411384f21404252851b0f023d443b682eb05ce044c27a85c4822732c4089427981620cf42be87230f023d4413c82a91ede17048ab899e855332c453f427984ee3f144cf4113921a044c4a741c584fa0bac47b413584fa2442089c33d022504ae006835d1c75044e0c68287061a0aa40898998801b0024006812b1f5a04d471d400d826a003405b896d0a02129428d87811ea209e209ac12b19520022095c009026a05b40e28501094a146c3c0876d02560d0436880850f1e18a418a412b838a003409a816d025509e64b88779122d04ae28084a50a361e047a88761063604ac23a8a0d1479071609a816d016e25b209ac515026a05ca006c00d038a09e417a80b701622d94577800912da140428d87811ea23eb44b889530b921a8c314845385c620d447f42f5838a38ec13cc00906aa0cdc1b286d90011071600681c512820b744a941c582da04d60048c35016e04d425285010a361e047a884290d9626f209ac16d026a05ee2be8722826b1e0438885c2801b002434d8515001a04d4062909f0f4904d6006813500ee00241ac869b066e0a1c0a98317042a05ec5ca8afd05522f340e2847682f701dc05883590d360cdc1438153062e0854602819702f6447c7e48bcd038a166c23b8bbf0d9d04d613c800d001202dc17a8009026a1294280851b0f023d444b887d911190bd646b82f5026a2bd217ac429099109c619b855c801b002405b800d02da0bd4331833d016209c436884fd0ac21afc00f8fd30236166c8d9427184e2250217ac16d12d9003600682790a02129428d87810e2221e213cc17d0011003600480b7001909c628084a50a361e047a890d512e10036006857d189205f4573400d8f021c44006817d86623242006c8d714822a62004c00d05ea002417089628013002400682f5016e09e40be827113421404252851b0f023d44143815306ae0ce47ef887f09fa0b6c8ba90191ccd09c613c82710a02129428d878b0dea114a138ca59150213fc907831d04e210a47f7417d85ea00340be4453924e1ba449e427984f205f2186c287031a0aa47ab8a0a84f301dc43d417d85ce254203bc0b1031a3d9c17e821508ee01e40dc915c801b0bd403b84a50d761e2c37a834902fa00348f984a51622194c48a400d85ea01dc25286bb0f161bd41a491f3001a0a1c17a817d00ee0c3425286bb0f023d44588865110d6114c27e82791221114e1758453053e32c44dc445399622852186c4a50d761e2c37a8b110ca60d2418691f312290c3625286bb0f161bd41a491f3094a1aec3c08711061a2e6407d8f3f11090c3628288b702a22d74527407782fa0bd405b80770a0a1dc41a491f30aad01de00682f5016e114c03b874d0eca160a03bc00d05ea0d2405b8077095247cc24d4077850e0d2440a8483162201dc32884fd04f30a7c31f8e6680ef1aec3c08f51162219441a48077053e0c347c6877904f2281a03bc0771421126e3828a5088a714143b88349102a114c24d853d23e622d224dc5050e2214e2241d1f31421114e1a48b110d7619443c087110a2e0a7c22988b5190622a2229c7f7061b0bac4da417d801a0bd405b848309361c242528b110d76194c3bf8f4f02fa0bac74d8337016224ac47e818d1f6d05f638484a51622194c35d87810e221dfc7a7869705d60c34109817d11fa0c7c229815e861b22ec4df863f06191dc63da874c8e130b844ae449b89061a6400682f5016e126c0a987a505d610a433a88228937126c25286bb0f021c443bf8f4f050e0cdc1758e9b0c7e19d45cc901f01f63cfc50e889e8b071414391449b8d32205417586750aa6271a241c2f5016e120c282849b094a2c4432984f512c1120e006828705ea0cdc05b849b094a160c058848317fa288441c45838b06129435d87811ea21c441a491350bd60a1c19b869705d6270c0c690f905523b644604697894a21aa311cf4f1d35160e28284f48937141424d84f586422d7224dc151160d120e35d87811ea22c4432883370642310c35486290b82456c24d823f0fe60c14121806b223d10760a88a1e801b0bd405b800d05ce107425286bb0f161bd41a48a27094a2c4432984f5127e10a43be8483125113d61a484a5226a17ac588865305d613d446188a121f210a43be88b889eb12941a482eb1622194c89a85eb0d761e043888f3f127e23ec214877d21f21ff220ec2e709e9003617a80b7001a129417387710d761e047a88cb0801b003420e82e71555003628291bf0a3a33142c187811ea20b9c4238ab306420b84354800d0d4d145e50887f7117d0bd600482f508e305b44b943e3999e1dfa17ac3e3016e1414214896d094a145c3bf87811e9e3e2c17a8968882706fc03c820287c705b400440778ef229fa004c5150012) (ReplayFast.packedGroup 6 0x14016800902da1c144cf82ef12420cbc44b86010f963a6c65489a085df1c144cf84b3131909562f885ef132500b6002802d03ad02de07d8638805b139c05b870504aa05b413c886b1d361df43e58f51026600b41b6873a805b0cbc01686010952225213cc0b7113a09e44f384a906da266a13cc279133613cc20089f1200d09e637d81030a421c4c263847e84ab02dc0d384a9095a26641b6897c84a70bf44834211824e3d0440c8998834f21ac4d3410f9cb2124a016c4a9123d0016004800503ae00b44cf896d0dee1d343b28f41131900b64b687e7173a2484907863b134100160eb8005005a02da07fc8850266226a016c0ff005a27c4087842313220bc44c9410f8efa0bbc19089a6805b03fc13b8347005a043c3a583330ec1043e0d3833704ee0d1c5e380fb021e0844211899113160c8437b84a90e921b6c3b6872c842309dc1a382110a0626444c5845b0ded08467f783210b89069e1a381a70e9a1d947a08991234e24720d3c6e90dee249207fc33b0c7e1f9c5ce86b50b8227c40d3899301fe194c5eb889c834f09dc1a383350e3a0c7448e40ff9326266c49384a90d9d001600281d6818712a4435409f8f7a1a3a016c5110cc20db421e84b5100a12447d58fca800b02dc391897104f222341f687f110ee25a4136873d0a3a17c448b877f0f020cdc05a82fd0e6a1c442ae88ff0df21ecc4a98275034e03ec016834b04a6095431c8211018625ac04f80ff00091c8e05b8b9d12e609b43be4279867239ec05b896b178e02cc254886b12e63eb44b8872310ee043c28d87811ea209e44a982e311fd1d86449889b0a06108c43a474b912a194c4c5473b884610ac4bb472d898e1142391c91712e212cc4b4436b84ee09cc48b426d884625a20ebc92904da32a449e850503ae1c1449d832f02da221c290893509e60dac7a0893286d7141429089350f021574200893705ea24aa13cc18d06d63d9a136ce3b00121c8c5eb872d125a24ec49e8935064209b400584a904f20252396cbd70fce24b449e8935122209b409a86f18a0a1bc2391c00906722f1c0848b9d17b6054c496893b05c224ac5ca8df515fa01ac8158911024e24ca384c3291cd51abe05a85df185e1aba382c4f913d51b960a2813f1b91066e6ce819b1d111b7e102872d23551b5668e813b1a1d1b3e21185f104e633da365c42315c917ce25685f28d7f17c45764653863e194a358c781095a146a355c42311c91a8e2348f4111cd19d67a08b048cbf200401046538a06108c177463b863a0cd231cc6451f7d18c60d983570cc619ac8d69189230e0b440bf80cd019e03d42d7872d0035186e18982668bef3f341ba8810826f004c00781368bcb01947e180068bab353c78083ab1a85170e021837e87c700441f1458380fe01ec00d45559d923c7c30b8f0489d303bc80e44e5815a2d9a0dec4e5037a160c27485e50aaa0cfc0c68365243633bc18286391ece170c2ea45e58dbe06f22e1c0df19c645720dec583189a13a4272863f170a282c41a8289016202b408b8777202e192c3558a0b01d60a2c03c85d5037a45722c1d17b0b85120e24185828b8713a4272867512de0bac485458394e209d44f744e989d225348bd82dd12bd15ee007811489d313a44b74561819a4672201c2fb080513fe05784fe8a7b113c01044e59246139429e855786a639a229ec4e5127214f436f8bef1992226427c8bd1130914f629e89a5127217bc13984e5129a1efc4cb81050bfe05b408c8dd88a9f19a40d991ad01b2080a29ecc3509cb13944b745398b56008228bc21b1efd13962728c8489ff102c1bb83e7003513d631f828702f228a2212c6390849139649184e51f5a13a6173894c845717643ff420f841e1ba43a5822a89cb263c45889a485b3434416c403d868213f48bb803c89af0c0c26ac30b051613a2264c5c904fe1132251c5ef04ee3b720c8c5af0322083224dc33f042608ec7b7835b0d362fb40cb84e50bee17d439d84d70a9d120e13f8277139111d60988e12889f0d5c0d9817922010fbe2768464809b0cb402642fd831a3d9c41a83ef05f9105e20b83988853173404c87f71df20fca20bc1ad0b3241b413443e3801e034218dc8390616219218cc153067a108218ac6d7231509c633085e4801309c400481d70632259a0ebc1d7195205aa0ebc1d704e200240b684a312cd0aa6092895684e30aa4138816b1f5a0c54154827102a605ac34d8009016e260c4b3898708d21e043c58f510dea04cc37b891b0f4a24c2154c00905520c560b6827184e214540eb817302d61b546bd42719c7602dc004898303ae2244143832f08d21e040048701130d075e05b8009130611a43c0871113c105ae004898904e2075c00480b702d60bd455b800902a22b0a17ac4a5069a194c2bd416b82d62b820ebc27103ae1294004896706920bd458891350ca217bc49882eb053e240a17ac0090fdd0aa63f7896684e3002405b82711306002423483e312ad09c68bd800904e2075c2528469130e1e047a8816d12ce0d24005915704f3182489a42718012075c4488469130e1dfc3c08f4f0e223d4437289e10ea2255c138891a83af002405b898282f71f343778c5682d70b84563412b85ba2ae2089cfd315fa27145ca4029866235ba006c47702d5002605b8279016e0024006812b0052044c28084690f02)) (q (ReplayFast.packedGroup 6 0xa5425284690efe1e043c28f8b1ea21d7c35485c11ede25a449685c100120c0434d84230be20db422c804712ca0e1c20a83b907c2168c30984eb1d9a1b141dd4519860e14641808970860f0c0428a8af1060e105c28d87811ea225c48b2896a860f002418086d1060e25b2321c3f1022227ea315ce3b06031e2461a84e7060218ac32181091446049c55546438602042431584690f023d4409989128c570c04084894e8603139c0b6862b06021a8c0b687811ea203fa180c30114821c4438c87810f8a3d040998a4a8c7f084c1988f8305fe207a315c62b02da18fc27388f08c7f2904388878109ce3d04583462b88d205b43c08f5106021e2407f45fd80be04ba028c0d900a11236059803d0fae12ec24682091b3223fa214c9690852245a2efc423128d176e17d92148b8b37cc6f881df1bf515f6438853b8202041446a43078a320d045e380fb0f1e18a44b5826d060d140605a85df067e3dba0c8c42308562bea05ec191017a063c1c144ff8bde1afa24dc69b06b60c345f6849b143217042ed84d700063d720aec56b02b9066e0e8819a89e713cc27f44f986ae4612227c547089d0c36056830c89eb075c5314005852a001226ac29f0bf902ee13180ba899f1e9c08c44cd83a2216a262c4cf104110860aa876884ab095445e4227884235cc1138c88884339c44168ec6882f14044b6436984d60704189435f8856108c56e434b8e9a1d947a08946867709f413f89aa863322c44c5413586d604d2005c27d00150bd67048eb908da3aaa179ce1f1e1211b477242ef99b61ee213cc13315e908ae1798a3e8453108c4494137826e48447ac80be842310ac21188da838709b439e4199824e2b720afc80306bd05760fe84fc829b1a6c1ad8bed066e02d40af82ff08410426084814d0d360a54002835b17da00240ae831902bf0cdc10980b5019a0c3411f857109aa006a0a6c515052a001408480c5001205cc5ac810900120a540028337042602d411f85d70ae23d9c0668515018a1f9c371815d09f619bc315814d08ee14ec26280cf1686126432f868b03861d020aec295000a042428a80c502e505360668075016611dc0678218821300240a6815f00ea03ec5eb833902a60a5400281090332105c2be87810eda3d44099815d1242245c170919105d6245431488f706ae0a1c14f8fdf0556064c0bc4199852a00140cc82111056245a108c1270ee625a2084c14d02be01d4084822b17ae25c4492899904fa0c742548211082e1b6c1a48345134e25845ca8a0f15f9084614a8005033217120afc16d029b14540b98295000a0d2c197822b05de08440af8921110a24940a6846882bf483c114899f1136269c234815f0f021334388870884230bbc143832f04560a5400282790cd2141414f82f504222e3c44289250c8a148448f42f58cd20a1c19786430ace202425a8fca85df08ac27a920f05de08a4490891505ea249a114c13304521f0c3b2814f08d226541b6897885df0bbc4cf415f8676057c19585cb012a12941b444f5845609e428284f5110a2494290891f09e60db421e84b5009a1ac448c44f58a0a084219dc7110e321e043e2814f02662662108c22b04220db431c80fb0e76147439e878111361c448fb4279845609e44d342118422194c44d421184222644290898a8457002427c822b052a001419d863f0d6a174c27a8705173a1a5c5eb86cf05c2200c48a896312b621f437846cf92a625cc357c96b069a12a489a85ed12d11a5e3828e3a8afb053c2348994854304c40864071819e01c210cc4310541033610c80cd07ce029404844d5819e135220bc5010af901c620b80708ca7049c449463b815e012a115c5430a8a08aa176c28705da009415546018b920fca038c079036a01c21a5c6d9069516961d48ee88abb13448a742db9fbe0b6a27ec26904ca163c18944c78dca1b52259c567171d123601c915288ff3b0c8098db088b700dc8a644539c3a11cc76f440197b647021ddcc6b077618243068f1c87773c943098f1e86970cbc83d430d84260cdc8f8420f997634620d3c15d133100b62dc85e2800b00b40eb8005041e0c3414380090e0a1294197846708d2069c3bf87810e023d3c1a583bb18be22721ddc28717fa0d4419781530cde30140bc8366869711a43c08f510d2e04cc493430d865e3242107c009005a075c002870519520bbc23487811ea21294197820f10d604cc4938b590c022272177c96105ea269a107c4a5034e21ac4cd848d13ad057e44d89991cbe24920aec133123d01d619c8bc6805b00140eb802d041e01d205ec5b1041901d603a80bd094a1404234878b0dea0d1c13b86f70dc2226a05ec6bd08d21e043c5876d0dea0bac19b86f705c22664486830d12c101d62528009017a11a44b8888d0f021e14246832d0e223d443af896b02ba057c35486a701f6024c2e08629166223fc1b68965085601d42d283ba817b129400484670d7a02f433780fb08d225ac19987810eda464431482ef172a481457e42ef88a6254a107c02d0a2a05cc3578008805b00140eb802d06d611a43c0878b1ea21bd48dd8917026625c2016c51502e613f4016863f22ea170419d800503ae0dac25282ef050e0aac0c08333041e21ac493433390d625ca177c1d70a020ccc17082ee8667254c17a897285df245431d8962805b1454656400583ae) (q (ReplayFast.packedGroup 6 0x10d426187d509da05c42d180cb018503fe16f8ad0819703fc08280cb0213255c16f8966820b25a416f895881ff25c416f8960819709d42e4841f0be21f8c30c896b111a48343ce40c38a7e16c406481710186243447f87e31205030e2d889ed140a030c45240c989861f82061c5b10185025636b80950171030e35082410a7e056426184350faa13b417089dd13be228c4f287d91eea364a005c4f1001502e61ad8cec812b19648c04047800a30ec4d2403d800a28ec0c18a9a803f0cf481580a704710056002896e80171b7414140098bde0412002c1090016002400a8005003e00f42828047129e14844a480950f3210ac1b68942812b17042e581111225011e00a803d003e251c2ef85ed1ada45ec49f403d802a02e200fc01501721d9c4a0400b8016222400ac03d0012005452087110f02007c1b689f10e76147200fc01f007a041c52087110f020b9c38c87c51cee17040048047000a032c08881a6803f00f4023801f0952290438887810cea0254282851d0216064204ac015018500f6023801f095a12a404a83270012002c002803d01fe141408588db0422049c0a88bf9115e0324467410b86da002207fc009001600541b688de807b025419380090016001401e850511ca1aac093815117f222cc46a80c98b82044204ac009001612a425688ed06da2372023c0050aae032200fc0470a0a007c02380950016222c1a691350bda224a04ac0470a0a007c023810b01921414004800b000a226c19380950a3617043c08f5101fe044605a8f82821745ec064c00b1c75011e023801514821c443c0851b0a06264a023c00b002a227201ec00b002a23bc31688f4803f311428d400b802a05ac084801f0192002c2568005008e00f4095811f069204448d3810a823f0db45524111800a00540b58109003e032400584ad0166033427d83f10222047c10c894282571404085836d023722c454f410b86da286a01ec36d154d002e01e811b0216011c00f81091226002c4a7403d8236042c00a816b0166001401e85c10255032600f8109019212a44a440c982da042400f810b01922a740238005023614141a48b11226a1b6c32885eb05c20cec8c38a17234e2a4208dc01f021202e2064c109021600540b580b309f60014064803d06ae170408d812b808e007c08486bb0f023d448ab894e8237011c08480150f05042e00f81090172042c023831d0692141413e86da821700540b580050a02011c00f8109083902e600a8950808f04240b68941003f0b9c0b6801f064e042c282801502d602e4256804702360db40cc8a32823700540b580b3000a033427d83f1007a044408f85c104320d7c5fc4047803e18b4193810b0a0a011c3658bf88173042c00f83270d42141400a816b000a146c04a877f0f0217047a78f510d4e18a402380b306da0d7c05c811b007a1cf4115411b8a2a005437184fb0c8644c413c8a388173007c0858505002a05ac27d80052426070c3218916808f170400f862d002a05ac00285cb016628dc01ec33d1edd007e05c801f008e25c400a816b0166042c08480050682140401e812b06da0d7c25a8feb0b820ffc0d7895312d2245c4b2834d0e3a12b438540b9803e042c3578952803f011c00a816b000a046c4b880b3019a0d0405c8647003e18f47f5811f0ba605e46cf802112da12d43f6839721b1046e0028357008e00540b584fb021203244b8896d007a153c08d404785ba254c023801502d613ec0848005019a02cc3218971007a007c08f841302370ba447f404792d6119c084801502d60014023862912e21c6c1a085d90ba62f1c1748179023623fc82191888217005423840c98f6e0094064409f8982027a082c5ed14d9011e082804681873d045874005802a002400281d7127a1414061888714821c443c0814f0a3624d41b689e8818700140eb816d05ce24b2002c0050012042c061813306da09b2099c13302160d3c00a8255050a2c4c3e582b7045104ce085800502da04cc4a082f1031509b64a185f3128d062e0b6800502662504061810b0a0a00244a78335063a439448941338186042c173816d001225a43d0826d0fa21d9428f84ad06da2592061c10b000a04cc061818b1482188c38740c381862252099c10b000a04cc0c5c0c3129104ce0b68015026612a4173833282670b9c4b5410b800a002400a895113e204cc4cd810b113a2904388836d0f02279c28d410b802a00144a8816d021504ce002801512a2053c3c0871114820b9c238889c82170b9c4b940158212042c00a813305d60b8447d8631127d04ce00a8301128102ee1ad869b09f602ec064410b802a075c08580050266253c1a586f6826700540eb810b000a09dc00483471916244c2ef8947063a140c7f7410b802a0c04002894081973d0457240158c560b9c00a40bb86b613ec059833d07e21c1c3db82131ede044488282650176458a064c33d07e2084c41d84ce808f48ac21d849f084d005600480470192198428881530d3610f47dd84b509220f941f38805002a047c2cc91cd178d032618080c90c5a25aa064c30112e2011c3308511001213ec14a83010da20d0437f80c90316032c7c48c8b0b36163c24640478a320c04023810b1472049c573410b860211a43c08f510266245a023c519060e0c0420b896d060200240598327067a13ec1f8810b02a6) (ReplayFast.packedGroup 6 0xd404f801301fa05dc04c821903660ba40d4421982e206f401a835702da067413280d904320a3e39482028433179c0d48e891b02141469941a984da0a54108879b03ad067612e824282ef027c00980af009603f401a83570a8205dc1328535038206a40ce8545053506a629a816d006a00e40b881bd01ce10c40cd854d0db23c520cdc26d052a08448da82f082ef027c00980fd02e206f40b6803501ba03641318729040640fc279811906e20de486f864f0336173410886b907c103f60b881bd042603ac7b785710222115204fc35702da00d407e830b051e0a3408a801b1432033413286870a6a07040bb809f01d6192204fc171037a026410c80df010606a404883e9013d08662f385050bd506a60de81a8813f0ccc4428107013e0c020d4c2e904da08443cd82e903ad05de0b881bd0d063e3c0bb823b0352037c04883e9053502661a0835f0132086214dc6d90bf106a62a685eb04da0a542e881d681fb03f40b881bd06ae05b401a82d105a606cc131825d0bd20c5c2a080250de60f8414d86290d0606a406f854d0422040427241a98c5205dc0d48333110a41d41af403586ae0cbc143816d1af605c40de82db01f610ac33d8e9d053e06fc1b3825d05da18a48a5868309ca153406f803500963fcc7ef85410c9a406a1b3c42b0cf606fc16d83671d3a0a1c19783570ac21fb482d8041009617c2215c1711af603142be82cd08560c9a176c1bf050e0aac41382ec8afb0b6c6bd8287065e0d5c66b80ef0afa19a433b8323055609942de857702f115f614382db1ff614ee334904285b70cbc6bd82870fca0cbc14382ad1ca60d5c33d81bf23620b6a272c26d17ce0842215c42b050e3a740b8816d065e0ffc2e5841901f61f92215c1710c8d0b661ab82d8869f20bc0a481431b810d262be853b118906261bd91c5031100062c58000868f0d1c0a1814b1a210d1e6fc813f1a490d161a28e17027e35121a2c143029634520c7c34505ba10aa0a7c14f031e0d3c0ac414f86920d1c0a7449f820e0b7424f42bd8b960af4354431b8bb21e42099c6e30a3217fc0994195866e13940ca831b047112362b78454869b17241eb418385ce0b842464099869a02640c146a785d20d12351c3b905d609b204cc09909fd1a8628684b902091a7619b828b0c6a0aaa34bc1491a4919d62dd840a8cbf19641d38d5283e306bc0f891931a5919662ea85a507620e946a345a5876a0ecc2d2465795fa1b8a329c18f05c212922eac5d51e020edc1d68ee08c8f06f40b5464388d611b4716462d95e64182154c2a913050426084878689ff17245ff87d88013002427f8a728c570854051809107d2213224ec4ed0a1e09c433087d5100a12740cf462381f61062042c6dd0109187e3228f548c3309dc2f9c2e709e909be137827f04f60c1a264c5f3060e09dc26441339dba17cc264813309460c1a2f9c27304fa063a284d08f0855066676d91a91da506460c882e1033113f60ff84fc887309d4139829485df45241778ead076e3aba177c3ad075e3b12090c2ef0ea10136026812102f706f419941218a262492026c04d110a05bc193404d90560c844908509066a244402688f70b022472026c3270a120a1c38686eb053e24640908651094e459c0bd87cb0f9a247c37784bf09da10e4026417b8a1205ec8b345f186a60cbc14382db055515b62b682aa8b9b0a542e685cb03ae1ad413645ef8a863f722f5c5eb1b8e051468d45eb827e04ec686420f841e052c0a48d00895726a448d85cb130d11a623484ab082d04460de816d022205ac1ff85c1018a1b9c1f045df8d1e367c2d785388ba7066416e81828b4702d417e426f84f209f414a4193832609ba2abc337062e2dec39880ad070914862e484188a3f1f6c41f860f0c2e3cba28ec16b07fe1f641f8451b9c820774693438585f6329a05dc14d01750ae61ed87ba80030ae430f83850cae00043d8872f0e8d00160028baa8a33001453e4483800a120a0dec0050379145600290108a0b00145244503800a3132280c0051b35133e0028ad48993001450944c1800a24e225ac005150510b6002842c895f001458144ad800a23ca254c005095d12960028a6a893f0014466448d800a2a3a238c005159111a60028abe8857001455d4427800a2b62211c00515b510760028996882f00145694415800a2672209c00512f50ffe002889887e300144c243e7800a257a1f0c00512990ee60028af6872f0014571435f800a28921a6c00515510d2e0028ab0868b001454d4341800a2ad219dc00514610cce0028a5a864f0014491431d800a2932183c00514750c060028a5285e300144ea42b7800a272214ac005136d0a16002890a850700144f14279800a27ba136c005141108ae00288d8845300144714219800a231a108c0051155075e00289fc8387001458541a7800a23a20ccc005159d06460028ae8831f0014538418b800a263a0c1c005155905ae00289a282b3001457c4151800a26920a7c005150904ce0028a5c82571c34095814f026621741bf4133826606cc105414fa1f204ac0c7823d036611542b289f4826703643ef412b81aa1f7a093c21322323dba08fc0910b05042e2b28454820b13c43ee40c98d3a1a7c01040c382de032412085b10b5a025429f8171018623e4495893b126224b4065c3450991030e29f82410192))))) (q (q (q (ReplayFast.packedGroup 6 0x2072046c289054645f2043c025008a29e483682a501e2451411883f70aee19fc0138087023a39641df85a106f23f5404682c3031a138c11a85dd0a82217c221835909d60d7c3718830858700940228a7920da45141fb84891cb20efc2d080a10e521ebc88f83590586109418d42c3841e045c0b78132854b16846b542318aee41b40789145010e04741de83bf0b4235ac72c85a101aa157460b840b092a0f94336411d9cb20efc2d08d6b0cd21fa2043ce590b42021c0948d6a810f011453c80f11cb20b1c08e82c3039e4514012906d077a0efc037867f0036023439580870e520a943474177890e122c1264087810e19bc1188331220e13bc0b9411d808a15dc01280ef05ee023439582a3023a068a078c025008a29e483683bf0cfe05dc1ef846301e20fa417b40f187be011453c906d077a0efc2bb85a101420fcc131825f04b60a8c0d18a1901e208c4199838706cd0fce0378025008a29e40bb83df08c641b41df867f01a20fa62d0806f0742023c244868e87bf41b41df85a10142083c01280450b42028483683bf06da05dc1de867f0c820fa41ef837887d329e4037801b0646023c21e90a487bf29e42d0806f1432098c1d080f70916108427585b70a3d05de012804514f241b41df85a1014213b427b846102ee286412f825b041e03d40b9831706620cbc39441778b42028483683bf08c213b422f84f709a2083c72c804514f216842bb8881058e073c0b98627175200840bb81a2858f097c1638e58878b20fc30586111da90d7e2d0806f0f250cfe03e80790035062650c8268810b06f419f8085037a0d7c21a843303520cfc0c443b980260064041439781d61ada1c3c6150c1e38c40a18f2486cf21040a5813f1c150cce199814b10a5051e4148367027a051c68b4379803a00640684341815a0de2107c341041d0de67db83e286cf37846e181411a110d7e0de86dd0dfa0f140d4833f1f12450c613920b16d621b46738011001e4554073434d9c1638743078e26868304ec0a1813f1a150cce6a681431a2d0cae270844510a2006a089c33706b23f4c33184d502250c361c3804883f707ec11e42798c6a12ca0c7c3df031d08661868278831f086402441838306063a186c2e10505003619c800c860f0d841b18316853f12c424e4049853e01244b2429f82e2104a11dc7ed2331046e21e90bc8093046c024897e823708ec2094049853e25d408d841312ee413c3e58f510fb201244be429f853e046c18f89770a16160419a8919120224bc05a82e704263d9c4a1429f916225da08dc29f082501261ae82e70092144c5508a95053e144c6c9870f1e9e413c54f40498a264564024897f060e286c08d8a94860f0b9c4b2430189a24892176c2e905c62a1a16dc2db05d61a9a16dc27905ce0bc214fc16f111d012611d824112aa012428982dd152908ee170824112a908ae30b8f3284530dfc640837c834f1e342b980531fa20f941bf419783a21e5c41b414d831613043d0815082130cbc72940ff831a1a72065c69b061a0d6c0a6849b17da28647c985f50bc203fc44d814d09360d6c186869b17da28647c985f50bc2084c19b862b053e027c0d3817101fe032c46488d08197053424d835b061a1a6c5f68a191f2617d42f0821304ca0cdc315829f036a027c0d3817101fe032c0938093111a18043a28cb08197238446988a511d6032c46540ff834e0c3434d835b17da286410982650936053419b862b053e027c0da8109032e069c0b8830d0d360d6c5f68a190426099424d814d066e18ac14f809f036a08a44b880ff140908a6186869b06b62fb450c849b029a0cdc7c9834d024d065e0d3830d0d360d6c5f68a190426126c0a683371f26049c0498229032e306a084c171021108a60d38171061a1a6c1ad8bed1432084c132849b029a0cdc315829f013e06d44b8822913fe0b7c56542298936069c0b8897106b60c3434d8bed1432053419b8f93024e024c8f187150ec6126c0d3835b04260c3434d8bed1432053419b8f93024e024c1f981978b8208ec0cb8094834f0c3434d835b17da286410982650936053419b862b053e027c0da8f93024e024c0d380c5031608a41dc842705be09b2114c4ff03ae0e5c16f8470834f0c3434d835b17da286424d814d066e3e4c09380930bea17840d38229095a17241f987630f8232c4062822a853f169c2ab429b86420cac183419d86b605fc30d41938672054c14383591bea19c442a824305a6166c0ce85bd00d6072c4378193055508662ea86590b4a197c6a242119f460e72092c12512b100d60b880348387099428b8268838303245bb41778662301204cc17706bd00d601a809907c20ba4142409982da191c0de8035036602641ff81c107c1026604c83530662084c4538f7d01aa165c7c185710c7e11520dfcecf0c0e3b420d4c4f10379026601a817107c205c40de809909f2461c0d481bf230e08440e0ca410e321f143a88326837f05c40de81c1037e00d41ab903504260cc42d380dd01b2035431f86491ede08e42e0802500820404395855f0832070c20f84ae835305c404c918702da06a2108c2e904d906a6174821081330d5c04c836502e20bec16881b3050a00d40b882e907c105de2e583408133067404f8363013103f607e921d13fd03f62e585c91361027e1ab9126813305c40de819d02da) (ReplayFast.packedGroup 6 0xb4c24f82dd084d0b4e20b82dd0695092e0c7853104960b4c15282a71e4508ae30a822a85a7352c7738ef70a5a098c77742c785f2433a161ce1308da3ada145c2f308a611bc2358e1484f30a2c13c42b585da276416e89cc849735646af82a31a95065e7aa91e507dd059615983010a1a09348e24163810a210a09cc1391a720a94755413984e2012469b40ef803e348409c814b1c95007e09c8e4b028605246f98dcd00be3e5c09c8e4b029237340a18df301de092c1ed8e4d05de0f0c723857f05861d643ba82d3089640740b2816300be00e400f903d21161d6c3ca8743003603940d782b5050e0aac2b98175220e39442da835f1caa162429b861d18ce204c0cb42c385de03940d7824b058e103c06c8d9080ab015420782bb05850bbe2338050849704e4725824b1c8e09c416f42518a1a3eea125c2df0272392c04590251c99058618089d0827304e41e88139049639341ec8d21027e05146f98dcd08ba058425d91bc82c306bc073861116d6393a09cc24b1c9a058469082a71c8e0bbc0b0824b1c9a348412f81af054e391c3128c0d04a20fd41fe84790272373429690cc84a30584690912f04a105861258e4d01ca05840d742ef890237ca0b0c29f1c8e00e4031816101050b7e07281ae85771dac17742ad801e0e02128c1391b99092e3448e5684931454123c2510492092c1238e028493361c1248d8a84a3380470782511b11094e86b82ad01e62e4a120c41d05be09044cd841d04a60aea16fc17112d5090620e817112d61074120838e857705bc44a425384a60c6448f4253810a0e344cc82bb12b6094c3e28e651cee18a42e082df07ba241a129c7190f660b7c0498252871f0b844ad438d85ce252215dc99905760bac483438b85d60a121c3cb15064d0e0e81987d486d70fbc1afc59700a508a601c822881af13b406b431b866e08fa18bca190d650c567578e9303a63972188c43d20a21cfa177c3a308590b4e1d184a8859f0e8c1c742c987460e32163c3a320090b0e1d1838a80930ecc02442b9894e0122153c3af00910a961d6804885470eac02442a18752012214fc3a7009109c61d2804884c70edc024425f876a0122045c3b1009101be045806e84b70cdc3f54257850e3a7a000c1d5000108de0de865680a3039402842338aa2113a118c569057108be28981bc843f023c2e741cf81922dba0dfc2eb05ce0b844e541a3912e05bc20a41938ad2170a00cc0190af5061657985e8826b01247eb82ee813704d428886d70972064c2998185062a09c404d8433173e0dea0c9c13504e212e4288866109a21fa4248806d013619520c2c29f0269026e09a86d70cc2030c04d4135830a04d40c3c2e707c106162738014826b04d42738173026a139c0c98169802a059e17083e682c341b41024137a0d610f442241358a22198436b8241097204d409b84c50a6504de33086d7097204d434880c304e2163c16782f90606159c2d9868d054e191418a824102de039440390311066080a09ac4b90dae144416b86610dae12e430f869101863f5a08ec36b026a24b205fc2431f920b4417d8848815f1b740de40a78ad62e32046c3d508da11ac708408b8c86388c2398f208113381c1ea846f1d69021e277823d1966102a037ce191dd211bc77a404581de14ec0964027808a15dc012806f0b4229e483680a1077a021c0138e5901ce02341c18089045e1c5c058823301d61cac14682d323ae05cc39b83a0811302340448025008a29e483683bd010e168405080e7004e3964394808b02da1ebc10e80be8117009c3948577008a0234043802520da0e0c1de8a790b4202840738e5900de424c21e80a7003602ac04581a302e640cc27540a782520432046c025008a29e483683bd010e168405080e7004e3964037867f016602d405784090e5203c46c787af011a11141d0408d834642fa044c025008a29e483683bd010e15dc2d080a101ce009c72c83bf00de0084044808d016602d405280af080e1ca410f844709d61ebc0d1408d808a15dc1c1808d0e52435c3aa81cf05920474107408d8aee01141c1843f004a08bc38b82330aea1cac0ba820e8113168483683bd010e028407383f90309009e043804514f241b41de83bf004e1684050806f0366029c0b3808904ba09840b040898aee0114012906d077a021c05381670706009c0d985a1014201bc0738257046e135c0b48089054202aa044c3bd14f2168405080e7070606cc1df806f026e02fc0868089011a3cc40d14169877a039c53c806f030e05a405f80890ac23cc417c81a3208e3f4415641a386be05ca0b4c0ab02d2043424581f882cf1684050840901cd0586073811d008a059c107411d808a15dc01282a302c2068c08a82331075029e8368087077a168405080e7037e00942bb80450cfe29e4836811d04c209741df85a1014201bc10782a3034608cc41d80a7022906fe01280450cfe29e483680270366047418881bf046242fc2438694846341b404383bd0b42028407341bf808a19fc53c906d004e021c0d9811d04c209741de85a1014201bc0b3c02501ce3e640968317003a08cc0b3411d877a03c2046c01b015e04b40458383208e083a043c04520da0ef433f808704c60234078c51f107e0f140df408d8b4235ac0789145010e096c12f8025008a29e42bb85a102ee286404681a3046a)) (q (ReplayFast.packedGroup 6 0x1b8c04d81310a2a054c34480790b5616c42d782fb0616038405580ef16e2060a077c19d052613245b2829708d2382a070c30b05f6032441d90f1069e067426440bf837a0b540b686e306b2026c059c2d1051a17f2038c67d000216ac01d85af00e2090c0b9835105a20bbc1468021067e036406f885880e300ec344867d07fe1d5c341803d00e20f9c0de80b7016605ac04c8326816737f46f84071837a0a5c213833b0b96188c1a7403d80be04c47cb82af06220b4a000c03d07fe000401d807101661a2405f81e7050902fe01d8757017e185416f40bf887200ec3ab81bd017e15948d785e30b7245fc26040bf87fe06f40ed8e7104da052420c40b38eae06f407280b3035e18543078e7f235e3a02059c1bd03ce09b414a80998446089460d4071837a01c42b285ef0b660f6c01d407180761d5c0778001037a01c40eb81d518623a44341867d1d1a0a6404c832f064247b45cb82af107632bc14b83e680e300ec3ab80ef1d160754142403d82da000628181730076000433385690165000601d80bf204a1d5c13780ef037a00040eb803d01361b8c91c403d80761d5c01e83390582394a01ec03b017e1d5c13780ef00e200f205fc1bd0aca17bc059c3db0b6501c601d875701de06f4076800101320b940eb40019db63a2c0708eb10d121a0c7638ed708d6000201dc1bd007601c40b980b3017e05746c0908d15fa2f6c179415d81660de205fc0b3007605cc03880b110ba0574241820315fa02fc1198689078a190431984108467290c7e940bf840601c41ac8663016602fa101c0b3007605740af414f829e120c0de86a30b82113400a415d807605cc038835701760f448438f7c816700ec0b980710b5e02cc19e80b1078a08fc0ae80bb07e50576059803b02e602c419e80710b5e0f1411f915d0b5616c40ae8867002a06f437185f3094605420eec1bd0dc60ec430c801482bb026c331866b05aa17742f2843701cd02ce0388203007602cc06e809b0cc62bf416a8af3230503760de8132816701c410185ab0b6216bc01d8357046614f41ef815d0626037406a86650b760a047d940718076056404d807100e6120c264915d030501ce09883fd0d120d9a038c03b02b201cc1ff80bb001a15941fd400d82b2026c0988515037a049c28280cd016613ec0ac809b0262140c0c185b100e20032093ce351a361a240a58e24817706f41e880bb176a209422a407380e600ee15b803b006a049c0ee8150824f00d40b683ff037a0f9c141832706623df4453811101aa049a141c1bd02d604840c5403b82da0ffc14182dd0cfa191c1ee867b07c2090c15b82d106c61a2408084190b8200ec05f8d8080770c3c147864100760b22147c30f07fe0a3c01d810105e210642e08615047e038c68442f1820210642e08615029608fc0718de085bb3d2c0de8d7b00521b1c0cd82c90a3217fc6f681451ac90a0e15b836103bb026c36c83fd0a2a04c46088e051a3a07741c382f105ba0a0a1c3c6d90f120b24263436182da0ffc323836107ba06041c384c087bb080c1bcc1ed05090d861ff83bd008f130432387250f96140402342b587620ad41ee42b782da0d4c1aa835106c21b1c32382b709820ffc1c3818104060a1215bc6c706f20adc252915d05ba13d21bcc5190bfe015c1bc8df7016e38da0bdc1bd02f609cc25a43fb837a17bc317819c87e7421c87c43df837a17bc0de8e5b1fe218bc2dc819d0cca05620ebc1bd04da17242e581d7243e0a521eec33b04e612920f6c3dd03da03ba1eec1f30ef507b60ea81ed1a550c8633e86830f510bbe32e9100856305441f386c1082909de37586c92171098e2e080030aca135c13480e707f60ac210cc3dd0b820bba09cc1391a760a8475641919a723ae413181390b263aea0afc1bd0dc60f7a0acc0150c8e057c0c8827f04ee09f40ac82190ca60fcc3e5832704260c84208818d03050c861ff87c7066e060a0afc1910c8e05641f987d30dea0c840af801486430c8400a43fd8a2a11d21fac00f219505660ac82e10845010606f85f6807720ec08a804100760e121f9d04f0a110b26101820b0082460a15dc2bb05910fae8a2848d04790fa621d84a1091d0f7e24183b18bfe0ec21ebcd3d1d76012476242f38dc609bc17943d5a0da19cc1ce43a7874e0f5464f826316690f56024808b167d0e9e1d38b3a87a32fac0b942e9856e0ba427a43c5842e05e412143bd87ce0ad616e83e084930924329408d83d21712044c08d011106fe0df82b4876f13bc88341db83b6079c72143b58b1e44fa1d9c2c720f50ec628c8edc875f14342428527101d0eb629580b99d9602e45cf404d809a29621d5c921131a22c44d0432d8a860cb400b839c8753124433e818e874f326c12f8cb6874b405c3258dfe871f0e3c6aa43a39c2e38741508d18871f0a84775438d8dba1ab21a5c34b071a0a8c1538d54871b35241318eea86bf14347c3873313a10d2e6ad8f1d054a3bc2196c54506ea0faa18ccd7b02e50c0628285e709923b6a179c5e70a0a3b6a15ecf4f008d053613982bc816f0ffc0de816b065a145405b82d30482040c6b484190e1e17042e485cb1e9e026c1f88327016a3fd40a640b787ce0ffc0de816b0a2a062c1798151211e1f2c3888f5114821be428e80b707c10bce04d851485df0f5c17e42ed988e273a169c3e1037a) (ReplayFast.packedGroup 6 0x19048e886851bba05146a04033800a011c00e86bd006e00cc90591d080030014000818d1646037c01d404782e600f6654816d007a0ffa01dc037000a0cdc0de823d070a15b441c4037800a00dc01d816d07fe168c323403b806e00140de803b02b21b8c03b83188077001405a8037003a000401d8b23013600cc03c81310a9205ca01dc00500ee05ca01bc03702e6003401b84830076011c00e807508ee01c45ca806b046d01c601b8502808f026c006800502260ff201dc00d02be00de01b816d07fe00ec098809b007b003402380048077003400283371922011a01bc16d000a00ec1858305042e30445fe86d90f4600da01dc16d000a02d417f8337047200943d7910f006f00342ff8519000202dc1428e0f03ea38aa00ec00d000a0cdc0008011002e00740ab821501460e5c7b38025006e1ebc0b681c7025a00ec2ff8519016e0a147078e0303be38aa01dc037000a0cdc8874037800a085419b80a31ece055c006815f1bea140a01ac0d91d11003600280c5006e00160028015007a00ec0068001037a00d403886d9013614540988e351c5e183481f8e36807b003401e803500e601c6193807107fe06f40b583e7031604840a840738db2026c1fe407182da00f60028014807706f4038816a801b001400a84c1064e09cc0b683ff001a0d5436c809b18220ff464981851bba04041f0400d864e05b41ff8329037a05ac0a885cb162a053420c818107ce03ec080810907c100160068005064e469c323400d801a059c318838a801b003413e8326801b0d740de86e30c8e0a6c0a8803b001a172c7a2831c80773b742f6818a8053182c76e400d837a1b8c7bb8f811db50006014816d07fe0034000803b03fa06f40b583e11482040438c84190f8a17042e5851d243e0c9a014c0290306003601480010b2a00ec2d780c903fe06f401e8159013205cc04d8073099206d41ad800d0bce178c066821b080102660008595007a00ec0fe85af213e05cc0588411070a0c1407f81ce807b00ec0b6803d07fe191c17e821901261c7a01ec03d01f605b41ff8647083201c62e58326807b000401d81fd00520cbc17681ff00ae03e2014c03b000200a401e81fd050e0cbc15586831af500f60148001007607f40b983390b62095a014c03b000206cc014803d099207fc04c8d41037204fc0a28e131bba01c48214099807600040d98029007a13240dc81ff037a1a24371809b0c8201f68218366807b00a401d8001037206cc2ca81fd037a00f419e80b108221d4c11e8305178e177403890430e4d01c604d81dc807b05cc014c1bd02d600ec0b683ff07c20404014867d0d061a2400081fd020e10641b182410b9617242ef832707e221842df4029807a00ec00081b9036607fc0148d410762051404d90431bb900a601d816d00520ffc00081b303fa05ec0388233064e172c04c8e7e80e305ec1ff8001007607f42ff8519064e0264740403d807635bc00081b31926176c2ff85190d0238dc0a18f2a807700042ca803b007a00d491081cb179a05b40388019098e16545e6922100ad01c66bd867d1d3900f601d80010b2a1c840e483251f0e07341a9800f00d600f4846816d00fa01c460886890cfa125c28a8073068e049c112832680fb06f42b283c70bc501c60008595039a00f40358721037a00640cd805719a609ec19340578d12083a01ec0010b2a07340078325039200ec0de8331018a40d43249097016a042a01dc2db0002165401d81c9179a2e540af403b800206f401b826f00761a0c371809b007a1c84039403d850e05cc19c84b2807700dc13780010b2a05cc63983390a0609e414383570ace070201bc0c101960562000c07100fa140c0b6800100760364453833100fa037c0388037047a08e418283650db21a24341886704b600f417480b7048d00de0b6800100760364453833100fa037c42e82ff00e2017401b805706160c1410b8c110d0619f41298285039e1ef405b858f20c2091c17184a480af00ec00080d9114e0cc406f823f01560d941aa886700ae1302055c0010076037c812805d004a05b41ff80d9114e01f417f86d90d1219f4183864705121c9465787cb0a32125c158407d8076037c000807d066235bc1a8867d04863f2402e823880fb01f4000803b01be217406c807102e60cf44fd814f078a08fa03ec0b3007501c601d80710166026c09880010f1216ac06c80df02e602ec19e87f5049101c601d82010b5e0004038815902da0ffc06f864705fa0ef2038c3c5082205cc19881aa800300ec3ab800100fa01c405580b3017e05b46b7803506a235ec17d840305a217a41f085190bfe19e46f78e80817f00ec00080ab016601f40de80bf04ee04ca05fc03b000202ac059807d017e04a433480dd143246b205fc0ab00e200ec0de8d85017e0be41ab8301178e05ca05fc03b000202ac05985af05de037406c84fc8167198c1ac809b01660b52055c071000216ac2d780ab02b2026c1fe84c906b606745c48182815701c401d875701ca03640b683b30156026c88780ed0a2a04c41978e1b1b1a388420785d281570ad40558629243502ae1ff8647056a2f9c07d80f880e301c40b6803b000219f403880bf0d1216ac2d781bd0dc6026c076813101de13240ce835b01560382077c2970112133a070c67d04b208c2055c03b000219f403880bf037a))) (q (q (ReplayFast.packedGroup 6 0x3eac0d6814d005e00ac1bb8fbb0086023c17b87ed0c72009c0df402b800e06b4829854307020f8c0348fab08fa152c675801701e205ac2f1821303560d02006c59100a5001e00b818f0ad20034003802b07022bcc024402b802e03540c7800d000e00ac0338065009215a409885e509f216540d985b280cb048406a8017031e0034003802b00ce164404a80650262410c09785e506ae0b34220826708ca086c0294095802e0034024c33304e20d12022c0e9013100ae0c7856906fe064c0098af3037201241388d07027a3452003c017031e15a406a814d005604840ae8181087a164403280c9009613ac0478007008a004c1bb905905960b3410f4045829a048421e84eb011e01943f681a705ee05c2015c017031e15a406a8fd70702019c1f1814d1fae065c2b4838108fa19f424b90590a9e212c27c400d81aa005c0068d4d1a7601140c7809500563f5a04ac095002e0114055818e812b005c022818f012a064c2b4837f15e6015c0068d58812b005c022818f001a34ec6a680d5005700ac033c58f017e15a400b80d702ce102c1f285f8808b003469d80171a9a33ac015c60f1aad0036006825f005601a467580171f560f5c3078f1e808716740b1400d81aa00ac034804b19d6005c64e8eb91e0a1824781856f001a051c02185c307020fdc0b981ac801b005c7818c9d01aa01a402581ad02ca05dc006402b807a005c06282a100563a5c0338333028a01146f0402b81aa005c06282a1012a0f4c0d7818f0ad200f40d283891e1200ac03280cf028a3782067c4e902ba410a015c3a3028e00ac89585631e0d025600b818f018a0a8475c80d51f6602fc0718f030816025430483e5019e42a478240e3802e0314150847d1f66326c64e83f702e6038c12683cb088206e2071c01701963c2a04ac0171f6602fc75c85691e06102c000860907ca0344782809523dd031600b8edf018a0e3c756818f0ad2035c3078eec808b13a4821804502b9035e00b858f0b6a421c010811101f605440cb8dbc818b3ab400b86151dbd00c609080bf2271008e03090ec802f042400b810701ca005407781932481005e0da803d01ca031400a80230242038c083810920da00c47f187cf0caa10f400b800f01ae3f8400c84eb1f660e9400182ff14ea081c07e4031818a03bc0118121020e042401880dd000602ec1ce8399002e046c21e91950d3213aa06ec1350062037209ac0311e65008e084810700460dea06ecf390c1a3b6a011c0231eee03bc2b48031021203743818f3281bb008c7bb80ef0ad200c408480dd0c1a1c0c76d40dd80463ddc0778569006204243818f38806300c430286131db900c679a86091da5008e2a285430222037407780b90d9a0be401881a9004500c606e80ef01721d3c07181110d9a0c1417c8571026a042408385e7002a00c209ac5450a86041c0849041073a32540ca40319fae00c40cd813481bb044434d80e3020e04241be8011001e3f84025865503160374275418b8212041c1be80130a8e11240e3847b0315071e084810700623f5c00241bda062083a0dac109002a0394002400985d60022006c1b5001a19f40de815d1fad06f60da81bd218237ac00681c195e6015a0dec1b50e7e00320dac0ef006e06d406941b98646051a0dac0bb216500363fd800c818f0ae406381b481a7034c1fa8faa81a7025c406802f087a053409083a709d60cb41bf85c3001e034a04bcfd706f600c41be8543012e063a0dac2b9061a3b7a0d5c2f90421034e09080d7074e00440694157817e055c7b6411b829a046a0cfc181057e058a013c20b004e083208dc1210235067642b8eba83370d2c1dd86130c123bcc1528d5c833306640cd8f0505463b8a0cdc08b053e3bb20cccf1f1de609c47874001876e00020cbc2d7000106561d78000831b0d7c000418b875a000205cc0b90001061e1c68000830b0dac000416582ca00020c1c22900010606913800082c30584000417d870600020bdc9d10001035e06b800082e709440004171832e0002043c087000105be1f7800082db1634000416b8d420002061c0c3000104160828000812b0254000400b801600020b4c53f0001059e3ea800082c71cdc000415f856600020aec19f00010566184800082a70e4400041518da600020a7cf55000105362868000827f12fc0004133897a0002094c4b90001049e25b8000824313b4000411389860002088c50f0001042621a8000820f10cc00040ff885e000207dc6d7000103e6299800081df14c400040e18a52000206ec5270001032e2928000818b148c00040bf89de000205dc163073d02de0cc822b10d23c42059c0df016300042cd84ef102619d401040a18b320282055c0010a1a0acc33e813681333cac78c82711df901de6b2860f1aa101d60b8800080e710342c282ba80e32af4000404784ca1bb4135403d82de000201dcc8d029648fa01bc52f000100ce0318d82803b30cc8fd8620802b14b4000400d800214bc002c001031e106c1254001802a05b41ff800d002a000400281bd07c20444837851c801b1304006850100020f8400a816d07fe003452082bd0e1d0036002800d02fa0056000818700290036002878902d1000601e80010a06003400e8b9500d62bf2006c03d001a00040af401d800a011c058803d001a00042418037003a06f423b8033032a) (ReplayFast.packedGroup 6 0x10200ec2130b1e002c002800d00860054018810b0b620104109803d000a00342d8858f015a028c06a801d1ed604642e3805700da3f6c3f683a0803b035405680cb0d0619f4109803d000a00342d685b10b1e101433f82650606473c7f980f3092a00ba00ac58f0016042c002800d018616c403f80df0b1e08f400e805d002a17ea021c005001a0f6c0218005002e0124023814d0752057a023c005001a005c2c7804306e604842d680c90186013433e868300a6435c01085ff0aa604c419980cb008e46942ad8bf080a705bc090803d022a0554148802101964692026c00524820014006858f0186048400b80f909be17fc2d680c902ea01343d28dcf0d1901360028017007a054c025c0050075012600283c10019010e002800d0b1e002c08580c30b5a16c4220843f0042085c020804301d5011e154841f008b04944c6404389c200142208033087a11642ff820f013e04c2020c23d06364202019c0df01b2047a018c005002e1fe405683ea804f009c0c7402f874200cc0de401d847a3fd47b54015842e0c6a003c105000b007401b8015027e0014804856f016d001600e8037002a001c0898004803b04fc3e48231006e00742634007825204fc0898006803b04a45798113027e1ce400e402b829a049c07c401d827e11f401b8015003a08245798131059a1e34345401d8902440c01b80058056001400e82a11abd00ae7888ee7054e354200ec29f0009001e1cd83990a860ab2001c3d9007240248a980370172000a002cef704be352a001cf770ad20372000c005002e000404b81210ff600e41bf81671eee00aa000c0010196003434880070002136408880cb002e001406f8c17000600e48a9856f09be137401e8075001a1a4c0bc863d0c8a175c2dc8343058a1b7a003c001019604440068017000a001c87f80d9003a066401786210cb600c2017c00d0d210076003800500020444065801701be305c006801c8007001401c9153007a001c00683b9010618b4030802f0006007600e86908007000c16a402f800a001c87f800d0072005c0cc818904a9000e2da8597030a180c26580188003005c08280bf02ce001400390ff001a00040cc802f0072036406f802b0b8215bc1fb9153000613ac2208043008202a2021c5e30b72024400d804180c200c61348254805700340154001801a005c00280070072036406f80bf0062020c09180410aba00048d2801b02ce3ddc7bc85ff0bf20e040588597058e46b47b78131021a3d243474041800a00c40918039010600bc06f80d9002e0fdc8a9824d08820cfc0548317207e05442ff4031800a018401c80d9017e001c00b81671eee17fc1c080311b9e0d5c0e14031800a018402f8079001a036403a82d91f9606fa011c01700de0a2c30b8088801b0014006858f0e7e005c05f81671f4208c47bc8040801b001439f8007001a361405f80ed0072008c00b81670062010c134804701d201d40228098808f001401c8023000e00c4021826901da005c0638932808b19f416a8045018e21cc536404594d20b84537404381b20012018c00501b20014003800d1b0a00c2006c00504621cfc00684d920a2010c0238111017e001c07680390046005c341807501b218dc02282b9018e368c52f82e714d9011e00280390046036413440438b1e001439f800d0222136c05f80171f424372006c043000a1cfc0cb80df001a15a433e8007046211042fe843f08ae138401c80d900ea008c16a82af037e0cfc048821d0a71010e002873f002e037c006855d000e08c422085fd08ae036403a80ed0eae080402e823503ca098c8ad834f0062010c15c80c7024a0d32021ca6f04fe271a018c0050072008c6d18143048d003600282310e7e41443418196800f00140a680070e7e08c4427843d024600bc0b98049026e134c1f2800c800f001401c8017000e00c40c180df008e11f41c09153040a150c2ae90610085011e002814d109e10f40188183032e00bc091824d029e005c33b8071014203c2018c007029a00f40028039008e00c44278083005e01247d9820480930534427803902ae067c3f68f968063001401c803d008e0e0427485430085001e01e8005007200c40038047887a03ca003c005007201840418007036600c47cb81b7008742cc0bd4031800a00e40308083000e06cc0db8123029a060c05f8197019a036400d802f088a07e412683e5216601c40bd805302e20e042a3802b04ba098436180468057005c0784007800a053400b80070306037c015843d20da124a015c14d00720e048a985430aba42cc2494007800a00e4030803d000e13a4079817b07aa20ca003c00500720184041814d087a043c24981bb2165001600b800701ce00fc01e800507021ce42a1818f073a40c4036820e800b001401585930086005c00380e7007e012c1ba80490062059c3d582b9009a163c1da8f790bfe0c4c29a8dcf02620a2c30a838e809b012400b80070572001401585930086039c01f804b06ea02d403a80c7023a09a42ca85b3036604c409283a28097034c865818e8093001403a896d000a005c00380e70062059c01f802b219602d42c9804304fa01341738a228087005c09c81908057005c00380e7000a1eac0c78fe301e1001600b800701ce053421e80ab005e00141d390bf01a5001e00b807501aa001c034804b01a6)) (q (ReplayFast.packedGroup 6 0x5c38786fb0025007e0088075016a245c008801b0206024c0ad87190f8a037c03a875112e202bc020801700160f0405b401b80820db412040158ea2004e0b5897080230c7c020836d05d60b84008824107d2364c38887490012242448788fd0cd238e400781c4802301041b78371002e05f2007c04106da0dc405f8017016a021c883823a801b128400b827d1d7200f4006800f1bae040c448841f1125003e006803d089609f423380412062410c17583670102240c1168882801b00f413e844b08ce003406f800f206201f2007c27d001a037c320400d807a112c13e8467001a2bcc7f9864108ce128462d8c5d0442010400080810bfa032c3cb80f7049a089a006c4a104fa382c006813b1bad0036250827d017e00f462d8c5d08960884020800d0002020403f80cb0f2e03cc27583f7044d003613e83668003001400a8017000a00347859237002e00340028f0b007a000403f8012801b005c002800100fe00f406c800d001e006c0a480108037377430b8de6802b0f6c00040138292378c007cd8502be3fca005c00b0296003a005c18f007a00047858ecd0c1e3cac01d924109d20db4005400f831e15a46a08d5100ee18546b1800f035202fc22a400f81f20444843400d8036058400f800d001e004c6da8db91b4e15fc4d9875d0e5e1eb2009c01b02c2007c00986171d6d004e00d81610082007c006880b001e185c20780b7002a004c07c811102b23e84022859705b1007e00d8041001e3c8c6dd8ef708da103c04080751da6280413f8ae6801b006c020880b001a3b4c00a80b70c1e03e479a81112095003600d8161001a185c23f898c801b006c30b800c8037010400783c9079e050c008cf0b1e46185c766400f801e005c710400f8022003c39f804a801f006c0078e1b04e2007a007c0210036106c7d58593001e057c39c4021803638bc045801f800a38a200dc01f003638ba00fc36d046234741e08e1b009e00140b6811107da01cc7098e37210e185471a4011802238ba00dc0171c42004630b8e128013001400080810b62005c01340038082000c002802f01fe0dc40c781d10f7a1a7c1f28011001203fc05f814d005600c40fc881700d6033400d40098022000c002802f008203fc0e8818f0ad216a400487970042481400f8366804319040f981e70d2e340a00fc1e7068d00460018005005e010407f81d1031e15a42d480090f2e07b2004c0b50085000e0088075000609fc13a892c8007036400b8003008201ec0148011005e00d400283ed003e004c07880cb0042008c0048c5905ea093407b85fc80130fb401780170022000c02080d9003e00d4002836d0042008c00980cb00ea01ec014800901e215546348eb3049a11b422480f70049008e0748dad1d66015475f402182d2010200fc041002205a42ff4003806a00440e8801f027e049c23e800318ee367200fc00101be00bc0e8801706de202c0a6801101b201ec00f879702d6008427084450aba00b401940218926367200fc14d00860cac04e4011819a01d40e8802f006a036400f83d906de160c0088269004231bc2cf8023088a0632011c13100460bac1718ab8804b0094706860b1c1d009630786171c550086134835706d1007e01c81d10002020c09f806108fa3672008c01700f600a4066858306de0f6401780bf02fe0094008803700420744066858306ae007c05f802f07b20dbc00b807b0052009401a80b307da1a940f780d900a207ac0e983151b4a3a8c2358054806f02fc01780cd07b20dbc2c1807b005205fc01281311b9e01d401a802305d625b2012c14d088a469424c807080230dbc00b80b3019a160c008813106ae03d401b82d0803f00948408bed0f2d004606c83d9005e00dc044836f03a200d4122801707da00fc130801f0f2e02d40218579033a011c00882cf00aa1d743978048808f011c757404981b606c46d0404783c63a0a01fc3d9005e02240e8801706de00d41f6803f04ca084c3cb801f803e07bc4318055062a0764741403f802e02ca01bc36f02fe005c05f80218b2e00847d083e521b900d61ed8231027e0002018c02b0cfa125a017c04106de00bc1e08035006e00841f281d100620db41df80ff017e0dbc0648371007e424c5e080cd008d00fe0e880bf0816170414e80311a5e33a4073803d03d235ac0a6817703f2023408b813d0282340a01bc1d1006201041e080350b423662017c0410092037c01b8041006a012406f80ff017e00fc1b783f9014a011c849802e808f05341c98395019227da021c0bf0042177491e403580820f0402080ff03a2010c3cb80350786133201ac04103a202d40fd836f0bba06842d0803504d1010e02083cd006f049c849803703c1010600280008063018c6e8402f83e233a40f486170a3500a60aa863a802b04840708fb9016d004e76180291da5004602d80591c0100361618ecc8017004400590eb000a003403a85b1002e02bc117818722e6046400a80131bba18546f1401383ee0bac1a44011807a002c255800b21d6001400685b1002a00741ed8005001a16c400b8d291b02423405380110026003c22d81c1041e04b41278be301a10076441890d12061e6c47b4015800a3ca4006814b07b6358a005c005001a030c2ff80050b1e002c0218015021600f400e802f015a49047f9803a805f084c002800d0b62) (q (ReplayFast.packedGroup 4 0x48400b8167113a22c44494001808204cc001803d002e00540c3816b045e001c057863d01761364000816f00320e8400540158022000c01e801505d6002400e40138006004a00ac01500220c7c00d89a7001224342c0899080370054008831f0006006c4c48009120616044c0401b80821f6429087c502021bd417582e10dee006c00f893f0e1a23ea00fc009018223f200dc00911f1005602081330242005c0b34013930e08b44924011802201d401e888d000625c44b3855912d1004603a800312ce00f4446800f810a10a2001c0750026000c007896a8007004c03a8015002225c42c38002802b004c03a803d1119004e01e82eb0012220c00482eb0022006c00185c10206106448640118036112c01e8005045e02bc08c80012481003e1b680408007001401e804106da003c44a80130022003c01e82e711122d0c00180091105004e0088013001e02fc01e8017034600342838885010a02d444d89af115a22247fa8167110e0cd444e4013801e00f44494011807a01d4446800f802e007c60b801b002201d40078013000e25c2009c10300ea1bec389876f12da10ec2508450801f010400b836f06e205f400b801b002201d40078e5f0e321f1400a400f802201d44b980110036004c7a7807512d2245c8478f7312a61944007401380ea) (ReplayFast.packedGroup 3 0x209040018007020601d400289670a42003c4b84005800a00041208007020600f400b800d001600240428151015e08bc1d5811909423792005c0010482001c6c987190f8a0bac005400985d60024486400d8002090400380031b261c643e28041002e05ac175800b0026243404080bc8017001c00187d90012240a003c001048201d401e8017111a001c4428005001a068c04d816b113a2cdc44d4007807a021444d8075111a26bc001800b11210006001803d002200044488007010a26bc44d800b96ae1f1437a82eb05c21bdc441888b0256221a003c041026600f40008011110a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31944 : (runProg 6 (evenMask 217) (s31944,get4 s31944 0) p31944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h46 h56 h64 h72 h76 h79 h80 h88 h98 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31944 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4231 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1031,(R Z5391 u103 103),Z1031,Z1031⟩,⟨(R u98 Z1963 98),Z6284,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7320 u88 88),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z186 72),Z4671,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 Z1255 29),Z5576,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2224,Z6578,Z2224,Z2224⟩,⟨(R u124 Z3086 124),(R Z7563 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z5198 u15 15) u79 79),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1488 93),Z5778,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z6748,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3373,Z7797,Z3373,Z3373⟩⟩,⟨⟨Z883,(R (R (R Z5277 u15 15) u79 79) u103 103),Z883,Z883⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6094,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2579 49),Z7029,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z5436,Z1095,Z1095⟩,⟨(R u56 Z2036 56),Z6384,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u113 Z2921 113),(R Z7376 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z275 72),Z5075,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1342,Z5610,Z1342,Z1342⟩,⟨(R u12 Z2246 12),Z6608,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3158,(R Z7617 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z512,(R (R Z5216 u15 15) u79 79),Z512,Z512⟩,⟨(R u29 Z1504 29),Z5968,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2469,(R Z6794 u88 88),Z2469,Z2469⟩,⟨Z3493,Z7821,Z3493,Z3493⟩⟩,⟨⟨Z933,(R (R Z5302 u15 15) u79 79),Z933,Z933⟩,⟨(R (R Z1817 u97 97) u103 103),Z6146,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2617 113),(R Z7095 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4435,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1146,Z5464,Z1146,Z1146⟩,⟨(R u109 Z2116 109),Z6428,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2986 124),Z7495,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z300,Z5113,Z300,Z300⟩,⟨Z1386,Z5671,Z1386,Z1386⟩,⟨(R u124 Z2282 124),Z6640,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3237,(R Z7664 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z5236 u15 15) u79 79),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1536 93),Z6008,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3593⟩,⟨⟨Z980,Z5330,Z980,Z980⟩,⟨(R u98 Z1847 98),Z6198,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2734,(R Z7176 u88 88),Z2734,Z2734⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4519,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1192,Z5515,Z1192,Z1192⟩,⟨(R u98 Z2180 98),(R Z6472 u88 88),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u124 Z3031 124),Z7539,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u72 Z392 72),(R Z5157 u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5719,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2322 109),Z6676,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3309 124),Z7770,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z5256 u15 15) u79 79),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u80 Z1642 80),Z6046,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2529 49),Z6876,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3672⟩,⟨⟨(R u28 Z997 28),Z5357,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1871,Z6240,Z1871,Z1871⟩,⟨(R Z2781 u120 120),Z7265,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4251 u15 15) u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1039 u92 92),Z5410,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u98 Z1969 98),Z6350,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u56 Z2844 56),(R Z7335 u88 88),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5060 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),Z5588,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2232,Z6586,Z2232,Z2232⟩,⟨(R u124 Z3095 124),(R Z7572 u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z491,(R (R Z5202 u15 15) u79 79),Z491,Z491⟩,⟨(R u93 Z1492 93),(R Z5827 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z6756,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3405,Z7801,Z3405,Z3405⟩⟩,⟨⟨Z906,(R (R Z5284 u15 15) u79 79),Z906,Z906⟩,⟨Z1786,Z6106,Z1786,Z1786⟩,⟨(R u49 Z2589 49),(R Z7056 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4338 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z5442,Z1114,Z1114⟩,⟨(R u56 Z2044 56),Z6392,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2946,(R Z7382 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z283,Z5082,Z283,Z283⟩,⟨(R Z1354 u92 92),Z5620,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u12 Z2255 12),Z6616,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7629 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z554,(R (R Z5222 u15 15) u79 79),Z554,Z554⟩,⟨(R u29 Z1508 29),Z5980,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2477 80),Z6801,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3501,(R Z7826 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z957,Z5313,Z957,Z957⟩,⟨Z1825,Z6156,Z1825,Z1825⟩,⟨(R u124 Z2662 124),(R Z7111 u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4450,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1155,Z5476,Z1155,Z1155⟩,⟨(R Z2133 u97 97),Z6436,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2990,(R Z7504 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R Z323 u8 8),Z5129,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1404,Z5675,Z1404,Z1404⟩,⟨(R u45 Z2303 45),(R Z6650 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3259,(R Z7669 u88 88),Z3259,Z3259⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R (R Z5240 u15 15) u79 79),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1557 29),Z6016,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),Z6851,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3615⟩,⟨⟨Z984,Z5335,Z984,Z984⟩,⟨Z1851,Z6206,Z1851,Z1851⟩,⟨(R u56 Z2748 56),(R Z7187 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4558 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),Z5526,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2191,(R Z6480 u88 88),Z2191,Z2191⟩,⟨(R u124 Z3035 124),Z7543,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z406,(R Z5167 u103 103),Z406,Z406⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z5727 u103 103),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2326 109),Z6682,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3319,Z7776,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z712 80),(R (R (R Z5260 u15 15) u79 79) u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6056 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6950,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3684⟩,⟨⟨Z1001,Z5363,Z1001,Z1001⟩,⟨(R u109 Z1917 109),Z6258,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2786 u120 120),Z7284,(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R (R Z4202 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4266,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1056 29),Z5425,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1987,Z6366,Z1987,Z1987⟩,⟨(R u56 Z2852 56),(R Z7341 u88 88),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z244,(R (R Z5064 u15 15) u79 79),Z244,Z244⟩,⟨(R u93 Z1299 93),Z5596,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2236,Z6594,Z2236,Z2236⟩,⟨(R u124 (R Z3103 u92 92) 124),(R (R Z7577 u64 64) u88 88),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z503,(R (R Z5208 u15 15) u79 79),Z503,Z503⟩,⟨(R u93 Z1496 93),(R Z5907 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),Z6765,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3452,(R Z7807 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z922,(R (R (R Z5290 u15 15) u79 79) u103 103),Z922,Z922⟩,⟨Z1791,Z6120,Z1791,Z1791⟩,⟨(R u113 Z2603 113),(R Z7083 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4362,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1128,Z5449,Z1128,Z1128⟩,⟨(R u72 Z2069 72),(R Z6404 u88 88),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z2973 124),Z7388,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u72 Z287 72),Z5093,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1358,Z5633,Z1358,Z1358⟩,⟨Z2269,Z6624,Z2269,Z2269⟩,⟨Z3207,(R Z7655 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z5226 u15 15) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1528 93),Z5994,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2481 80),Z6812,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3527,Z7835,Z3527,Z3527⟩⟩,⟨⟨Z962,Z5318,Z962,Z962⟩,⟨Z1835,(R Z6168 u64 64),Z1835,Z1835⟩,⟨(R u124 Z2674 124),(R (R Z7117 u64 64) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4470,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,Z5488,Z1167,Z1167⟩,⟨(R (R Z2158 u34 34) u46 46),(R Z6448 u64 64),(R (R Z2158 u34 34) u46 46),(R (R Z2158 u34 34) u46 46)⟩,⟨Z2999,(R Z7508 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5139,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R Z1408 u92 92),(R Z5685 u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2314 109),Z6656,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3291 124),(R Z7674 u88 88),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5246 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1580 93),Z6024,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R Z6862 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3620⟩,⟨⟨Z989,Z5345,Z989,Z989⟩,⟨(R u98 Z1855 98),Z6214,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2754,Z7207,Z2754,Z2754⟩,Z3885⟩⟩,⟨⟨⟨Z139,Z4582,Z139,Z139⟩,⟨Z1203,Z5537,Z1203,Z1203⟩,⟨Z2203,(R Z6488 u88 88),Z2203,Z2203⟩,⟨Z3044,Z7547,Z3044,Z3044⟩⟩,⟨⟨(R u65 Z440 65),Z5181,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1471 29),Z5733,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2358 109),(R Z6688 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3335,Z7782,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5266 u15 15) u79 79),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u98 Z1751 98),Z6076,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2555 113),(R Z6958 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3716⟩,⟨⟨Z1005,(R Z5374 u103 103),Z1005,Z1005⟩,⟨(R (R Z1945 u34 34) u46 46),Z6266,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u56 Z2797 56),Z7307,(R u56 Z2797 56),(R u56 Z2797 56)⟩,(R (R Z4209 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4306,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z5432,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2002,Z6376,Z2002,Z2002⟩,⟨(R u56 Z2863 56),Z7364,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z267,(R (R Z5068 u15 15) u79 79),Z267,Z267⟩,⟨(R u28 Z1322 28),Z5602,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2240,(R Z6600 u64 64),Z2240,Z2240⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7606,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z5212 u15 15) u79 79),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1500,Z5958,Z1500,Z1500⟩,⟨(R (R Z2457 u16 16) u46 46),Z6772,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3458,(R Z7814 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z929,(R (R Z5296 u15 15) u79 79),Z929,Z929⟩,⟨(R (R Z1812 u97 97) u103 103),Z6136,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2613 113),Z7089,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4422,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1142 u88 88),Z5458,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2083,Z6420,Z2083,Z2083⟩,⟨Z2979,(R Z7489 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z291,Z5102,Z291,Z291⟩,⟨(R u28 Z1369 28),Z5657,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u124 Z2274 124),Z6632,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3232 u64 64),(R Z7660 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5230 u15 15) u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1532 93),Z6001,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2493 49),(R Z6821 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3575,(R Z7845 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z970,Z5325,Z970,Z970⟩,⟨(R Z1839 u34 34),Z6180,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2714 113),(R Z7157 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4507,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1173,Z5498,Z1173,Z1173⟩,⟨(R u98 Z2171 98),(R Z6464 u88 88),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u124 Z3026 124),Z7531,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5143,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1412,Z5700,Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z6664,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3297 124),(R Z7680 u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z671,(R (R (R Z5250 u15 15) u79 79) u103 103),Z671,Z671⟩,⟨(R u93 Z1592 93),Z6034,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,(R Z6868 u64 64),Z2522,Z2522⟩,Z3647⟩,⟨⟨Z993,Z5352,Z993,Z993⟩,⟨(R u98 Z1859 98),Z6228,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2777,(R Z7234 u88 88),Z2777,Z2777⟩,Z4126⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4614,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1212,(R Z5551 u103 103),Z1212,Z1212⟩,⟨Z2217,Z6572,Z2217,Z2217⟩,⟨(R u124 Z3080 124),Z7555,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z455,(R (R Z5194 u15 15) u79 79),Z455,Z455⟩,⟨(R u93 Z1484 93),Z5746,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),(R Z6700 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3352,Z7789,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5271 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 Z1757 98),Z6084,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2575,Z7009,Z2575,Z2575⟩,Z3739⟩,⟨⟨(R u28 Z1009 28),Z5380,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u98 Z1957 98),Z6274,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7313,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R (R Z4215 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4235 u15 15) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5392 u103 103),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1966,Z6288,Z1966,Z1966⟩,⟨(R Z2839 u103 103),Z7328,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z5057 u15 15) u79 79),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1266 29),Z5579,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2225,Z6580,Z2225,Z2225⟩,⟨(R u124 Z3089 124),(R Z7569 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5199 u15 15) u79 79),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1489 93),Z5809,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2384 45),Z6750,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3375,Z7798,Z3375,Z3375⟩⟩,⟨⟨Z894,(R (R Z5279 u15 15) u79 79),Z894,Z894⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6096,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2586 49),Z7039,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3760⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4326,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1107,Z5437,Z1107,Z1107⟩,⟨(R u56 Z2038 56),Z6386,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2928 113),Z7377,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z276 72),Z5076,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1350,Z5611,Z1350,Z1350⟩,⟨Z2247,Z6610,Z2247,Z2247⟩,⟨(R (R Z3179 u46 46) u64 64),Z7621,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z5217 u15 15) u79 79),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1505 29),Z5974,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2470 80),Z6798,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3495,(R Z7822 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z934,(R (R Z5305 u15 15) u79 79),Z934,Z934⟩,⟨Z1818,Z6148,Z1818,Z1818⟩,⟨Z2628,Z7100,Z2628,Z2628⟩,Z3842⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4438 u103 103),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1147 u88 88),Z5466,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2121 109),Z6430,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2987 124),Z7496,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z319,Z5115,Z319,Z319⟩,⟨Z1400,(R Z5672 u103 103),Z1400,Z1400⟩,⟨(R u124 Z2285 124),Z6644,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3242,(R (R Z7666 u64 64) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z5237 u15 15) u79 79),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1552,Z6010,Z1552,Z1552⟩,⟨(R u113 Z2506 113),Z6848,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3594⟩,⟨⟨Z981,Z5331,Z981,Z981⟩,⟨(R u98 Z1848 98),Z6200,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2742,Z7180,Z2742,Z2742⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4523 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,Z5516,Z1193,Z1193⟩,⟨(R u98 Z2182 98),(R Z6474 u88 88),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u124 Z3032 124),Z7540,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5160,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5720,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2323 109),Z6678,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3314 u120 120),Z7772,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z5257 u15 15) u79 79),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u80 Z1648 80),Z6048,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2531 49),(R Z6877 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3675⟩,⟨⟨(R u28 Z998 28),Z5358,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u45 Z1873 45),Z6242,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2782 u120 120),(R Z7271 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R (R Z4190 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4254,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5418,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1974,Z6352,Z1974,Z1974⟩,⟨(R u56 Z2846 56),(R Z7336 u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5061 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),Z5589,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2233,Z6588,Z2233,Z2233⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7573 u88 88),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z492,(R (R Z5203 u15 15) u79 79),Z492,Z492⟩,⟨(R u93 Z1493 93),(R Z5830 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2396 45),Z6757,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3430,(R Z7802 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z907,(R (R (R Z5285 u15 15) u79 79) u103 103),Z907,Z907⟩,⟨Z1787,Z6108,Z1787,Z1787⟩,⟨(R u49 Z2590 49),Z7064,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4342,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1117,Z5443,Z1117,Z1117⟩,⟨(R u56 Z2047 56),Z6396,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2953,Z7384,Z2953,Z2953⟩⟩,⟨⟨(R u72 Z284 72),Z5083,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1355 u92 92),(R Z5626 u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u12 Z2257 12),Z6618,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3195,(R Z7652 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z558,(R (R Z5223 u15 15) u79 79),Z558,Z558⟩,⟨(R u29 Z1509 29),(R Z5982 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2478,(R Z6806 u88 88),Z2478,Z2478⟩,⟨Z3503,(R Z7829 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z958,Z5314,Z958,Z958⟩,⟨Z1826,Z6162,Z1826,Z1826⟩,⟨(R u124 Z2663 124),(R Z7112 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4462,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1158,(R Z5482 u103 103),Z1158,Z1158⟩,⟨Z2136,Z6440,Z2136,Z2136⟩,⟨Z2991,(R Z7505 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),(R Z5130 u103 103),(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨Z1405,Z5678,Z1405,Z1405⟩,⟨(R u45 Z2305 45),(R Z6651 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3260,(R Z7671 u88 88),Z3260,Z3260⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z5241 u15 15) u79 79),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 Z1564 29),Z6018,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),(R Z6855 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3617⟩,⟨⟨Z985,Z5340,Z985,Z985⟩,⟨Z1852,Z6208,Z1852,Z1852⟩,⟨(R u56 Z2749 56),Z7202,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4559 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),Z5527,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2197,(R Z6482 u88 88),Z2197,Z2197⟩,⟨Z3038,Z7544,Z3038,Z3038⟩⟩,⟨⟨(R u1 Z408 1),(R Z5170 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z5730 u103 103),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2328 109),Z6683,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3320,Z7777,Z3320,Z3320⟩⟩,⟨⟨Z722,(R (R Z5261 u15 15) u79 79),Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6066,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6951,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3689⟩,⟨⟨Z1002,Z5364,Z1002,Z1002⟩,⟨(R (R Z1920 u97 97) u103 103),Z6260,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2787,Z7285,Z2787,Z2787⟩,(R (R Z4203 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4274,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z5426,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1996,Z6368,Z1996,Z1996⟩,⟨(R u56 Z2853 56),(R (R Z7342 u64 64) u88 88),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z247,(R (R (R Z5065 u15 15) u79 79) u103 103),Z247,Z247⟩,⟨Z1304,Z5597,Z1304,Z1304⟩,⟨Z2237,Z6596,Z2237,Z2237⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7599,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z504,(R (R Z5209 u15 15) u79 79),Z504,Z504⟩,⟨(R u93 Z1497 93),Z5939,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6767 u88 88),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3454,Z7808,Z3454,Z3454⟩⟩,⟨⟨Z924,(R (R (R Z5291 u15 15) u79 79) u103 103),Z924,Z924⟩,⟨Z1799,(R Z6122 u88 88),Z1799,Z1799⟩,⟨(R u113 Z2604 113),Z7086,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4374,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1138,Z5454,Z1138,Z1138⟩,⟨(R u72 Z2071 72),Z6414,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2975 124),Z7390,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z288 72),Z5095,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1359 u92 92),Z5641,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2270,(R Z6626 u64 64),Z2270,Z2270⟩,⟨Z3208,(R Z7656 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5227 u15 15) u79 79) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1529 93),Z5996,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2482,Z6813,Z2482,Z2482⟩,⟨Z3531,(R Z7836 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z967,(R Z5319 u103 103),Z967,Z967⟩,⟨Z1836,Z6170,Z1836,Z1836⟩,⟨(R Z2677 u120 120),Z7138,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4474,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1170,Z5489,Z1170,Z1170⟩,⟨(R Z2159 u46 46),(R Z6458 u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3018,(R Z7509 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z380 72),(R Z5140 u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1409 u92 92),Z5688,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2315 109),Z6658,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3293,(R (R Z7677 u64 64) u88 88),Z3293,Z3293⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5247 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1581 93),(R Z6026 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z6863,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3642⟩,⟨⟨Z990,Z5346,Z990,Z990⟩,⟨(R u98 Z1856 98),Z6218,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2768,Z7209,Z2768,Z2768⟩,Z3886⟩⟩,⟨⟨⟨Z141,Z4586,Z141,Z141⟩,⟨(R u56 Z1205 56),Z5541,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2209,(R (R Z6490 u64 64) u88 88),Z2209,Z2209⟩,⟨Z3045,(R Z7551 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u65 Z441 65),Z5185,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),Z5738,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),Z6692,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,Z7783,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z5267 u15 15) u79 79),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u98 Z1753 98),Z6078,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6975 u88 88),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3719⟩,⟨⟨(R u28 Z1006 28),Z5375,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R Z1948 u46 46),Z6268,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2807,(R Z7308 u88 88),Z2807,Z2807⟩,(R (R Z4210 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4310,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),Z5433,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2030,Z6378,Z2030,Z2030⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7369 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z5071 u15 15) u79 79),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u28 Z1323 28),Z5603,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2241,Z6602,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7611 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z5213 u15 15) u79 79),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1501 29),Z5962,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6774,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3488,(R Z7816 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z930,(R (R Z5297 u15 15) u79 79),Z930,Z930⟩,⟨(R (R Z1813 u97 97) u103 103),Z6138,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2614 113),Z7091,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4426,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z5459,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),Z6422,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2983 124),Z7492,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z292,Z5103,Z292,Z292⟩,⟨(R u28 Z1370 28),Z5658,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u124 Z2276 124),Z6634,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3233 u64 64),(R Z7661 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5233 u15 15) u79 79),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1533 93),Z6002,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2496 49),(R Z6822 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3581,Z7846,Z3581,Z3581⟩⟩,⟨⟨Z971,Z5326,Z971,Z971⟩,⟨(R Z1844 u34 34),Z6182,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2719 113),(R Z7162 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4510,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,Z5501,Z1186,Z1186⟩,⟨(R u98 Z2176 98),(R Z6466 u88 88),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u124 Z3028 124),Z7532,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u72 Z386 72),(R Z5149 u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u28 Z1415 28),Z5701,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2319 109),Z6666,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3300,(R (R Z7681 u64 64) u88 88),Z3300,Z3300⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z5251 u15 15) u79 79),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1594 93),Z6036,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6869,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3649⟩,⟨⟨(R u28 Z994 28),Z5353,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u98 Z1860 98),(R Z6230 u64 64),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2778,(R Z7235 u88 88),Z2778,Z2778⟩,Z4130⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4623 u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u56 Z1214 56),(R Z5560 u103 103),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2218,Z6573,Z2218,Z2218⟩,⟨(R u124 Z3081 124),(R Z7556 u64 64),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z459,(R (R Z5195 u15 15) u79 79),Z459,Z459⟩,⟨(R u93 Z1485 93),(R Z5766 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),Z6704,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3357,(R Z7790 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5272 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6086,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2576 49),(R Z7015 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3741⟩,⟨⟨Z1018,Z5381,Z1018,Z1018⟩,⟨Z1960,Z6276,Z1960,Z1960⟩,⟨(R Z2835 u120 120),Z7314,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z4219 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4246 u15 15) u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5395 u103 103),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u98 Z1967 98),(R Z6290 u64 64),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u56 Z2841 56),(R Z7331 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z5058 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1267 29),Z5580,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2229,Z6582,Z2229,Z2229⟩,⟨(R u124 Z3090 124),(R Z7570 u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z5200 u15 15) u79 79) u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1490 93),(R Z5821 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R Z6752 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3382,Z7799,Z3382,Z3382⟩⟩,⟨⟨Z904,(R (R Z5280 u15 15) u79 79),Z904,Z904⟩,⟨Z1765,(R Z6098 u64 64),Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z7054,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3761⟩⟩,⟨⟨⟨Z35,Z4330,Z35,Z35⟩,⟨Z1108,Z5438,Z1108,Z1108⟩,⟨Z2041,Z6388,Z2041,Z2041⟩,⟨(R u113 Z2933 113),Z7378,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z277 72),(R Z5080 u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1351,Z5615,Z1351,Z1351⟩,⟨(R u12 Z2249 12),Z6612,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3180 u64 64),(R Z7622 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5220 u15 15) u79 79),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1506 29),Z5976,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2471 80),Z6799,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3498,Z7823,Z3498,Z3498⟩⟩,⟨⟨Z936,(R (R Z5306 u15 15) u79 79),Z936,Z936⟩,⟨Z1823,Z6150,Z1823,Z1823⟩,⟨(R u56 Z2647 56),Z7101,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3843⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4439 u103 103),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1148,Z5467,Z1148,Z1148⟩,⟨(R u109 Z2122 109),Z6432,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2988 124),(R Z7500 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z5116,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1401,Z5673,Z1401,Z1401⟩,⟨(R Z2290 u76 76),Z6646,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3245,(R Z7667 u88 88),Z3245,Z3245⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5238 u15 15) u79 79),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1554 29),Z6012,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z6849,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩,⟨⟨Z982,(R Z5332 u103 103),Z982,Z982⟩,⟨Z1849,Z6202,Z1849,Z1849⟩,⟨Z2743,Z7181,Z2743,Z2743⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4527,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),Z5522,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2185,(R Z6476 u88 88),Z2185,Z2185⟩,⟨(R u124 Z3033 124),Z7541,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5165 u103 103),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u28 Z1424 28),(R Z5725 u103 103),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2324 109),Z6680,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,Z7774,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z5258 u15 15) u79 79),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z6050,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2549 113),(R Z6880 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3677⟩,⟨⟨Z999,Z5361,Z999,Z999⟩,⟨(R u109 Z1905 109),Z6244,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2783 u120 120),(R Z7277 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R (R Z4194 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4258,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5421,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1983,(R Z6354 u88 88),Z1983,Z1983⟩,⟨(R u56 Z2847 56),(R Z7337 u88 88),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5062 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z5592,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2234,Z6590,Z2234,Z2234⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7575 u88 88),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z495,(R (R Z5206 u15 15) u79 79),Z495,Z495⟩,⟨(R u93 Z1494 93),(R Z5831 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z6759,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3434,Z7803,Z3434,Z3434⟩⟩,⟨⟨Z920,(R (R (R Z5286 u15 15) u79 79) u103 103),Z920,Z920⟩,⟨Z1788,Z6114,Z1788,Z1788⟩,⟨(R u49 Z2591 49),(R Z7067 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4346,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1119,Z5445,Z1119,Z1119⟩,⟨(R Z2052 u8 8),(R Z6400 u64 64),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2965,Z7386,Z2965,Z2965⟩⟩,⟨⟨(R u72 Z285 72),Z5089,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1356 u92 92),(R Z5627 u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u12 Z2260 12),Z6620,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3205,(R Z7653 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5224 u15 15) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1510 29),(R Z5984 u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2479 80),Z6810,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3505,(R Z7831 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z959,Z5315,Z959,Z959⟩,⟨Z1827,Z6164,Z1827,Z1827⟩,⟨(R u124 Z2668 124),(R Z7114 u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4463,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1160,(R Z5483 u103 103),Z1160,Z1160⟩,⟨Z2152,Z6442,Z2152,Z2152⟩,⟨Z2992,(R Z7506 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u72 Z329 72),Z5133,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1406,Z5679,Z1406,Z1406⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z6652 u64 64),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3261,(R (R Z7672 u64 64) u88 88),Z3261,Z3261⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5242 u15 15) u79 79),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1566 29),Z6020,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),Z6856,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3618⟩,⟨⟨Z986,Z5341,Z986,Z986⟩,⟨Z1853,Z6210,Z1853,Z1853⟩,⟨(R u56 Z2750 56),(R Z7203 u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4566,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),(R Z5534 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2198,(R Z6484 u88 88),Z2198,Z2198⟩,⟨Z3041,(R Z7545 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z429,Z5176,Z429,Z429⟩,⟨(R (R u28 Z1435 28) u60 60),(R Z5731 u103 103),(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u109 Z2356 109),Z6684,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3331,Z7778,Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5262 u15 15) u79 79),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u98 Z1749 98),Z6070,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2553 113),Z6952,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3708⟩,⟨⟨(R u28 Z1003 28),(R Z5365 u103 103),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1924,Z6262,Z1924,Z1924⟩,⟨(R u56 Z2795 56),(R Z7289 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩,(R (R Z4206 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4278,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z5429,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1998,Z6372,Z1998,Z1998⟩,⟨(R u56 Z2856 56),Z7362,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z256,(R (R Z5066 u15 15) u79 79),Z256,Z256⟩,⟨Z1307,Z5598,Z1307,Z1307⟩,⟨Z2238,(R Z6598 u64 64),Z2238,Z2238⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7604 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5210 u15 15) u79 79),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1498 93),Z5954,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z6770,Z2435,Z2435⟩,⟨Z3455,Z7810,Z3455,Z3455⟩⟩,⟨⟨Z926,(R (R Z5292 u15 15) u79 79),Z926,Z926⟩,⟨Z1800,(R Z6124 u88 88),Z1800,Z1800⟩,⟨(R u113 Z2605 113),Z7087,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4378,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1139,(R Z5456 u103 103),Z1139,Z1139⟩,⟨(R u72 Z2074 72),Z6416,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z2976 124),(R Z7391 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u72 Z289 72),Z5096,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1360,Z5645,Z1360,Z1360⟩,⟨(R u124 Z2271 124),(R Z6628 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3209,(R Z7658 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5228 u15 15) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1530 93),Z5998,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),(R Z6817 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3536,(R Z7839 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z968,Z5321,Z968,Z968⟩,⟨Z1837,Z6172,Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R Z7144 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4479,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1171,Z5492,Z1171,Z1171⟩,⟨(R u98 Z2164 98),(R Z6460 u88 88),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3021 u60 60),(R Z7510 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5141,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1410 u92 92),Z5693,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2316 109),Z6660,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3294,(R Z7678 u88 88),Z3294,Z3294⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5248 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),(R Z6028 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),Z6864,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3644⟩,⟨⟨(R u28 Z991 28),Z5347,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u98 Z1857 98),Z6222,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2769,Z7210,Z2769,Z2769⟩,(R (R Z4122 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4591 u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u56 Z1208 56),(R Z5543 u103 103),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2211,(R (R Z6492 u64 64) u88 88),Z2211,Z2211⟩,⟨Z3051,Z7553,Z3051,Z3051⟩⟩,⟨⟨(R u65 Z446 65),Z5192,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1475 29),Z5741,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2361 109),Z6694,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3339,Z7785,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5268 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1755 98),Z6080,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2557 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3729⟩,⟨⟨(R u28 Z1007 28),Z5376,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u98 Z1951 98),Z6270,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2828,Z7311,Z2828,Z2828⟩,(R (R Z4211 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4314,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1088 93),Z5434,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2032,Z6380,Z2032,Z2032⟩,⟨Z2893,Z7370,Z2893,Z2893⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z5072 u15 15) u79 79),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1327,Z5606,Z1327,Z1327⟩,⟨Z2242,Z6604,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7612,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z510,(R (R (R Z5214 u15 15) u79 79) u103 103),Z510,Z510⟩,⟨(R u29 Z1502 29),Z5964,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6778 u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3489,Z7818,Z3489,Z3489⟩⟩,⟨⟨Z931,(R (R Z5298 u15 15) u79 79),Z931,Z931⟩,⟨(R (R Z1814 u97 97) u103 103),Z6140,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2615 113),Z7093,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4429,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),Z5462,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2110 109),Z6424,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2984 124),Z7493,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z293,(R Z5107 u103 103),Z293,Z293⟩,⟨Z1375,(R Z5664 u103 103),Z1375,Z1375⟩,⟨Z2279,Z6636,Z2279,Z2279⟩,⟨(R Z3234 u64 64),(R Z7662 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5234 u15 15) u79 79),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1534 93),Z6004,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2497 49),(R Z6823 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3582,(R Z7848 u64 64),Z3582,Z3582⟩⟩,⟨⟨Z972,Z5327,Z972,Z972⟩,⟨(R u98 Z1845 98),Z6184,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2720 113),Z7165,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4514,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,Z5502,Z1187,Z1187⟩,⟨(R u98 Z2177 98),(R Z6468 u88 88),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u124 Z3029 124),Z7533,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5155,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5709 u103 103),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2320 109),Z6668,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3302 124),(R (R Z7684 u64 64) u88 88),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z5252 u15 15) u79 79),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1606,Z6038,Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6870,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3651⟩,⟨⟨Z995,Z5354,Z995,Z995⟩,⟨Z1864,(R Z6232 u64 64),Z1864,Z1864⟩,⟨Z2779,(R (R Z7237 u64 64) u88 88),Z2779,Z2779⟩,Z4142⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4630 u103 103),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u56 Z1216 56),(R Z5561 u103 103),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2220,Z6574,Z2220,Z2220⟩,⟨(R u124 Z3083 124),Z7559,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z5196 u15 15) u79 79),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1486 93),(R Z5767 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),(R Z6708 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3359,(R Z7793 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5275 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6088,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2577 49),Z7017,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3756⟩,⟨⟨Z1019,Z5385,Z1019,Z1019⟩,⟨(R u98 Z1961 98),Z6278,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7318,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R (R (R Z4223 u15 15) u79 79) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4247 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1038 u88 88),Z5406,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u98 Z1968 98),(R Z6292 u64 64),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u56 Z2843 56),(R Z7334 u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5059 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),Z5587,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2230,Z6584,Z2230,Z2230⟩,⟨(R u124 Z3092 124),(R Z7571 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z478,(R (R Z5201 u15 15) u79 79),Z478,Z478⟩,⟨(R u93 Z1491 93),(R Z5826 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2393 45),Z6755,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3385,Z7800,Z3385,Z3385⟩⟩,⟨⟨Z905,(R (R Z5283 u15 15) u79 79),Z905,Z905⟩,⟨Z1770,(R Z6100 u64 64),Z1770,Z1770⟩,⟨(R u49 Z2588 49),Z7055,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4334,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,Z5441,Z1111,Z1111⟩,⟨(R u56 Z2042 56),Z6390,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2942,Z7379,Z2942,Z2942⟩⟩,⟨⟨Z281,Z5081,Z281,Z281⟩,⟨Z1353,Z5616,Z1353,Z1353⟩,⟨(R u12 Z2251 12),Z6614,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7625,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z538 u15 15),(R (R Z5221 u15 15) u79 79),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1507 29),Z5978,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2476 80),Z6800,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3500,Z7825,Z3500,Z3500⟩⟩,⟨⟨Z941,(R (R Z5312 u15 15) u79 79),Z941,Z941⟩,⟨Z1824,Z6154,Z1824,Z1824⟩,⟨(R Z2652 u60 60),(R Z7106 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3847⟩⟩,⟨⟨⟨Z88,Z4445,Z88,Z88⟩,⟨Z1154,Z5474,Z1154,Z1154⟩,⟨(R u109 Z2128 109),Z6434,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2989,(R Z7503 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z5122,(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨Z1403,Z5674,Z1403,Z1403⟩,⟨(R u45 Z2302 45),Z6648,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3258,(R Z7668 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R Z5239 u15 15) u79 79) u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1555 29),Z6014,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z6850,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩,⟨⟨Z983,Z5334,Z983,Z983⟩,⟨Z1850,Z6204,Z1850,Z1850⟩,⟨(R u56 Z2746 56),Z7183,(R u56 Z2746 56),(R u56 Z2746 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4546,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),(R Z5524 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2189,(R Z6478 u88 88),Z2189,Z2189⟩,⟨(R u124 Z3034 124),Z7542,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5166 u103 103),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z5726 u103 103),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2325 109),Z6681,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,(R Z7775 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z5259 u15 15) u79 79),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6054 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6947 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3680⟩,⟨⟨(R u28 Z1000 28),Z5362,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u109 Z1906 109),(R Z6246 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2784 u120 120),(R Z7282 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R (R Z4199 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4262,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),(R Z5423 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1984,(R Z6356 u88 88),Z1984,Z1984⟩,⟨(R u56 Z2850 56),(R Z7339 u88 88),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5063 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z5593,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2235,Z6592,Z2235,Z2235⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7576 u88 88),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z502,(R (R Z5207 u15 15) u79 79),Z502,Z502⟩,⟨(R u93 Z1495 93),(R Z5837 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),(R Z6763 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3451,Z7804,Z3451,Z3451⟩⟩,⟨⟨Z921,(R (R (R Z5287 u15 15) u79 79) u103 103),Z921,Z921⟩,⟨Z1789,Z6118,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z7082,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4350,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,Z5448,Z1127,Z1127⟩,⟨Z2067,(R Z6402 u88 88),Z2067,Z2067⟩,⟨(R Z2970 u60 60),(R Z7387 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z286 72),Z5092,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1357 u92 92),(R Z5630 u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2263 u60 60),Z6622,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3206,(R Z7654 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z5225 u15 15) u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1527 93),Z5993,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2480 80),Z6811,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3506,Z7833,Z3506,Z3506⟩⟩,⟨⟨Z960,Z5317,Z960,Z960⟩,⟨Z1828,(R Z6166 u64 64),Z1828,Z1828⟩,⟨(R u124 Z2669 124),(R Z7116 u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4466,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1165,(R Z5486 u103 103),Z1165,Z1165⟩,⟨(R (R Z2157 u34 34) u46 46),Z6444,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z2997,(R Z7507 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u72 Z332 72),Z5138,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1407 u92 92),(R Z5682 u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2313 109),Z6654,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3263,(R Z7673 u88 88),Z3263,Z3263⟩⟩,⟨⟨Z618,(R (R Z5245 u15 15) u79 79),Z618,Z618⟩,⟨(R u29 Z1568 29),Z6022,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z6857,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3619⟩,⟨⟨Z988,Z5342,Z988,Z988⟩,⟨Z1854,Z6212,Z1854,Z1854⟩,⟨Z2751,Z7206,Z2751,Z2751⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4570,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1200,Z5536,Z1200,Z1200⟩,⟨Z2199,(R Z6486 u88 88),Z2199,Z2199⟩,⟨Z3043,Z7546,Z3043,Z3043⟩⟩,⟨⟨(R u65 Z434 65),Z5177,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z5732,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),(R Z6686 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3333,(R Z7781 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5263 u15 15) u79 79),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u98 Z1750 98),Z6074,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6953,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3710⟩,⟨⟨(R u28 Z1004 28),Z5368,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1940,Z6264,Z1940,Z1940⟩,⟨(R u56 Z2796 56),(R Z7291 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R (R Z4207 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4294,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z5431,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2001,Z6374,Z2001,Z2001⟩,⟨(R u56 Z2859 56),Z7363,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z265,(R (R Z5067 u15 15) u79 79),Z265,Z265⟩,⟨(R u28 Z1321 28),Z5601,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2239,(R Z6599 u64 64),Z2239,Z2239⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7605,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5211 u15 15) u79 79),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1499 93),Z5956,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6771,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3456,(R Z7811 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z927,(R (R Z5293 u15 15) u79 79),Z927,Z927⟩,⟨Z1811,Z6134,Z1811,Z1811⟩,⟨(R u113 Z2612 113),Z7088,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4390 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,Z5457,Z1140,Z1140⟩,⟨(R (R Z2077 u103 103) u120 120),Z6418,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2978,(R Z7394 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z290,Z5100,Z290,Z290⟩,⟨(R u28 Z1368 28),Z5654,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2273,Z6630,Z2273,Z2273⟩,⟨Z3211,(R (R Z7659 u64 64) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z5229 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1531 93),Z6000,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),(R Z6820 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3540,Z7844,Z3540,Z3540⟩⟩,⟨⟨Z969,Z5322,Z969,Z969⟩,⟨Z1838,Z6178,Z1838,Z1838⟩,⟨(R u113 Z2713 113),Z7154,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4506,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1172,Z5497,Z1172,Z1172⟩,⟨(R u98 Z2170 98),(R Z6462 u88 88),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3023 u60 60),(R (R Z7511 u64 64) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u72 Z383 72),Z5142,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1411 u92 92),Z5696,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2317 109),Z6662,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3296 124),(R Z7679 u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5249 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z6030,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6865,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3645⟩,⟨⟨Z992,Z5351,Z992,Z992⟩,⟨(R u98 Z1858 98),Z6224,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2770,(R Z7231 u88 88),Z2770,Z2770⟩,(R (R Z4123 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4595,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u56 Z1210 56),Z5545,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2212,Z6570,Z2212,Z2212⟩,⟨(R u124 Z3079 124),Z7554,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5193 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1483 29),Z5745,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2362 109),Z6696,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3351,(R Z7786 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1756 98),Z6082,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z7008 u64 64),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3735⟩,⟨⟨Z1008,Z5377,Z1008,Z1008⟩,⟨(R u98 Z1956 98),Z6272,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2831,Z7312,Z2831,Z2831⟩,(R (R Z4213 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4318,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1091,(R Z5435 u103 103),Z1091,Z1091⟩,⟨(R u56 Z2033 56),Z6382,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u49 Z2895 49),Z7375,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z270 u8 8),Z5074,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1341,(R Z5609 u103 103),Z1341,Z1341⟩,⟨Z2243,Z6606,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7614,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z5215 u15 15) u79 79),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1503 29),Z5966,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6793,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3491,Z7819,Z3491,Z3491⟩⟩,⟨⟨Z932,(R (R Z5301 u15 15) u79 79),Z932,Z932⟩,⟨(R Z1815 u97 97),Z6142,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2616 113),(R Z7094 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4430,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1145 u88 88),Z5463,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2115 109),Z6426,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2985 124),Z7494,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z298,Z5109,Z298,Z298⟩,⟨Z1380,Z5667,Z1380,Z1380⟩,⟨(R u124 Z2280 124),Z6638,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R Z3235 u64 64),(R Z7663 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5235 u15 15) u79 79),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1535 93),Z6006,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2502 49),(R Z6824 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3589⟩,⟨⟨Z979,Z5328,Z979,Z979⟩,⟨(R u98 Z1846 98),(R Z6186 u88 88),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2731,(R Z7169 u64 64),Z2731,Z2731⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4515,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1191,(R Z5513 u103 103),Z1191,Z1191⟩,⟨(R u98 Z2179 98),(R Z6470 u88 88),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u124 Z3030 124),(R Z7538 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5156,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u28 Z1418 28),(R Z5717 u103 103),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2321 109),(R Z6672 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3303 124),Z7769,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z5253 u15 15) u79 79),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6040,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6873 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3656⟩,⟨⟨Z996,Z5356,Z996,Z996⟩,⟨Z1869,Z6238,Z1869,Z1869⟩,⟨Z2780,(R Z7264 u64 64),Z2780,Z2780⟩,Z4150⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4651,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u56 Z1219 56),Z5575,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2223,Z6576,Z2223,Z2223⟩,⟨(R u124 Z3084 124),(R Z7560 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z466,(R (R Z5197 u15 15) u79 79),Z466,Z466⟩,⟨(R u93 Z1487 93),Z5777,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,(R Z6712 u64 64),Z2382,Z2382⟩,⟨Z3372,(R Z7795 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5276 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6092,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2578 49),(R Z7021 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3758⟩,⟨⟨Z1025,Z5388,Z1025,Z1025⟩,⟨(R u98 Z1962 98),Z6280,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7319 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R (R Z4227 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31944 ok31944)
