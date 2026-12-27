import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s39453 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 134153707094086) (lf 57349)) (node (lf 48932092846089) (lf 900818892459933748) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 918820091528314908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 85222218383382) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 13355835527) (lf 3211601) (lf 882806687403638840) (lf 13355835527)) (node (lf 88255274414891845003001860) (lf 7379400270195359711248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 7379481348182792060968) (lf 12953559221) (lf 12953559221)) (node (lf 140752589652184) (lf 127553751547984) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 95118293082253) (lf 684626312694005776) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447385737) (lf 963849490866536464) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503909063) (lf 819750795330633774) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 6051207673089068548108) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944596496403) (lf 1008892084880957468) (lf 15944596496403) (lf 15944596496403)) (node (lf 1369119578441187344) (lf 7896071238244798824472) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 130306960629901) (lf 8265105225299742343240) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577781943) (lf 9002983966861419020308) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204359) (lf 3260709) (lf 134155988795496) (lf 1204359)) (node (lf 972861642219094152) (lf 1008906378532118582) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825639449) (lf 6715389548831227346974) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509721) (lf 16375513115) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 84122371432583) (lf 3539291) (lf 1153056756886061112) (lf 84122371432583)) (node (lf 30239724216359) (lf 6641584550441164013584) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575583) (lf 7527172394363048755240) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 5534662808028219293704) (lf 1876131) (lf 1876131))) (node (node (lf 9961448974183116652550) (lf 918813493921603600) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1417261) (lf 6346391613663047041048) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 8265105211006091182126) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429720636300764741676) (lf 828739302619283468) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 99516339626117) (lf 963857187447791646) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864341) (lf 7084261378811794538524) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 85221278859272) (lf 53331750363153) (lf 53331750363153)) (node (lf 208914994790492) (lf 8560027923010472411158) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 8560036937906308562980) (lf 4630618117)) (node (lf 85837127663780156267462668) (lf 963880277192015939) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864792845495992472) (lf 7084360459103108497438) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 882796796832153638) (lf 1810635) (lf 1810635))) (node (node (lf 6198790635083801870468) (lf 3309929) (lf 9002983994349209714758) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 6641611572038928285712) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140750441906360) (lf 7379508371979579588652) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693637) (lf 135249057988616) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745222791) (lf 810731500307120152) (lf 11745222791) (lf 11745222791)) (node (lf 846771849111306380) (lf 7895963151853741735960) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502109321) (lf 7896125296833490157620) (lf 119310502109321) (lf 119310502109321)) (node (lf 1933544) (lf 118756785979406) (lf 1933544) (lf 1933544))) (node (node (lf 84023517546408279848181766) (lf 810742501865848876) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424759956) (lf 7379472334386467536924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 85221547294732) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3187075) (lf 135250937036836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 8560181053094384680996) (lf 1006706695)) (node (lf 855771350710796430) (lf 6198790635077291409424) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564827) (lf 8265006123018195828766) (lf 1564827) (lf 1564827)) (node (lf 761885) (lf 891820488761327684) (lf 761885) (lf 761885))) (node (node (lf 24740957921293) (lf 3375481) (lf 24740957921293) (lf 24740957921293)) (node (lf 7046766629) (lf 7379517363785671557136) (lf 7046766629) (lf 7046766629)) (node (lf 112713432342661) (lf 900814489111822380) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 8560172030501967134728) (lf 1892455) (lf 1892455))) (node (node (lf 79724123619464) (lf 783715955829489692) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015105872015) (lf 7895990173451506008088) (lf 105015105872015) (lf 105015105872015)) (node (lf 42336231399437) (lf 1008906378532257846) (lf 42336231399437) (lf 42336231399437)) (node (lf 958517) (lf 9002758783581515202574) (lf 958517) (lf 958517))) (node (node (lf 6715326495144419672198) (lf 819750800632234030) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407757334) (lf 810733700471226396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 828747553519894548) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260681) (lf 129754720993336) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 90119) (lf 3391773) (lf 15570108496) (lf 90119)) (node (lf 10330573028832560971784) (lf 98961684193332) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772813337) (lf 8265105201110486532124) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401673) (lf 12348489755) (lf 5973401673) (lf 5973401673))) (node (node (lf 7305658333200028598407) (lf 3375445) (lf 972878680488017976) (lf 7305658333200028598407)) (node (lf 125905692598437) (lf 8264843985735028801552) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058205) (lf 7084360464600666636328) (lf 12685058205) (lf 12685058205)) (node (lf 17181712600) (lf 135250333057104) (lf 17181712600) (lf 17181712600))) (node (node (lf 112710479093893) (lf 711647910458277904) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044928033423917192) (lf 6198808653873847435288) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120453701) (lf 864786791604420654) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257865) (lf 107761535320076) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801155093) (lf 783715955963707422) (lf 46732801155093) (lf 46732801155093)) (node (lf 92487031301390908245950482) (lf 7896107267041817853976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1062970472097464460) (lf 1008923970718318676) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986913369) (lf 101165136543766) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1335435) (lf 3211559) (lf 134156257230956) (lf 1335435)) (node (lf 972878684850651272) (lf 918839888039215168) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 3825541145) (lf 774706002963824670) (lf 3825541145) (lf 3825541145)) (node (lf 123159866687640) (lf 2097179) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 110511187370119) (lf 3440993) (lf 972885277557784644) (lf 110511187370119)) (node (lf 88859811084653856798556166) (lf 756683907872915472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564855) (lf 8265060171711282511912) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 81372987424776) (lf 1892515) (lf 1892515))) (node (node (lf 9731956875) (lf 1008895936393117712) (lf 9731956875) (lf 9731956875)) (node (lf 4094009381) (lf 7084261376612771282968) (lf 4094009381) (lf 4094009381)) (node (lf 57730333810761) (lf 7896026217641687826484) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676941) (lf 972854491232206860) (lf 15906676941) (lf 15906676941))) (node (node (lf 810731505810817156) (lf 878296496611885096) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593222676) (lf 7895918118056491204636) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 698139315498287116) (lf 1728595) (lf 1728595)) (node (lf 1711431637323710524) (lf 140747555340310) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 9463472261) (lf 3522871) (lf 1153012775078117412) (lf 9463472261)) (node (lf 990895282651873428) (lf 963882476215304259) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499763) (lf 7896017198347805163550) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 1044926383417786406) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793767399558) (lf 3244397) (lf 1098997064119550032) (lf 7379454317793767399558)) (node (lf 2751782949) (lf 7527055287578597376016) (lf 2751782949) (lf 2751782949)) (node (lf 680003) (lf 8264952087519248678956) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 7231871349203642138632) (lf 6778560549) (lf 6778560549))) (node (node (lf 9346855575561) (lf 864774695835664408) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709974640019669132) (lf 6715389545532692463640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 972888033719779464) (lf 8265105214304626065460) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1990771) (lf 134149948997646) (lf 1990771) (lf 1990771))) (node (node (lf 87421443301511) (lf 864785690951942188) (lf 87421443301511) (lf 87421443301511)) (node (lf 1499191) (lf 8264916049926136627228) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 10403037198) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3260675) (lf 118758396592166) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543626759) (lf 3162439) (lf 9076770951952484466724) (lf 1543626759)) (node (lf 303139) (lf 7084234350616960499728) (lf 303139) (lf 303139)) (node (lf 855787295240175770) (lf 918821191039942686) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123160135041180) (lf 1062957274601717828) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 42334217805837) (lf 3539321) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825541129) (lf 8264961079325340647440) (lf 3825541129) (lf 3825541129)) (node (lf 8412634141899923931268) (lf 8265060173910305767468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 9002902895471056437256) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731932296) (lf 810733699330375708) (lf 9731932296) (lf 9731932296)) (node (lf 104465350082702) (lf 7379508360984463310872) (lf 104465350082702) (lf 104465350082702)) (node (lf 59928551661581) (lf 7896107289032050409536) (lf 59928551661581) (lf 59928551661581)) (node (lf 134706416615604) (lf 140747018715150) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7896026205551489900678) (lf 900827139535339566) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107859607) (lf 7379517370382741323804) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 972862741596012564) (lf 135804116164807) (lf 135804116164807)) (node (lf 3195149) (lf 17181376568) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548883) (lf 3359007) (lf 16509747280) (lf 548883)) (node (lf 101715094462601) (lf 1008905279020490804) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543159) (lf 6715371534432717832222) (lf 4362543159) (lf 4362543159)) (node (lf 53332287332377) (lf 13288128539) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 40133852274697) (lf 3359063) (lf 1107986671322398776) (lf 40133852274697)) (node (lf 125906229502117) (lf 6641539514444890226704) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 7379517376979811090472) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 1062977065811017832) (lf 876647) (lf 876647))) (node (node (lf 7526974222789667537028) (lf 878296495001272336) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154485291) (lf 6715317487938654404632) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852103) (lf 900815588623450158) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638012073) (lf 129751768203276) (lf 15638012073) (lf 15638012073))) (node (node (lf 83418980732527781374738436) (lf 864780749256523806) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 963853888913047576) (lf 12282388627) (lf 12282388627)) (node (lf 1654982) (lf 10402988040) (lf 1654982) (lf 1654982)) (node (lf 7986683961) (lf 134150485868566) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 2097262) (lf 7158066364012550996100)) (node (lf 1286299) (lf 963875879145463872) (lf 1286299) (lf 1286299)) (node (lf 106115288719529) (lf 6715398556030482104350) (lf 106115288719529) (lf 106115288719529)) (node (lf 778333) (lf 891802896575283236) (lf 778333) (lf 778333))) (node (node (lf 110510650499205) (lf 3539297) (lf 8560262135479863541828) (lf 110510650499205)) (node (lf 96218610196615) (lf 6641602564839673528336) (lf 96218610196615) (lf 96218610196615)) (node (lf 1581121) (lf 7084333445201925619756) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 107761266884616) (lf 1990851) (lf 1990851))) (node (node (lf 96217938927759) (lf 734173610880778264) (lf 96217938927759) (lf 96217938927759)) (node (lf 59926403915789) (lf 7895918115857467949080) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877768) (lf 864790090139303988) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 201218077835366) (lf 81373390077966) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 17044108140563) (lf 864783498371137576) (lf 17044108140563) (lf 17044108140563)) (node (lf 103916265447589) (lf 6641584557038233780252) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 747682759690207244) (lf 16309182611) (lf 16309182611)) (node (lf 17181884606) (lf 107763145932836) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 8560118002699601379364) (lf 10000375941)) (node (lf 34636696838159) (lf 117658683621460) (lf 34636696838159) (lf 34636696838159)) (node (lf 417835) (lf 7527091324072197799966) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 140748629696550) (lf 6510321741) (lf 6510321741))) (node (node (lf 5033287691) (lf 3211631) (lf 140753863868496) (lf 5033287691)) (node (lf 3825541159) (lf 6715425569931664982032) (lf 3825541159) (lf 3825541159)) (node (lf 1728707) (lf 7896026213243641315372) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 7231952413996934955016) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898505) (lf 83568521404440) (lf 44531361898505) (lf 44531361898505)) (node (lf 3154468879) (lf 774702704428941336) (lf 3154468879) (lf 3154468879)) (node (lf 1679563) (lf 8265006136212335362102) (lf 1679563) (lf 1679563)) (node (lf 16577880275) (lf 6789140487533087719438) (lf 16577880275) (lf 16577880275))) (node (node (lf 118207768879239) (lf 918841537910636588) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772698647) (lf 7527055294175667142684) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 85221681266702) (lf 48934106488855) (lf 48934106488855)) (node (lf 3416479) (lf 134151559610406) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 828753596270444582) (lf 4764917767)) (node (lf 1351843) (lf 7895891089861657165840) (lf 1351843) (lf 1351843)) (node (lf 4362575901) (lf 1008893184392724510) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 1107993270875504708) (lf 1843297) (lf 1843297))) (node (node (lf 86321394720907) (lf 3391869) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716168335525) (lf 8265006115321614434320) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027664485213765386246) (lf 7084360467899201519662) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798663) (lf 1098953083654373384) (lf 7986798663) (lf 7986798663))) (node (node (lf 82814444134824463330082835) (lf 864776894858919964) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3154485265) (lf 8264952076524132401176) (lf 3154485265) (lf 3154485265)) (node (lf 100344827939109294114947084) (lf 8265060184905422045248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443539636) (lf 101165002326036) (lf 16443539636) (lf 16443539636))) (node (node (lf 31337759301653) (lf 95663149309998) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968418967) (lf 7527136358968959959068) (lf 135801968418967) (lf 135801968418967)) (node (lf 972895731106496662) (lf 140747891441684) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3244303) (lf 129755526299716) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 14496415832) (lf 1204357)) (node (lf 119307280490633) (lf 100066497560630) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953542185) (lf 7895963155152276619294) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287234073) (lf 14496784472) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 79791760605864921497911300) (lf 3359067) (lf 1153049060304551992) (lf 79791760605864921497911300)) (node (lf 8412490009117514285188) (lf 7895918111459421437968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309023) (lf 7527136365566029725736) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 135250333057134) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980976582788) (lf 864780748316999696) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11745452171) (lf 702645110390882328) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 7896125293534955274286) (lf 48933166964745) (lf 48933166964745)) (node (lf 129758144315562) (lf 17181016076) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 99516339626131) (lf 918823944785068062) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638579237) (lf 6346391615862070296604) (lf 31339638579237) (lf 31339638579237)) (node (lf 13557612686) (lf 882790748243132424) (lf 13557612686) (lf 13557612686)) (node (lf 7047159865) (lf 6789140491931134230550) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2483101701) (lf 3309873) (lf 6789149506826970382372) (lf 2483101701)) (node (lf 1286173) (lf 918844280247222339) (lf 1286173) (lf 1286173)) (node (lf 106115288703129) (lf 783713202218582046) (lf 106115288703129) (lf 106115288703129)) (node (lf 778323) (lf 90170356252708) (lf 778323) (lf 778323))) (node (node (lf 92919001391241) (lf 3178857) (lf 1098986069003452484) (lf 92919001391241)) (node (lf 100617059360903) (lf 7527046280379342618640) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 7895990184446622285868) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 127552476479496) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671480971) (lf 774702703288090648) (lf 10671480971) (lf 10671480971)) (node (lf 130303739125901) (lf 6715371531134182948888) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906183) (lf 900818887158333492) (lf 128107668906183) (lf 128107668906183)) (node (lf 201218077802542) (lf 91268994875406) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 47832447000599) (lf 92369916166184) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996881045) (lf 6420241642551826022428) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 85221547048972) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105537) (lf 127554355527716) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 8560172045895129923620) (lf 13221666949)) (node (lf 10551960982613777399830) (lf 1008923975214694486) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548459) (lf 7379562407478526738462) (lf 1548459) (lf 1548459)) (node (lf 761941) (lf 972878680487821339) (lf 761941) (lf 761941))) (node (node (lf 13624270987) (lf 3342703) (lf 1099008059236008044) (lf 13624270987)) (node (lf 57728185999399) (lf 810727103401459728) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926090784102505085681668) (lf 864785692092792876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 8707691939896383438856) (lf 16443547845) (lf 16443547845))) (node (node (lf 5435957261) (lf 734173611149213724) (lf 5435957261) (lf 5435957261)) (node (lf 7449468943) (lf 6715398552731947221016) (lf 7449468943) (lf 7449468943)) (node (lf 1663115) (lf 8265042165009354391606) (lf 1663115) (lf 1663115)) (node (lf 958579) (lf 738668411596603406) (lf 958579) (lf 958579))) (node (node (lf 118209782145171) (lf 963864884029186092) (lf 118209782145171) (lf 118209782145171)) (node (lf 93694038668630720082395158) (lf 6715425576528734748700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 698140415546802196) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3383707) (lf 108863999754296) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 91266847735846) (lf 11208302727)) (node (lf 1351717) (lf 6346382602065745772560) (lf 1351717) (lf 1351717)) (node (lf 499765) (lf 7527046293573482151976) (lf 499765) (lf 499765)) (node (lf 1585320401457348696) (lf 1062958374113345606) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112710479093899) (lf 3506557) (lf 112710479093899) (lf 112710479093899)) (node (lf 128105521160359) (lf 8265042144118633463824) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430052551) (lf 8264952088618760306734) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 9003056017858387312648) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013723795) (lf 85767544659996) (lf 12013723795) (lf 12013723795)) (node (lf 4362444841) (lf 8264961083723387158552) (lf 4362444841) (lf 4362444841)) (node (lf 130305886871693) (lf 918844280784126024) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880279) (lf 134150351650836) (lf 16577880279) (lf 16577880279))) (node (node (lf 48932092846103) (lf 819754099167117364) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925158) (lf 7527172387765978988572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 882790749182656534) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 13288210502) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 135253218738246) (lf 90117)) (node (lf 10330428896601853558792) (lf 918833290969448500) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515577) (lf 7896125283639350624284) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 1098963531296833558) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 11208417415) (lf 3244369) (lf 7969876246530466807864) (lf 11208417415)) (node (lf 88255274414894044026257412) (lf 7526974222785304559632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 783718699776720936) (lf 12953559213) (lf 12953559213)) (node (lf 15101296856) (lf 129752774836304) (lf 15101296856) (lf 15101296856))) (node (node (lf 112710479126669) (lf 734172510832263184) (lf 112710479126669) (lf 112710479126669)) (node (lf 128105521160329) (lf 1008885487811330064) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430036103) (lf 8264961095818015064110) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 90169349013516) (lf 1908841) (lf 1908841))) (node (node (lf 15944596496389) (lf 1008913529384468508) (lf 15944596496389) (lf 15944596496389)) (node (lf 1369129474180055056) (lf 8265006119719660945432) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 1062970472097464516) (lf 963882476215369804) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577650871) (lf 1153055654958497812) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335431) (lf 3309861) (lf 135255500439656) (lf 1335431)) (node (lf 972878684850667668) (lf 1008913531129298998) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953443865) (lf 7084324430306089467934) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311441666201) (lf 16375832692) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 92918464454791) (lf 3318163) (lf 891820483728162884) (lf 92918464454791)) (node (lf 30239724199943) (lf 6715371526736136437776) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581247) (lf 900812290088566824) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 78074452492296) (lf 1925351) (lf 1925351))) (node (node (lf 9961448981879765196806) (lf 918841536031588368) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3020251173) (lf 6420178589958019465240) (lf 3020251173) (lf 3020251173)) (node (lf 57730333745221) (lf 7084369478396991160372) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726093) (lf 7969822179145682452492) (lf 15906726093) (lf 15906726093))) (node (node (lf 6641530511650192507012) (lf 1008895937332641822) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64324987297813) (lf 7379409283991684235292) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513262256791060552) (lf 1098963530357309448) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 208914994790460) (lf 738672809643114518) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 747687705479266340) (lf 2483200005)) (node (lf 103914386137229) (lf 112161125466188) (lf 103914386137229) (lf 103914386137229)) (node (lf 864792845495894168) (lf 7379508364282998194206) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810587) (lf 891803996086911014) (lf 1810587) (lf 1810587))) (node (node (lf 7379382255801213173892) (lf 3342697) (lf 1153040265150922822) (lf 7379382255801213173892)) (node (lf 8486322021408760414342) (lf 6715398548333900709904) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 7527082324569524437036) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 17180983304) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745353871) (lf 819744752580083736) (lf 11745353871) (lf 11745353871)) (node (lf 1062952877763674276) (lf 8264898033328603856920) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595131529) (lf 8265060178308352278580) (lf 128106595131529) (lf 128106595131529)) (node (lf 2097388) (lf 127552879132686) (lf 2097388) (lf 2097388))) (node (node (lf 87421443301523) (lf 810742495423397932) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 7527046286976412385308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 1098963530625744908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3195139) (lf 17181212708) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3227973) (lf 9076689887159191650340) (lf 1543577607)) (node (lf 87421510402190) (lf 6420151563962208682000) (lf 87421510402190) (lf 87421510402190)) (node (lf 1466539) (lf 900806792530427934) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 107762542051396) (lf 15101305037) (lf 15101305037))) (node (node (lf 42333143965709) (lf 3408249) (lf 42333143965709) (lf 42333143965709)) (node (lf 31338833158153) (lf 7527091316375616405520) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907571875973) (lf 8265042159511796252716) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 9002893888271801679880) (lf 7449944167) (lf 7449944167))) (node (node (lf 79724123619464) (lf 783712101566103580) (lf 79724123619464) (lf 79724123619464)) (node (lf 855780147877691534) (lf 8264925054926368129048) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162629) (lf 8265105215404137693238) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852433461) (lf 1153012773601722382) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 864786796906020910) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957927) (lf 7896017197248293535772) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 882790749048438804) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293449) (lf 12348932152) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155655) (lf 3440925) (lf 15838576720) (lf 155655)) (node (lf 84122774184073) (lf 963869287243235380) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825655861) (lf 6346436652957855711262) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 12349300792) (lf 5973401625) (lf 5973401625))) (node (node (lf 1122313) (lf 3391829) (lf 1044936275599687736) (lf 1122313)) (node (lf 99517145063557) (lf 6198817656675055681552) (lf 99517145063557) (lf 99517145063557)) (node (lf 12684992669) (lf 7379508369780556333096) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 17181139024) (lf 843877) (lf 843877))) (node (node (lf 112711552835717) (lf 756694357259911184) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044936279962468488) (lf 6346382606463792283672) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166964805) (lf 7896071250339426730030) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257833) (lf 9395896332) (lf 15638257833) (lf 15638257833))) (node (node (lf 46731190509573) (lf 810737553727979550) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282405043) (lf 8265042148516679974936) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 698134917183275016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913337) (lf 108861718052886) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1597579) (lf 3227943) (lf 135255768875116) (lf 1597579)) (node (lf 237595) (lf 918839882200670272) (lf 237595) (lf 237595)) (node (lf 106115288719541) (lf 7895981169550786134046) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311374549144) (lf 747687708499165220) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 110512261111943) (lf 3473761) (lf 1044942872669454404) (lf 110512261111943)) (node (lf 88859811120682653817520134) (lf 7895963147455695224848) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819226783) (lf 1008898681950863400) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 90169080578056) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365063) (lf 1008885487811190800) (lf 87420906365063) (lf 87420906365063)) (node (lf 3020201997) (lf 7379409281792660979736) (lf 3020201997) (lf 3020201997)) (node (lf 48933703852041) (lf 8264961099116549947444) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 140746884251660) (lf 15906676909) (lf 15906676909))) (node (node (lf 810733704834072708) (lf 783718705078321192) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973740197) (lf 8264852999531353325596) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 698140415009931276) (lf 5839167571) (lf 5839167571)) (node (lf 17249001663) (lf 9002983967960930648086) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 7231952429390097743908) (lf 10000343173)) (node (lf 990895282651873420) (lf 1008918477656555596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499739) (lf 8264952079822667284510) (lf 499739) (lf 499739)) (node (lf 120960373571738) (lf 1062940781927301158) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 7379454317793767399556) (lf 3309933) (lf 1108004263508508752) (lf 7379454317793767399556)) (node (lf 31338833174565) (lf 783705505637187600) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 7084369473998944649260) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 7305658325498614562824) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140973581) (lf 900803493190197272) (lf 1140973581) (lf 1140973581)) (node (lf 1062952877763625100) (lf 7084324427007554584600) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044945627757707400) (lf 7379562420672666271798) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577896691) (lf 135249460641806) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985504407) (lf 878307491996762156) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772796967) (lf 6641611578635998052380) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 738675560569667598) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 127554489745446) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3211591) (lf 9003074047650059616292) (lf 2617368583)) (node (lf 319523) (lf 7379382255796850196496) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 7896125284738862252062) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 107762542297156) (lf 6510338135) (lf 6510338135))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046897705) (lf 7527136352371890192400) (lf 7046897705) (lf 7046897705)) (node (lf 1026930679425286276) (lf 1008900880974118956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986864231) (lf 1153030365385375752) (lf 7986864231) (lf 7986864231))) (node (node (lf 1204243) (lf 819744752848519196) (lf 1204243) (lf 1204243)) (node (lf 104465350049934) (lf 7527082313574408159256) (lf 104465350049934) (lf 104465350049934)) (node (lf 100344827939109294114947140) (lf 8265042170506912530496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443654324) (lf 82473304375316) (lf 16443654324) (lf 16443654324))) (node (node (lf 7896026205551422750854) (lf 918829992434565166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 7527091322972686172188) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 1044920335634071572) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 13153992772) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 2097232) (lf 77978150488493595035746308)) (node (lf 119307280507017) (lf 864791194952532022) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339772715033) (lf 7084306415907579953182) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973385289) (lf 13288824902) (lf 5973385289) (lf 5973385289))) (node (node (lf 40134926016521) (lf 3408215) (lf 140749837041720) (lf 40134926016521)) (node (lf 125906229436549) (lf 6715326490739862650896) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 7527091329569755938856) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 127553751597160) (lf 843843) (lf 843843))) (node (node (lf 7527046280383705464964) (lf 783715955024183312) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745468587) (lf 7084252369413516525592) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 7896107279136445759534) (lf 57729796874311) (lf 57729796874311)) (node (lf 1049465172316979368) (lf 9396142092) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980840614172431630340) (lf 864777994370547742) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308953267) (lf 1008889885857841176) (lf 16308953267) (lf 16308953267)) (node (lf 13557612686) (lf 738675560167014408) (lf 13557612686) (lf 13557612686)) (node (lf 7852597337) (lf 135249997512726) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1089541) (lf 3178801) (lf 135256305746036) (lf 1089541)) (node (lf 1302683) (lf 1008911880586788928) (lf 1302683) (lf 1302683)) (node (lf 106115288719513) (lf 7084333437505344225310) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 972867689868099620) (lf 761939) (lf 761939))) (node (node (lf 92919001325701) (lf 3162467) (lf 8707836088069808390212) (lf 92919001325701)) (node (lf 127005338443943) (lf 6715389541134645952528) (lf 127005338443943) (lf 127005338443943)) (node (lf 1441187619047702584) (lf 7379481350381815316524) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 108860778528776) (lf 1990819) (lf 1990819))) (node (node (lf 10671497359) (lf 711652308504789016) (lf 10671497359) (lf 10671497359)) (node (lf 90673421238057828838834188) (lf 8264852997332330070040) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502125765) (lf 7896071253637961613364) (lf 119310502125765) (lf 119310502125765)) (node (lf 1648378493627318318) (lf 82472901722126) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 47830433718291) (lf 900812295390167080) (lf 47830433718291) (lf 47830433718291)) (node (lf 101716973625493) (lf 7084306414808068325404) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089988771729391762) (lf 828747552983023628) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2097342) (lf 108862657576996) (lf 2097342) (lf 2097342)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 9076626836764408348708) (lf 11074117765)) (node (lf 52228882882575) (lf 117653516222531) (lf 52228882882575) (lf 52228882882575)) (node (lf 11584834534455200006170) (lf 819741999237611550) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 794717) (lf 882806692436803640) (lf 794717) (lf 794717))) (node (node (lf 9597722763) (lf 3244399) (lf 9003056061838852423768) (lf 9597722763)) (node (lf 2751782921) (lf 7084360451406527102992) (lf 2751782921) (lf 2751782921)) (node (lf 1613893) (lf 8264961094718503436332) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 7305739390291907379208) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435957263) (lf 963853888912908312) (lf 5435957263) (lf 5435957263)) (node (lf 7449468971) (lf 7895981166252251250712) (lf 7449468971) (lf 7449468971)) (node (lf 15772262603) (lf 7527172402059630149686) (lf 15772262603) (lf 15772262603)) (node (lf 16577880243) (lf 7231862345302922264590) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782161559) (lf 94568939421740) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508519) (lf 783712102706954268) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 1062934733740933134) (lf 65426915254295) (lf 65426915254295)) (node (lf 3449251) (lf 135251071254566) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 7969822193439333613606) (lf 4765048839)) (node (lf 1368227) (lf 8264825971336519286800) (lf 1368227) (lf 1368227)) (node (lf 532541) (lf 8265105202209998159902) (lf 532541) (lf 532541)) (node (lf 53332690018385) (lf 140750642962500) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95117487743115) (lf 3416479) (lf 95117487743115) (lf 95117487743115)) (node (lf 92919941079177) (lf 7527172381168909221904) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736542807803314182) (lf 7527082325669036064814) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 140746615816200) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 900809546141335580) (lf 10134659219) (lf 10134659219)) (node (lf 4362461225) (lf 7084369463003828371480) (lf 4362461225) (lf 4362461225)) (node (lf 100344827939107644646129676) (lf 963875879145603136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023543) (lf 107762072190996) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 963865988708352046) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505322663) (lf 864776895999770652) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270019068054) (lf 10403102742) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3490067) (lf 134153572876356) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 134154915053656) (lf 1335429)) (node (lf 119309428007061) (lf 100061195821110) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953542169) (lf 8264898036627138740254) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288921) (lf 15570526312) (lf 6510288921) (lf 6510288921))) (node (node (lf 79791760605869319544422404) (lf 3391835) (lf 9003074058645175894072) (lf 79791760605869319544422404)) (node (lf 8412526037914533249156) (lf 8264852992934283558928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 864783493069537320) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 76974940848136) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 864770297789153296) (lf 1171471) (lf 1171471)) (node (lf 15772016811) (lf 7895909108658213191704) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 8265060175009817395246) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 738667310071709708) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657349) (lf 918821190502998046) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638579221) (lf 6420178592157042720796) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395977) (lf 85221278613512) (lf 53331750395977) (lf 53331750395977)) (node (lf 1693418338862694456) (lf 7231862349700968775702) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630585349) (lf 3309875) (lf 7231871364596804927524) (lf 4630585349)) (node (lf 10478164980977407000588) (lf 918844288233209928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101716973658265) (lf 7895990176750040891422) (lf 101716973658265) (lf 101716973658265)) (node (lf 778315) (lf 1098968479434702884) (lf 778315) (lf 778315))) (node (node (lf 110511187435657) (lf 3211625) (lf 1153055658179723332) (lf 110511187435657)) (node (lf 127005875364007) (lf 774698306382430224) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 8264925065921484406828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 129751499767816) (lf 7852597349) (lf 7852597349))) (node (node (lf 11745222795) (lf 783715955561054232) (lf 11745222795) (lf 11745222795)) (node (lf 130304812884133) (lf 7084306412609045069848) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125705) (lf 7896107282434980642868) (lf 119310502125705) (lf 119310502125705)) (node (lf 17248919785) (lf 101164599672846) (lf 17248919785) (lf 17248919785))) (node (node (lf 47832447049751) (lf 963862690173468712) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322458773) (lf 6641602571436743295004) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610133) (lf 972862741059141644) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248821441) (lf 129753378816036) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 9002893903664964468772) (lf 13221798021)) (node (lf 10551960982613777399822) (lf 1008923970718318659) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548443) (lf 7527136360068471586846) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 972878684984377400) (lf 6241820701) (lf 6241820701))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 1153056760912593012) (lf 7453250302387237781643)) (node (lf 57727112241161) (lf 7896017190651223769104) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 7896071249239915102252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 7305793433487435923464) (lf 16443547813) (lf 16443547813))) (node (node (lf 5435957257) (lf 711654507528044572) (lf 5435957257) (lf 5435957257)) (node (lf 61026049810471) (lf 7084333434206809341976) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 918834385179476022) (lf 1679437) (lf 1679437)) (node (lf 7852679253) (lf 9002749776382260445198) (lf 7852679253) (lf 7852679253))) (node (node (lf 100615985488007) (lf 1008900885470511148) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855654) (lf 7084360458003596869660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 10403086356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 12348686392) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3457357) (lf 9003074048749571244070) (lf 13355786375)) (node (lf 29140078370853) (lf 6420169578360718196752) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094009373) (lf 7895981175048344272936) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 108862053924934) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 86321394720901) (lf 3539325) (lf 86321394720901) (lf 86321394720901)) (node (lf 128104447402121) (lf 918813494458548240) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503794375) (lf 7084369475098456277038) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 9003074032256896827400) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161207443) (lf 963859940924637212) (lf 14161207443) (lf 14161207443)) (node (lf 3020234769) (lf 7379562404179991855128) (lf 3020234769) (lf 3020234769)) (node (lf 130306960629957) (lf 8265060189303468556360) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880247) (lf 135249863294996) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 819754092724666420) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 900805693018800156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 891797948437413910) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277079) (lf 118760544075846) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 286725) (lf 3522841) (lf 17181491270) (lf 286725)) (node (lf 10330573028832560988180) (lf 918833285130903604) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558581) (lf 8265060165114212745244) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288983) (lf 11007123492) (lf 6510288983) (lf 6510288983))) (node (node (lf 13355901063) (lf 3293521) (lf 8707746009480191049784) (lf 13355901063)) (node (lf 99517413531813) (lf 702640712344371216) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559197) (lf 7895990182247599030312) (lf 12953559197) (lf 12953559197)) (node (lf 140752589652184) (lf 10402775120) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 112711552868493) (lf 702640711203520528) (lf 112711552868493) (lf 112711552868493)) (node (lf 828755251310133384) (lf 8265105194513416765456) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486466154191170060422) (lf 7379562416274619760686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047028777) (lf 91268860657676) (lf 7047028777) (lf 7047028777))) (node (node (lf 29139004497941) (lf 774708756708950046) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 7527172385566955733016) (lf 1466419) (lf 1466419)) (node (lf 990904631520952460) (lf 1008918473160163404) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1112522164304265398) (lf 90170020102166) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1597575) (lf 3326245) (lf 17181769832) (lf 1597575)) (node (lf 7969822186296669536392) (lf 900825489529700416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362543145) (lf 7379472335485979164702) (lf 4362543145) (lf 4362543145)) (node (lf 123709622395033) (lf 16509747227) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 110510650499207) (lf 3375457) (lf 9002902928456405270596) (lf 110510650499207)) (node (lf 56628540203047) (lf 7084306408210998558736) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292335) (lf 7896107275837910876200) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 6789041405042750504968) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365067) (lf 79170474893328) (lf 87420906365067) (lf 87420906365067)) (node (lf 7315234859) (lf 6641539518842936737816) (lf 7315234859) (lf 7315234859)) (node (lf 48933166948361) (lf 7379517383576880857140) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 8707691942095406694412) (lf 15906726061) (lf 15906726061))) (node (node (lf 702645114753925252) (lf 1008893184392585246) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93091568025198314593337380) (lf 7526983236581629083676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513254010118275088) (lf 1107970729612066824) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 208914994659388) (lf 1153022669743390742) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 9002758795676143108132) (lf 4630683653)) (node (lf 846763051944411276) (lf 112155823800387) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864792845361676440) (lf 7527082316872943042590) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728715) (lf 91269867634726) (lf 1728715) (lf 1728715))) (node (node (lf 7379454313395251101828) (lf 3178861) (lf 1044953867785797712) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 7084333429808762830864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 810742496564248620) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 9002749773083725561864) (lf 7852564549) (lf 7852564549))) (node (node (lf 6420178585566483398790) (lf 819738699561877528) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1062944631225090188) (lf 6420241640352802766872) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906121) (lf 963869282075836468) (lf 128107668906121) (lf 128107668906121)) (node (lf 2097384) (lf 129751902421006) (lf 2097384) (lf 2097384))) (node (node (lf 100615582834835) (lf 819749701120606252) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 774704903452196892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 1107970729880502284) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3219847) (lf 101166210285606) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 8560262117887677497380) (lf 2617319431)) (node (lf 104464276209814) (lf 6641512492847125954576) (lf 104464276209814) (lf 104464276209814)) (node (lf 1466523) (lf 7896107270340352737310) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 972885282054144068) (lf 15101304989) (lf 15101304989))) (node (node (lf 42334217707533) (lf 3424633) (lf 42334217707533) (lf 42334217707533)) (node (lf 57728185999397) (lf 819734302656217104) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026932878649893058) (lf 918828887621337132) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986815079) (lf 1153029265873731592) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731948684) (lf 878297595318222876) (lf 9731948684) (lf 9731948684)) (node (lf 104465350082726) (lf 6715425574329711493144) (lf 104465350082726) (lf 104465350082726)) (node (lf 44535388872717) (lf 7527172407557188288576) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852433461) (lf 78072708202510) (lf 7852433461) (lf 7852433461))) (node (node (lf 7896026205551489900690) (lf 878307492130979886) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107957911) (lf 8264952078723155656732) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 891797948303196180) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 134152767569976) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286727) (lf 3490077) (lf 901200) (lf 286727)) (node (lf 101715094462613) (lf 963869282075697204) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558569) (lf 6420223629252828135454) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332425) (lf 13153894427) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 40133315338247) (lf 3424597) (lf 1062950674377605176) (lf 40133315338247)) (node (lf 125906229469349) (lf 6346391609265000529936) (lf 125906229469349) (lf 125906229469349)) (node (lf 864795044384964764) (lf 8264952085320225423400) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 876645) (lf 118757658574936) (lf 876645) (lf 876645))) (node (node (lf 112711552966797) (lf 774708755769425936) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044936279962452104) (lf 6420169582758764707864) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259987013) (lf 8265006131814288850990) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 118756651761676) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801187861) (lf 810734798842003486) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 918817892505059352) (lf 12148170899) (lf 12148170899)) (node (lf 1062970472097415308) (lf 698136016694919176) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986815065) (lf 118757322850326) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1335443) (lf 3309863) (lf 16375513198) (lf 1335443)) (node (lf 253979) (lf 105564055699520) (lf 253979) (lf 253979)) (node (lf 101717107974313) (lf 8264916051025648255006) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905540248) (lf 828752501791981604) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 84122371432581) (lf 3490145) (lf 1098986069003206724) (lf 84122371432581)) (node (lf 88859811120685952352403462) (lf 8264898028930557345808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564847) (lf 8265105207707556298792) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 91268592222216) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387271) (lf 734172511369134104) (lf 96216999387271) (lf 96216999387271)) (node (lf 7315234853) (lf 7526983234382605828120) (lf 7315234853) (lf 7315234853)) (node (lf 57729796874249) (lf 7379562419573154644020) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 8707836057283482812428) (lf 15906480301) (lf 15906480301))) (node (node (lf 810733705035423876) (lf 810740302842593320) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 101716973740181) (lf 6346436651858344083484) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 10403020812) (lf 16309215443) (lf 16309215443)) (node (lf 2097398) (lf 91270471270436) (lf 2097398) (lf 2097398)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 7305739405685070168100) (lf 11074084997)) (node (lf 8117414155484147122316) (lf 1008918473160097859) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516147) (lf 7084369466302363254814) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 91269867880486) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 3342701) (lf 1099005860212703312) (lf 1138699)) (node (lf 22542605918217) (lf 7895990169053459496976) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 7379517379178834346028) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 747672310303211528) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361898509) (lf 918823944382414872) (lf 44531361898509) (lf 44531361898509)) (node (lf 1433647) (lf 7379472332187444281368) (lf 1433647) (lf 1433647)) (node (lf 1044953874296258696) (lf 7527136373262611120182) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16443662547) (lf 17181032462) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171548823) (lf 900827139401121836) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772796951) (lf 7084333436405832597532) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587207) (lf 747682759824424974) (lf 48934106587207) (lf 48934106587207)) (node (lf 3318163) (lf 129753513033766) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3227975) (lf 1153055656032239652) (lf 4764852231)) (node (lf 352291) (lf 7526956208386795044880) (lf 352291) (lf 352291)) (node (lf 4362575925) (lf 8265060166213724373022) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 1098986069003108379) (lf 6510338079) (lf 6510338079))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7046766601) (lf 864770298930003984) (lf 7046766601) (lf 7046766601)) (node (lf 1026932878448541828) (lf 8265105209906579554348) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927751) (lf 972852292208951304) (lf 7449927751) (lf 7449927751))) (node (node (lf 1543675923) (lf 819740898585133084) (lf 1543675923) (lf 1543675923)) (node (lf 3154485289) (lf 810731501447970840) (lf 3154485289) (lf 3154485289)) (node (lf 100344237589254090412032012) (lf 918839882737614912) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 134706416615604) (lf 90169885884436) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1253401) (lf 918841538044854318) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 8264961085922410414108) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 85222084165652) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 118760409858116) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 127557845188696) (lf 1106053)) (node (lf 119309428007063) (lf 864791188510081078) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825655849) (lf 7379454321087469649950) (lf 3825655849) (lf 3825655849)) (node (lf 5973385241) (lf 1269840) (lf 5973385241) (lf 5973385241))) (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 972878681964478520) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 7084261372214724771856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 7896026211044618059816) (lf 4362592287) (lf 4362592287)) (node (lf 942147) (lf 129752774852716) (lf 942147) (lf 942147))) (node (node (lf 7527046286980976582794) (lf 810737552788455440) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11611234443) (lf 7379400274593406222360) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 8265042160611307880494) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 134149814779916) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657363) (lf 900806791724818462) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308920467) (lf 8265105198911463276568) (lf 16308920467) (lf 16308920467)) (node (lf 1654926) (lf 747682759421771784) (lf 1654926) (lf 1654926)) (node (lf 7852597305) (lf 17181098006) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 872488965) (lf 3211569) (lf 17181868148) (lf 872488965)) (node (lf 1269907) (lf 1008911876090257472) (lf 1269907) (lf 1269907)) (node (lf 101717107875993) (lf 7379481342685233922078) (lf 101717107875993) (lf 101717107875993)) (node (lf 761931) (lf 1044925283906158628) (lf 761931) (lf 761931))) (node (node (lf 110511187370117) (lf 3195235) (lf 9002983993249698086980) (lf 110511187370117)) (node (lf 100616656707719) (lf 7084324422609508073488) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197728441) (lf 7527055302971760164908) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 9127460872) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745239183) (lf 756694357796782104) (lf 11745239183) (lf 11745239183)) (node (lf 95119232770189) (lf 6420223625954293252120) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 8265006135112823734324) (lf 128106595147973) (lf 128106595147973)) (node (lf 1648378493627318318) (lf 6051207674188580175886) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 30238650343447) (lf 918826693899681832) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025317) (lf 7379454319987958022172) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369477) (lf 882790748511567884) (lf 48933972369477) (lf 48933972369477)) (node (lf 2015422) (lf 11006509092) (lf 2015422) (lf 2015422)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 10551816850382935736334) (lf 123156241842260) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564861) (lf 7896026205547059920926) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 891813891691561016) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476770955) (lf 3285391) (lf 1153055660595642472) (lf 11476770955)) (node (lf 7046766631) (lf 7379508356586416799760) (lf 7046766631) (lf 7046766631)) (node (lf 46734412161093) (lf 7379562415175108132908) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 828737103596027912) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140957193) (lf 1008895936929988632) (lf 1140957193) (lf 1140957193)) (node (lf 3154436111) (lf 8264916047727113371672) (lf 3154436111) (lf 3154436111)) (node (lf 13758980235) (lf 900819986669961270) (lf 13758980235) (lf 13758980235)) (node (lf 1108019665060905138) (lf 7305649321597894688782) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 100615985488019) (lf 94563637682220) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508503) (lf 7895990175650529263644) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 85221681512462) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 17181229094) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3457353) (lf 8560118003799113007142) (lf 9597689991)) (node (lf 1400995) (lf 5829873768000938803216) (lf 1400995) (lf 1400995)) (node (lf 4094074925) (lf 6420241649148895789096) (lf 4094074925) (lf 4094074925)) (node (lf 53332555800657) (lf 108862053679174) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 112709673787531) (lf 3441021) (lf 112709673787531) (lf 112709673787531)) (node (lf 128104447402149) (lf 900799095949033488) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217821732469624815622) (lf 810743596075876398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 8560262102494514708488) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 918823944650850332) (lf 12013707411) (lf 12013707411)) (node (lf 3154452497) (lf 7379517368183718068248) (lf 3154452497) (lf 3154452497)) (node (lf 100344827939109294114897932) (lf 1008911876090396736) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986667575) (lf 118757188632596) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301641) (lf 1008901984982138926) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968320663) (lf 7896071240443822080028) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270018969750) (lf 738675561106538518) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3277077) (lf 135253084520516) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 135254426697816) (lf 1597573)) (node (lf 119309428007049) (lf 963870381587324982) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543157) (lf 6420241643651337650206) (lf 4362543157) (lf 4362543157)) (node (lf 5973286937) (lf 15838961772) (lf 5973286937) (lf 5973286937))) (node (node (lf 79791760605869320014209030) (lf 3440987) (lf 1098979471933685816) (lf 79791760605869320014209030)) (node (lf 8412526040113556504708) (lf 6346436645261274316816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 7896071247040891846696) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 7969624018563054534664) (lf 1990885) (lf 1990885))) (node (node (lf 25840603766799) (lf 878307490117713936) (lf 25840603766799) (lf 25840603766799)) (node (lf 15771984011) (lf 8264843990133075312664) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852101) (lf 963865983540953134) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742797) (lf 9002749775282748817420) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516339658901) (lf 89620801552414) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638464533) (lf 6641539521041959993372) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 1044920334828765192) (lf 44535388905489) (lf 44535388905489)) (node (lf 1693418338057388088) (lf 7305649325995941199894) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 7305658340891777351716) (lf 1409392645)) (node (lf 10478164998020038606868) (lf 109962102210632) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288604825) (lf 8264925058224903012382) (lf 106115288604825) (lf 106115288604825)) (node (lf 12765570287955020955674) (lf 1107975678689460260) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 110512261177481) (lf 3228009) (lf 1098987168514834502) (lf 110512261177481)) (node (lf 6715398561535624495238) (lf 7895981161854204739600) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140750441922748) (lf 6715425585324827770924) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 9127706632) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911367) (lf 783709902542848024) (lf 96217938911367) (lf 96217938911367)) (node (lf 130303739076749) (lf 7379454317788934766616) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 8265042163909842763828) (lf 128106595147913) (lf 128106595147913)) (node (lf 17181802728) (lf 108861181181966) (lf 17181802728) (lf 17181802728))) (node (node (lf 84023517546408279848181778) (lf 783720904101576748) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 6936804533563976614036) (lf 6715389547731715719196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 1044920335097200652) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248821441) (lf 11006754852) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 9076680879959936892964) (lf 7231862348606289805445)) (node (lf 86441664369572064459407374) (lf 5756068777307456864272) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 864777995511398430) (lf 1564851) (lf 1564851)) (node (lf 761933) (lf 101165472530488) (lf 761933) (lf 761933))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 3825541157) (lf 8264952072126085890064) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115941660810297348) (lf 8265006130714777223212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 882780299124572168) (lf 15369543845) (lf 15369543845))) (node (node (lf 79724190736521) (lf 756694358065217564) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026049777679) (lf 7527055291976643887128) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 7896125297933001785398) (lf 44535388921925) (lf 44535388921925)) (node (lf 958565) (lf 9076536752677232869390) (lf 958565) (lf 958565))) (node (node (lf 118208171532423) (lf 1008900880973979692) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855638) (lf 7379508363183486566428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511405016791359471638) (lf 738675560972320788) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211529) (lf 118759604551736) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3490125) (lf 140748629327910) (lf 10134610055)) (node (lf 88253503491431971867082756) (lf 6641530507245635469328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 499757) (lf 8264916056523206393896) (lf 499757) (lf 499757)) (node (lf 1585320401457315920) (lf 1098987168514752539) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716168319113) (lf 7896125277042280857616) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512007) (lf 7379517380278345973806) (lf 13490512007) (lf 13490512007)) (node (lf 16577781959) (lf 78074720927756) (lf 16577781959) (lf 16577781959))) (node (node (lf 7748434236364146507923) (lf 963856087936163868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362444817) (lf 7527136356769936703512) (lf 4362444817) (lf 4362444817)) (node (lf 121509793800333) (lf 963880277192114248) (lf 121509793800333) (lf 121509793800333)) (node (lf 135805995245751) (lf 17181081620) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 48929945329673) (lf 864790095440904244) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 7896107269240841109532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 85222218137622) (lf 48934106603593) (lf 48934106603593)) (node (lf 3375385) (lf 127556637229126) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 548869) (lf 3375389) (lf 14496235600) (lf 548869)) (node (lf 10330573028832560988168) (lf 98966985932852) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813353) (lf 1008892084881096732) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348761) (lf 11141341222) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 13356032135) (lf 3342673) (lf 9002902921859335503928) (lf 13356032135)) (node (lf 95119098552453) (lf 7895909104260166680592) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685058221) (lf 8264925063722461151272) (lf 12685058221) (lf 12685058221)) (node (lf 17181712604) (lf 134150821412944) (lf 17181712604) (lf 17181712604))) (node (node (lf 95118293049477) (lf 734173610343907344) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936279962468516) (lf 5829873772398985314328) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1646665) (lf 7527136368864564609070) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 101164465455116) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46731190542357) (lf 774706001822973982) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 900803493995544600) (lf 3691421747) (lf 3691421747)) (node (lf 1062962225558880396) (lf 8265105227498765598796) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986913385) (lf 91269531746326) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1204363) (lf 3162407) (lf 15838593132) (lf 1204363)) (node (lf 972878684850667656) (lf 900825483422752832) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543129) (lf 7527046288075924013086) (lf 4362543129) (lf 4362543129)) (node (lf 123159866687688) (lf 16510050422) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 92919001325703) (lf 3408225) (lf 1153030369411907652) (lf 92919001325703)) (node (lf 88859811120685952419553314) (lf 7379454313390888255504) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819292319) (lf 8265042157312772997160) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 9076437670186895654920) (lf 1892547) (lf 1892547))) (node (node (lf 96216999387275) (lf 963849490866397200) (lf 96216999387275) (lf 96216999387275)) (node (lf 59926403964965) (lf 6715326495137909162008) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 819754093865517108) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307900154029) (lf 7969876222341210996748) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 810733705035423890) (lf 774711505823563816) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 93091568025198314593337364) (lf 711654508668895260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513262256791027728) (lf 140747891343368) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 208914457788476) (lf 9002893895968383074326) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 9076545771971115532324) (lf 4630814725)) (node (lf 990878240020267148) (lf 112163272949836) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516157) (lf 810734799982854174) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 972868789379727398) (lf 1728667) (lf 1728667))) (node (node (lf 7379454317793297612932) (lf 3195245) (lf 1062968266563715152) (lf 7379454317793297612932)) (node (lf 1384489) (lf 7379481334988652527632) (lf 1384489) (lf 1384489)) (node (lf 614467) (lf 7896017206044386557996) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1153011673687425032) (lf 7852564517) (lf 7852564517))) (node (node (lf 1187857) (lf 864780748853870616) (lf 1187857) (lf 1187857)) (node (lf 1062952877763674252) (lf 6641602569237720039448) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296258756) (lf 1008905279020630068) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 17181802728) (lf 9530359822) (lf 17181802728) (lf 17181802728))) (node (node (lf 118207768879251) (lf 864785697394393132) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 7895981168451274506268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 140747891376140) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3227907) (lf 11140726822) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 972867686848200740) (lf 4764803079)) (node (lf 104464276209806) (lf 6715299469142098378768) (lf 104464276209806) (lf 104464276209806)) (node (lf 1400987) (lf 8265042151815214858270) (lf 1400987) (lf 1400987)) (node (lf 14832738461) (lf 1044942876092203076) (lf 14832738461) (lf 14832738461))) (node (node (lf 42333143932933) (lf 3449251) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727112224777) (lf 7896026197850478526480) (lf 57727112224777) (lf 57727112224777)) (node (lf 918844288368394372) (lf 7896125292435443646508) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274567) (lf 891787498379329544) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731948680) (lf 810737553593761820) (lf 9731948680) (lf 9731948680)) (node (lf 96218677297294) (lf 7084360455804573614104) (lf 96218677297294) (lf 96218677297294)) (node (lf 59928820162573) (lf 900825484228100160) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443654372) (lf 1098956382189502478) (lf 16443654372) (lf 16443654372))) (node (node (lf 7896026202252887867526) (lf 900815593925050414) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 7084369465202851627036) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 85222083919892) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178765) (lf 135252279214136) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548871) (lf 3522845) (lf 16375513168) (lf 548871)) (node (lf 119307280507029) (lf 1008905283517022260) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953558553) (lf 6641584558137745408030) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288981) (lf 13154607172) (lf 6510288981) (lf 6510288981))) (node (node (lf 22541666230281) (lf 3539285) (lf 1098979471933440056) (lf 22541666230281)) (node (lf 99517413499013) (lf 6420178585559972954128) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 7084369471799921393704) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 140751985139800) (lf 827459) (lf 827459))) (node (node (lf 6346382602072256233604) (lf 774698305241579536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 6641530511643681980440) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 7527172397661583638574) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241449) (lf 127552744914956) (lf 15638241449) (lf 15638241449))) (node (node (lf 46732801122309) (lf 819741998096760862) (lf 46732801122309) (lf 46732801122309)) (node (lf 16308936883) (lf 8265060162915189489688) (lf 16308936883) (lf 16308936883)) (node (lf 13624729743) (lf 698139315229851656) (lf 13624729743) (lf 13624729743)) (node (lf 7986815033) (lf 10067230742) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1597587) (lf 3326247) (lf 16509747310) (lf 1597587)) (node (lf 221203) (lf 105558753960000) (lf 221203) (lf 221203)) (node (lf 101717107974297) (lf 6641611579735509680158) (lf 101717107974297) (lf 101717107974297)) (node (lf 123159866572952) (lf 882795697320525860) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 92918464454789) (lf 3514795) (lf 140750642348100) (lf 92918464454789)) (node (lf 100617059377319) (lf 6420241635954756255760) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564831) (lf 6641611587432091074604) (lf 1564831) (lf 1564831)) (node (lf 1925283) (lf 101164197019656) (lf 1925283) (lf 1925283))) (node (node (lf 9731956871) (lf 702645109250031640) (lf 9731956871) (lf 9731956871)) (node (lf 7315234829) (lf 711652309645639704) (lf 7315234829) (lf 7315234829)) (node (lf 57730333745161) (lf 7527136372163099492404) (lf 57730333745161) (lf 57730333745161)) (node (lf 1067481769849749676) (lf 9003074034455920082956) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 819747502097350696) (lf 1237015) (lf 1237015)) (node (lf 134702322573477) (lf 6420223628153316507676) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 738675560435449868) (lf 14430134419) (lf 14430134419)) (node (lf 17181884606) (lf 101166076067876) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 7969822192339821985828) (lf 13221568645)) (node (lf 1302559) (lf 1008918479804039244) (lf 1302559) (lf 1302559)) (node (lf 516123) (lf 7379517371482252951582) (lf 516123) (lf 516123)) (node (lf 6510321749) (lf 1098969578946330662) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 3162479) (lf 1108013059601662032) (lf 1006739467)) (node (lf 57727112241189) (lf 8264925050528321617936) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 7527091331768779194412) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 9002758780282980319240) (lf 15638241477) (lf 15638241477))) (node (node (lf 1140973577) (lf 89620398899224) (lf 1140973577) (lf 1140973577)) (node (lf 3154468903) (lf 7527046284777389129752) (lf 3154468903) (lf 3154468903)) (node (lf 1044953874296242312) (lf 7896071254737473241142) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16443662515) (lf 6125057700878335901710) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615582834823) (lf 918828892922937388) (lf 100615582834823) (lf 100615582834823)) (node (lf 34638441930791) (lf 7379481341585722294300) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426915254343) (lf 882790748645785614) (lf 65426915254343) (lf 65426915254343)) (node (lf 3350935) (lf 11140972582) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3260743) (lf 7231952430489609371686) (lf 2617434119)) (node (lf 417827) (lf 684626313834856464) (lf 417827) (lf 417827)) (node (lf 4362575917) (lf 963857187447930910) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 1098986071620747332) (lf 6376054815) (lf 6376054815))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57728185999369) (lf 7896071233846752313360) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 6715425586424339398702) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1044909887320621064) (lf 7449927719) (lf 7449927719))) (node (node (lf 3422724115) (lf 864780749122306076) (lf 3422724115) (lf 3422724115)) (node (lf 4362461229) (lf 7896017195049270280216) (lf 4362461229) (lf 4362461229)) (node (lf 100344827885064449117683724) (lf 7896125303430559924288) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 134706416615604) (lf 91269397528596) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13745439023113) (lf 95663149137955) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418983) (lf 7379562406379015110684) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108004270019068102) (lf 1107970730417373204) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3211535) (lf 127556503011396) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 129756868477016) (lf 1138821)) (node (lf 101715094446217) (lf 878307492667850806) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655833) (lf 756691604454309918) (lf 3825655833) (lf 3825655833)) (node (lf 6510288969) (lf 14496235547) (lf 6510288969) (lf 6510288969))) (node (node (lf 79791760533807327459983364) (lf 3539287) (lf 9002983986652628320312) (lf 79791760533807327459983364)) (node (lf 8412526040113757855906) (lf 711647911599128592) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309039) (lf 8264961092519480180776) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 134150821412974) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046286980775231620) (lf 810727102260609040) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15772000427) (lf 7526974227183351070744) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 918829987132964910) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 135249326424076) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516071190675) (lf 900806791725080606) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 6198817663272125448220) (lf 1482805) (lf 1482805)) (node (lf 1622158) (lf 828747552714588168) (lf 1622158) (lf 1622158)) (node (lf 7852466233) (lf 6125057705276382412822) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 17181884534) (lf 1409359877)) (node (lf 1269899) (lf 1008913531800387648) (lf 1269899) (lf 1269899)) (node (lf 106115288703145) (lf 7527055295275178770462) (lf 106115288703145) (lf 106115288703145)) (node (lf 761883) (lf 1062939682415673380) (lf 761883) (lf 761883))) (node (node (lf 110512261111941) (lf 3309923) (lf 9076770969544670511172) (lf 110512261111941)) (node (lf 127005875314855) (lf 7379472327789397770256) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115624304824) (lf 783720898799976492) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 118756383326216) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911371) (lf 774708756306296856) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739125925) (lf 6641584554839210524696) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 7527172400960118521908) (lf 110514274869385) (lf 110514274869385)) (node (lf 201218077835310) (lf 90169483231246) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 47830836387863) (lf 918841537642201128) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025301) (lf 8264898035527627112476) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610181) (lf 891797947766325260) (lf 64327403610181) (lf 64327403610181)) (node (lf 2105569) (lf 118758262374436) (lf 2105569) (lf 2105569)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 7969876235535350530084) (lf 11074183301)) (node (lf 10551960965571011592206) (lf 123151745450051) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548467) (lf 8264961087021922041886) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 101165472284728) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476787339) (lf 3309935) (lf 1153056760107286632) (lf 11476787339)) (node (lf 31338833174537) (lf 7527082309176361648144) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943860034904130) (lf 7527136367765052981292) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676901) (lf 7969822176946659196936) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361882121) (lf 1008889885857701912) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449468967) (lf 6641611576436974796824) (lf 7449468967) (lf 7449468967)) (node (lf 1925323) (lf 7896107283534492270646) (lf 1925323) (lf 1925323)) (node (lf 2007157) (lf 7969732108252646506510) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 963864889196724268) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 8264925057125391384604) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 1098963530759962638) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 107764488110136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3375437) (lf 9002839861568947552294) (lf 10134560903)) (node (lf 1466531) (lf 6198808649475800924176) (lf 1466531) (lf 1466531)) (node (lf 4094074909) (lf 7084324435803647606824) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 1044943975603830854) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95118293049483) (lf 3473789) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716168335497) (lf 7896107262643771342864) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027736550504384708614) (lf 7896017207143898185774) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 9002983960264349253640) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161191059) (lf 89620667334684) (lf 14161191059) (lf 14161191059)) (node (lf 4362461201) (lf 7527091320773662916632) (lf 4362461201) (lf 4362461201)) (node (lf 130305886871749) (lf 8265105220901695832128) (lf 130305886871749) (lf 130305886871749)) (node (lf 13798700558169410289718) (lf 9933013012) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48929945346057) (lf 1008901980485607470) (lf 48929945346057) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 8265006121918684200988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 747682760361295894) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293461) (lf 17181474884) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 17181638744) (lf 1138823)) (node (lf 828746454143238280) (lf 1008906383028650038) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639465) (lf 6641602572536254922782) (lf 3825639465) (lf 3825639465)) (node (lf 123709622509769) (lf 1269870) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 79791760605869320014209028) (lf 3490139) (lf 1153055657374416952) (lf 79791760605869320014209028)) (node (lf 1368103) (lf 6420223621556246741008) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 8265006128515753967656) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 9076428662987640897544) (lf 1876163) (lf 1876163))) (node (node (lf 9961376916589078724614) (lf 918823943845543952) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8633859947400709554314) (lf 6198817661073102192664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 1008901980485746734) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315497005) (lf 7231952416195958210572) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516071190661) (lf 86867056287774) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864357) (lf 6715326497336932417564) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 1062934733338279944) (lf 53331750395921) (lf 53331750395921)) (node (lf 1693417238545760312) (lf 7969732112650693017622) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 7969741127546529169444) (lf 2483134469)) (node (lf 10478164998020038606860) (lf 109956800512067) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864792845495992488) (lf 6715425577628246376478) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810643) (lf 140748495478820) (lf 1810643) (lf 1810643))) (node (node (lf 110512261243017) (lf 3260777) (lf 140750776565830) (lf 110512261243017)) (node (lf 8486322024707362447522) (lf 8264916043329066860560) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140750441922744) (lf 7084360466799689891884) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258149) (lf 134149546344456) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480967) (lf 810737553325326360) (lf 10671480967) (lf 10671480967)) (node (lf 130304812884109) (lf 756688305919426584) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107668906181) (lf 918833285667848244) (lf 128107668906181) (lf 128107668906181)) (node (lf 17181802728) (lf 9530114062) (lf 17181802728) (lf 17181802728))) (node (node (lf 84023517546404981246148614) (lf 878297596391964716) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 7084324429206577840156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 1062934733606715404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3162371) (lf 134151425392676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3178821) (lf 7969885242734605287460) (lf 1105927)) (node (lf 105014031999119) (lf 5829855753602429288464) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564843) (lf 7896071241543333707806) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 140749837656120) (lf 6241755165) (lf 6241755165))) (node (node (lf 42333143932939) (lf 3277175) (lf 42333143932939) (lf 42333143932939)) (node (lf 2751766537) (lf 7084369458605781860368) (lf 2751766537) (lf 2751766537)) (node (lf 97926681115943859833552900) (lf 7527172396562072010796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 7969876220142187741192) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79724123619464) (lf 774708756574732316) (lf 79724123619464) (lf 79724123619464)) (node (lf 96218744414351) (lf 783709903683698712) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710789) (lf 8265060179407863906358) (lf 59928551710789) (lf 59928551710789)) (node (lf 958549) (lf 747675608838094862) (lf 958549) (lf 958549))) (node (node (lf 118209782210711) (lf 810743601377476654) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104703966975552176150) (lf 7527082315773431414812) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215052822) (lf 747682760227078164) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227913) (lf 127555697705016) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3178833) (lf 1153055656166457382) (lf 11208351879)) (node (lf 88255274378863047984037892) (lf 7084252365015470014480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 499741) (lf 7084333443002902364200) (lf 499741) (lf 499741)) (node (lf 1585320401323098192) (lf 118757658394704) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 112709673787525) (lf 734170311808974864) (lf 112709673787525) (lf 112709673787525)) (node (lf 128105521160357) (lf 8265060158517142978576) (lf 128105521160357) (lf 128105521160357)) (node (lf 118210990497927) (lf 7527091332868290822190) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 81373255860236) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 1008895937198424092) (lf 1220629) (lf 1220629)) (node (lf 4362412049) (lf 864774696976515096) (lf 4362412049) (lf 4362412049)) (node (lf 130305886822541) (lf 1008916274136907848) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781975) (lf 9002839851673342902292) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846101) (lf 864790088998453300) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651826838) (lf 8265042150715703230492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 1044920335768289302) (lf 5973401685) (lf 5973401685)) (node (lf 3408153) (lf 13288456262) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p39453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aac3b3524189861b142db84dca47f214443984f2a383133429b91c0a47b1d2c36c86b4a47716e426e52398c5e13e431450fd899643f278dc039006a3c6a378c6f10baa13d291bc09b0fc7228c3f15235842601dc06343ff8dfa01ec28243fd87fa11741ff52338092057490152318d9a1c4a8cfc269233d48be2519132a45b079c0f280190266030a915c82b0fe323743f852298bca1412913c019002a0782912c01503c5488e13582d70552477404d522191aa1fea1e3c3030a8a03221e1c3c708ae0f0a90fc4f90bdd455e0439156a43b12b43d941e988e611f465f41e583d200840f25219883248627bed0351f860e8c7be4ea99d523afc1d18eaaa43709c40298294a43310a42128b669ed715442c947718ee23dd47ee81f11f191dc63b88f7103f23daa3b8c1ff03e63e223b5c7710d3a1daa07cc02701f2441a418c8f711b620c290bc5970b2203640a252158dba0a72909c3f507da0c1a908c0d3021d483e09c8030a41b07540bc83c508810b1625384ab0589482e25283f6a41305cc0f148c390a2230a198c7c1117109fe134803f066209fa903c173035148160698144a407034c08952018e961db2478c45311e223ba88ec233223a192a8ffc4cb0daa15fc27651fd84e647ee37f82c4a3f3198c34151f78c821642422c8e7108947d626586d909d947ce1a1834b062a0442133c4ab04cd092e118824aa3e3034c08851ef846e08c408851ed84ea0c5401851eb8de2019c27991c90139473603391cca3d343b421e81a287a70f4c1554869825e059a3e0c7c110d213ca8f3c0230d69479637a84f3898a13ca272c4cb09c9478e262807309e947861c58468a3bf0aac8eed0fb0fb53a7e0ac815b1d3d476e3b0875f15b1476613886b4a3af026440ec81d23ab23b43ee483791ba20da8e9c707055243ec45c4885914622128e8c8eb1065473e8da887ea39b131427991cb8132472643488eb0fb5471e2df91c591ea2236473888ca387132c2a091c1809e13aa8dfc6b50ea2192a3a7c74f0ecd46f620b84271a9523c647e884a8fa319848de88f10fa2229c33c51bd8cc21e828ddc4710965239647a879b0fa71f4c47251b98ca61e8226dc4c309b546de40d91b591d621a28d9d1b31f960b247dc51b385c20b547d651b1801203ba8d7c26904fd46b603b80c2a35701d403d8592a35311e43d151a79c4e38643c68e1aa34b130c35e851f09b5468e3f5881ea3431d34325519f873a1afc0218280a33b0c4c06b8144a337466c0ac814b1e7d466e77e81531e1546660b981a4823312bc3d94115822a005c08c50ff894e43fa8cbc7830f6146561168499036a096231ac47d0e3e1e9a2bac8ad115e2162132c23304c915be2b786350ae9464e327860d0ced4646337822d036e095c8c7c5db0983225440a41ad845619e42dd823c834f069c00c81ac897f09c402686db076a0bf414d40cb8982115425f40c981960054064518d80b2139a3e2c7dd0f87004c3e287c29003239c400518b895a1ed28c4c6cf09c9461e13983e905f20b0a8c2c6bf04fd1fde25487ae8f9b1f343fb51838bc614128c0c0d706be0512867c6fd0e960fb43c250cb872611a2848c38b07f1422e865908921161e3484850cba19643143c890cea1971e643c790caa2ff132c138805b006145f636a857b09d945ee45c88cf91d6233a6eacdd50c9545e636e805b09d121964518864a2ef23b440e51758e961e128a7c3970881209602b83bb03511f3e3e7882481b708dc06d4811a29e20428b9c5510b091f5e40c867b0fae22c28b3d167102145c616286ff0f6945be37f82c2a2db09cc162516b82f207828b4c17303c1439633290e4a2cf23f4452516586260da2133c2330286099a8a6c2312299458e13987010589458624284bca2bf218c3f5c8dd0fd545763db87b91ae1452e118914a8feb23543fa48c991ba23228adc74b0ecd45664768860a2af1c04161400f801e0004360872109b6232446e8862912323f444851559012229a8a9d0f5114d4546448914f91fa23ba44ac7d311294536333914b890a092a006c00f001a000436484db0502452643288a31045451e241912ca1cf199c873514590c223b445d51438ec211e43d2514186260d9289fd01520421e24811513da27a1e4c3ca8fdca27b3f7c3cb9014a2773f9480d8799204144e63ea88f8a26f43d48925135890612da892c477224944ce21c90eaa2630424125512f84ea09dc234512d86260d1a895c1d3044144a63c487872029449e11083ad044d1f663ec884107b9449633087610f49448e88784b2a2432154404c8f31011447e1428487068144760bd8264907b23cc41e511b899e134432551198bfe16ac2e151178b56176a88ac38b22270c4c2438468a22308ac330823ca21f43d442a510d8912442e0ce8248a2131f6444885daa20f092c123848903514416249849119f9440e1c383dca20319843d250ff8466072c13250fd8db213aa87dc8eb104d216e3eb885a91671f044598696a1f305cc01850f78466099a87ac8f311e143ce42990f191fa204240bc8af102d43be06e8346a1db10dc875c481096d43a62438342a1cf08c408690e58916092a3eac7d51019438e35586a3046609940e681cb0f0909261188248a1c308ac32a8471047919fe116866d092a096233ec67f0c6219f286fc71908ce192a86ec5570b21) (ReplayFast.packedGroup 6 0x4832936c0f10061495e8cf86f506aa492292ac7bd01954836906905f0a264192924c873105e0aa291ec2eb05a2410291dd23b20be142482b523b8a3a144482a409fa07e0b6404f522d89e621b444192238b4e19c4316517187920792834c4af21ed004e3fa8012813f3d5c832903f20d201ac8b8809ea433078c0f384a721ed45c6374806b105a21c48b8905f0a2613ca906c5290a2241828efc7010a09474e37c8504a30b4b843415171a55e1e3c834513d83e649fa89dc173241906b632a81ac8d1b01cc346513180fa48b2883c065244523f616b91de91e708c488348ed8dd2474a475c6b925b1239e11992d491bf1bb492a48dd80e6492246dc27322e1235689e913a916f018495d48af80ca495a456c4cb2479228e039926c8de3131437848a180e64a4244fc4b1243122761349184847b08ac11e4255845a095212dc22d04b5226e3339130850709a4141427d84d209f2140c269050108fe115823e848308ac120423b845608ea26bc4c309ad136626184d889bf130c26f425d845a097212cc22d04b1095e1168256855b09ac15644f5898a13d2154c26b05510a9e13582a689ef131427b485d8a4648ea424c85d1091206642e8818901f2174407480590ba201241dc8af107505c6457817090fb22bc4564851915e21f2401c8af10051f9642887e48f97228c3e54871914621c243dc8db10f521d646d8874907f239c41f47f391e61fca3e4c8f30f9121e64798878909b23f4426484191fa210244cc8d511bd220e46e88828fd323b43f447bf91d61efa34bc8b70d2d18f6450863c909f227431e484d913218f241dc89f0c791fce44d863c88a7213c22947c9909a114a1c4c83b071105c63f9817080271f2400947c78f8e004a3dfc7bf00251f2e3e5801287e701b41f9525b8cca1a0a1e3c21d078d4856039925a87ff13341ff42c584e60b128f2c271242909fe361827ea33f01cc8f2518d85ca467a8c4c4cb231944d624f9134a2fb132c8be518189964622872c07f230116ce11890e482fb08d40be431f84ea0c7a160c27305810afe13982be848b08c412242478462091a126c23104990a76138829c853709c414d429784e20a5a14cc27105310af613982bc89cf132c27344ed899613b2282c4cd0a09134626885b2852b09c414a42638466098a130c23304c1440623f910089d3132c274516f810645ba957c6fd255d461e0419186a32f12a48cb5163810e458a8bcc4cb22f14bbe03680731e9d4bb6231845f07f14bae0e18030869704940184345868a11641a552e98c821652973c6d923814b7e31e845325be227a972c0cf024148ee022923aa3a70b548e952e38a7613342f183fea5c319042c952698daa49a288ac4a522292036406845325bf22bc42752dd872e06a296dc07905ee4992417c851105d4b661758706a4fb0b6493e43e387c611a2346c26b0dce0b541ab91d305521a3495152d78aa216228e9c26b06ae474a8b7c27307ea45ba96ac273058a0982969d2470e0d4b4632285f6a59f09cc1f586ff057d4b362a8859081f3199c07c526584e64992445c8f3111548ee26186bd24754af626292bca5971bfc1f59174a59305dc32544dd89861372155c26b055549f613586e924f9495613583f306ba49528fdc08304e60fd48fd52c78da6456a962c6e709e54b0e3468706a2af09cc8ab52c1806e07f404d52bf827600c295ec5d109e949161359244a2af0fa48ab52bb8dd2495a95cc6bd0dc61c1a95bc15501310f4e3a586d907a5499637f926491871f944618706a56b230c3f252b38cc64ab2952c21725494ac68ee8094a453021491452af899a02142f68504918f23b446352ad8aa2192a3f6c8eb0fd9234e46e88d2a5570cbc360856924e94aa64138380a3a309ac8e852a784324a9602580c6a5471cd4417885111b149663679258a5430334090529f8f6e1a1a94ec1350191212e47e884b08a51fee0f6862a8fc31fec46a87e0a537128c94cc7b909794a5e24383c4a4af09ac1699256a493174492452958d1613ca949c7e510a221cc278c4c509e1492626282d70dea4924948c3d124b54a3e10c804b01854946039925124b54a361399156a517082c063528980960302928d251105d4a1e37b9174a50b16e457a44eb899613aa924d24909e94a0e279928182421fc443651d185520e0c413d1d1104d48fe37a8073247d1db637d82fb0a861db293fc0450b7205b426e81bf10be1fe647587f8a4fb0f44155527b8c8a17ba934c4cb00aa49a293cc3ed0885494e929809aa4ef15442ca409f84d6027a93ac7150e4149ce1db81a6a4e305b40df52298df2133429c9228a4df1a9c3548030a4db13141eb86f124b649269248870a4d7133436580550a6a49a62bf84e8a307133437b853923050fce37684f287df0fbc1f98468916b23b445a8696858709cc16152678df214d43b6c6cf0e250f4e1db876c813f1bcc1e9409d813a000404f526587d60b0a931c4c300761372930c3fd16e949662659258a4bf202440951d5863611a2430d1d510c1497612181aaa4b3016492c525b84d61bd415551878df6461a92cc53f09d5477e13581f507a2477c04e525786aa0aa292ac87124920aa2929c7e524a3214443991e4a49f01448cc524d895e0992925d15910d548fe91f882ea493228c41647c18f82217a923d1b5117149161ab82a8a487)) (q (ReplayFast.packedGroup 6 0x3ee4374930121f622e496a8fb08d6f128487b468d849e45c4156411f9f5a3ed40a9809f0176141c08f821d0d1a14f47d98fb7233e21b444190408d1b047c10e8fb71f6a054c04f80bb0d1a3e6c7ad905905aa3e5a08fc09f0d1a1adc0358507132a495c4ca806b1f6a054c05d85071f2e237c08f87c309a614ec9849061132e4c3a3e1c7c31f3d41067da85a7207f18143078b00a07b3f049438fbea07714f47d94fa38ac646923e1d06525b2413c1e887c29f43469479ad3030b49237e46f853b1e69237e82f853720ad047e28382130422419481f92d90dd201ac83388df06ba417c154853721f6047c82b4f9b9f5a3ee437492f3042e3db47de885d06ba217c46787389f2f2aac2ff8aa89ebb13bc2cb4f5b813e14dc2cb44d98b7213627acc4a908d13d5640490e09ea71b5427643e587ca079a7a7c06f24f91a3604f868d0d6f14f42cb468d9f72027c34686b71e9e01bc2cb85070a6e3d4c35e88ed1eb11ade04f83070d6e165a79ac54120a91ade16385070a7614dc35b903b20861b8c1ac873922f64b5235bc2c70dd23e8437482c70f1a1e4c98090fb11724b54383905d20b61adc37e91750e96252e21687688d1b0c1c04f85071e6a252c7a78f550d1a3d624a5cfb5013e0c1c79a80bf017a0b1c2839305129640f40a9806d0dce13cc82091b511724b5481d854125f23d5e30d860514e1252e7da8507017e3d5c03586e9058e252c1e48f5a92971ba428382ab24a243ec82f88b90a82252a7abc6e9058e1e347ab8f5b83ca093c9154f57858e0f24909925120c53cd616385070a7614dc7cb8f9b1e6a3d5c3c687931eba433c7ad4f979f2e40fc3c68793208e433c8224f9b8dd23e6c7d0cf9d20ad3e6e374878d0f263e6c7cec6bd0e0e22e487d93009f373e6c82e90cf20b53e6696984f2971322e48da919e94831d443c24997905a43ec43888b9233e252e96a90548f871ba415590fb023f22e496a409f9e6e047c03c923d013e0bec3e1409f823e01e491e809f0f8703240d9c0c70092059204fcfb5013e48f4948811f036601e48ef82f71f663ed40a987c3245a3ebc0fc8fb68f87054c5c485d1245a3eda3e0c04125f506ce03c91df0366031c02780490f8106ce7d0807923be3e74373806d09e621b444182f71f32054c911411f9e6e3eb408f923d013e4a447c2919f10e620bc37a806d0366098c0d883c90f851f1e36284dc83672e240d981bb0f870d54156411f823e4a547d941b1836231940da8d56836306e40db8c4e823f3cdc04f9291023e4c1491e87c3236606c23e1c11f25220b1c97b41b384c62caa08fd291247a027c7da807b1f46032406381470066013c024804b023d06c6829920d1829047e1318f8500d21f0c0d88c65132e06cc08f80cf1e0506c60348fb91f5a06c40db8f031f6209ac52080cf0f8d1f0e034894b1f5a3c0c7de87c3019e0d743f78120982b2cf465281b71829414e59e8ca5037232427d1c09f252201ec28286e1058e3e8c8298fad00d23ee47de8fb10d7a23b2829d30720a54c3e1aa82a89f473e847cb8fa300d60d74961c2a9105643ec46988b925861cd2986c45508014c2e02786cf09d14a4691e862b25214c2637486f520c148ae0a9922aa60f01ec282869923854bf637b8712a5233ed4948807b23a64bf27cccf9f1f321e647d0523da47a165a982cf9700d63e747d082d524ad4bc61e89250a47b01ec1ff91d3247a08749788faea5ff0e340be523d80f6474c829c3ff25fd414617d8079018940e61398030932b48f482882d520711f1e82992fa823f047c4ca87f10f8d3c0692584f48f833c047d08f9d1f361b9c03680410f824bea981c88310c51f0e035826b1eda3c0c7c2816d007a033c3e152f39f721e647d752d9a09e419416c903ea52b01ec8e9523b809e486636784eaa41b129c13051858aaa036a826ce310c953d462b284da95ef4a5426d409fa09a461403b809f23a63d440248af71f69461603b809f23a63d4402780191f6a48ec1099218a0a71efc42f409f813e413603b8f510032486204fd04d1f6a3d4400c804f0092027c57bc213015a2bdc79b814d1e052bde57b918515f22bd42fd8fb6a09b3d4400c807724324abc108821325b2414a04fc077209a483495791df24320844109904f013e419293fd14525a9483697990610a3e4152826c5290a3a4162825d2d50d7a011445d915909b93d4693f8077260601dc90691d324fe3ed416382fb060640e47a8904d00d6495c284904b0d9e3dac27452ef8c0a186c5c451cf8ab21652820d0411eaa3d3c8e7919ea083169c43f90fb236a4bbc830919f20814bbe980903d25de4b12980c06b06aa1ba415452d58d7a1c1a906d2d524fe01dc980920d2605473e8e785a6a41b3ed490682c71f5e0bdc97b5303818e08447d75301a55e4bfe7dc8fb70f1a3f0297ecfb90a523eda915c06b06aa0aa49158122a0a7413c829878d20a14bee2b291a4a5e7144c2849058a4ff01dc93f923525b2474c2cb527f80ee0b1c93f92f305f6474c97b52f9a5de3d5c92b903ea5ef3cdc7d98fad25eb01b492b5249a492467a979d27f00ee3ed496c82130186051c979922d9e6e3ee47d9806d0dce48b2979d2af25e33ee43c78fc0a5b33edc3cc8fb8a4ff49fc96ac2130c554aee3228592a4ff100c03b8fb524fe474c948cfb70a223eca93fc30723be) (q (ReplayFast.packedGroup 6 0x510e2ac80daa883067412253c382fe4f0aa1fc60f170d50f61f4808322d150ee4729100a8731b5c14b54378f92210c1ec54358cca1a1aa19c663253d15c62b8863b0ced50c60bf8244a85f116422a942d855e0d92a15c485097550a63b091a8a84f4abc2cb54258c9e183c33b514d82064532a11c6150f35508630785c2a83f1c7c32e87a8a83b197431a541b907e23d49d1445188a20c8c1d25419826a1652a0bc5ff0ebe1e6aa0ac5ab0bfe176aa09c6390b85504644685c2a7f315649fc47cb8572482a34bc7cb0d2d503e3bd8781281b1cac39286b49f7312747dc540b826a0d8aa04c8fb273d501e3b093e0a80b0a141c683bca807122c0808245032a066c05080b923da4f429fdc0fd27f55006189813527ff12b41b453fd850a0ef29fdc0f300614fe609480daa7ef0a1418253f587160f029f9c84d111a15742df53f18ed6425a9f7c6d509d54fb641d88f8a7d70ad41fb53e98eca4f3a9f3c6590f364e4c3d253e58f6e1a229f1c21b0d094f861c393cf88f24f3a9efc84510294f768b18596a7b712b41b2807f06d14f4e24593d2a7b3203c44753d790b623a29ead0f50f494f4e3329388a7a3040412283470682066c36b829aa79f0e9c41f88f50f494f3623f86610e361e9a9e5c19d07814f2614283bea78f1d8c3cd53c58a021ad29e1c75707814f060808244a77f188434153bd80fe00c29ddc75f0ec234e29dcc8f910fa19da9dbc65922854ed61db876aa7671ef4343539789564e5a9d8c6050cf94ebe0c2823ca75b43d48a153ab8c7216fa9d4c3c5274f118c1a153a589461eec25e53a38cb24e863af87a4a73f1d7c880539d911a16fa85bc4d50bfa42da9cdc49f09794e661c3884aa72f04c487b5395887a032a8b0c7bb094645829c9c7d311e94e4642888f8a71f1b6c14b538d91ea1f4c3cf538b91ee21ec2b853898202092a9c3c49d085643aa9c2c2af06c54e0e332914aa703199412551c980ca146437a809b239213d295ec6c925794dfe1059208a6fb1b449bdc04d05314de694a853d03a6031a94ac53d25294dde030814f01294dd60fd9291103a027287cc07d21f14dce0ad809ca6e34af40aa91d6a6df1f8c04e536d807205548eb934aa6d7055404e53698dd24d9e35f87068f8f16f43e3525d80a249740d5912f24d94d9604284f903cd4d8e01b852522e14d860298298a6bf0e7413e535d85be1b1c1d1809526b72074140531b80ae4c6a82cc6c920b14976028925ca6b31b7402d9066a6af020c1f482c2a6ab015c36d83bb05354d4e44985d6a6a30154273534f8a6613aa9a6c53309cd4d2e35f92bca6931b7402d84eca68f20dc1c053458dce146c01c93438d7e230a9a0c31f08d14cfe01d809aa67b1afc371921325794cee1789156a673179429991dea66f00d437181571187230c04c53358dba016c27553338bc2192a3fac7f505014cc62ad84daa65f080404e532d866a11a27ccc6e31f314cae3649170a6531b2426d91af0ab60c84901532780b6433a87ec05921f94c961958380a64714d427550cf85ea433a981c6cf26054c862c7864aa48b1bbc922531f8b4a220c3ef531d865603ba98dc2ff0da21ce61d9829a8e6f1cdc3488738a633156c98bc6c909b5322e1ce8c8a9ea31b247a853158dda00d40ab91cc8aa7154c38c531387160fea3fac7f503254c4629f8712a61f1be429a9230a6131be429c8712a60f1bec38953058106433a981c53509d14bee38082c0a5f31bb4033803502ae13cc97bd1c9012d4bce03c80c6a5bb144c38347e78fce03ba96cc8830b494b4e10991aca28b136c8a28706a57b00fc19591aea52301141ce8280a46b1514026830124690aae03783d105554a1e36d829aa4ff0e2c25283faa4fb121c89652578da214f4928c6f90e25492e0828586a47b071c0be522d80ee0844063522b8602013403c90cea4471b4414c5213a2ee22ec383520d8d9e47028bdc0470d9245c41ce88670f9e0a028b8c5b909b9457e17085230d9246bc8a484dca19f1bec368906785860b0414d91150531419636e829aa0c7117c1a350618dba0a6282fc04f09cd208603d853d01891fd63fa8820992b100c1fe83d1192941760ce84890cce092282dc0470d7e1c1c45d915922ee136c8d7855b064248ca82cc04725ba0a027cec6e91f39411e1f49163208e4a322c6c6e905b60aa22c3c5870c82163282bc6f500e60d5c92444d9808a136282ac701026a0b02829c72d0e810d2e0b9834b2411413e01881d50289411e157814303c9410693f87c0a07b16c43a9817ca07701c495e4fb9886612da7d9c71701a93e7e24e84b895ef01042b28af69f3719e43f988a695ef1694440887f22b246d457b43f380da0fcc1ac92809f2f0e2c1de4f858dfe0b024cbc31b0d69237e1b48463063200c40be86450b2922860be8030813f3d7404f468d8c92164a08fd24b07e5027e08f809f0b2d035606a831e823f047c3468fb2813f237c04f47c38f82159479a468d813e14f47dc411f823e1c0c979878d25b63f02156c2d11141048e3028b40823f3cdc7d68fb502a6265c08f809f0a0e1f0c2a285431f623edc036919f10e620bc37a8355055a0f2443687f102460484001886b22b249047c283d72079048e34681229eb71b040678041065e03bc8af84da932f3eb404f903b0f85237e29d8fb68f87027c2838f5b2366) (ReplayFast.packedGroup 6 0x782134c8271c0a363c4138269058e531416f82e105821bec6ce42699b1e364413488271c3e1c54a5b86c304fe207c46487210ace20dc0aa838106ae381ca6494b71222006c00e845b08ce0d1c32480590b221c048b182c10e02379c32186490c8e437c22d846108ca1d0417c86cf0e22474c72b83bd0d6a0e740fd877d288a2d1a3a4c66d25a109a66c7845b08ce0d1c48888271c3e52dc32186490c8e437c0198daf1b161b0c16f91af103643ec47582691b62019492242698e2a36bc361803305be46bc40f88c90e4245dc45d881b0ff236546de86fb05f245b4a648db31b5e09a400d801d08b6119402c86cf1b520ef435a839d0e92270c45986eb0ef637126cac6e30e0e141c293851b0a5e36d46db8dbb00b24ce48ef91631b5236ac2e583c913d3018c0f7927091d7116c233834711d627a46d84d8f9b5a190c3248911009e162c22d8467068e209c70f8715296e363c6ca86c304fe207c4648dbfa9921c826cfc35902960e026cac04f046e08cc7178569196a31e41ac80af028a372a6c7c04f058e363c7178569196a0d5c4f48e2a9b1f0b1c02782e10592363c2b48e6712ca39026c7c2c90d860b1c0258715006608c465a8bc30e420dd44668ab90f9e02b44f48283169e06146ef49a9816637b40c38b4e904f209c70f49658df60b02413c6430c9208dc11a917f0b162444026803308b6119c1a38715104e26a46da8d8b0d8225946d882c10e021bec6db8dbd0a1e019c1768f9892cb0b4c4b249a9865e26a42b486c1255632d4465835710ca136c4f48d950a4239124f4c2c10df61d024d4c32f1b3223ac72082c10e021bec7308e6700ce146c35c82ed266e398a475c35705a631d2413c057009a08dc11a917f00660b1c14589a9065e27a46cc8de302aa23ac72083570dde01941c08827055123ae1638237046a45fc17882f51ca6399c0fd86e313da23ac95a936a93db14b473149e9865e08c42b486c1255632d45e18cc311960d5c43284db09be06346ef8d8f05ea149c6f549a9858e1c540268237046a45fc0198db51b1625946d882f105ea36cc6de85270dc623ac6dc88bb22b23e8a4b2c3570dde019495182a89223116c23383470c9208d42308643046e2444138827922fe532c018858b099a26a44b2832f297637046da8db71b6252e41b283571b7a0c043888d8b0a1e27a24b2c4cd0c8619242c58467046211846df8e951cd239e46cf83651c960d5c4f680e912c9367e3768041058e0bcc17a8d9f1d22055428789cf80ce273604c92b525a926a670e845b08ce0d1c3218649046e08d4488917f0b16273c138803104f21184a5d83652072533a488c45b08ce0d1c11a8461046e52f4a5b89cf12220d941398031099653242658dbf139a39a2488d4b7139e08d411b8233137e533c81c8e951c6e0d5c1ac803f1c96374c13981450062051c353891105823a4416389a8a07326fc4e78649046a08dc2b38e850b220d5c26690391c89533e4df8235046e36fc6e083571b6209cc01884cb299152dea6794b71b7d533e195832f1c6d37566ea835906aa39326eac6490c86191c6e683571ba9164e2668592a99708d411b94caa99b477404c54cb853209c434f803093a3125425949cf846a08dc4e789d100615326a6485670ac636d2a64cdb90ad2398aa63d4c30a865316a6282c905be3652a62ce2b05a6364aa61d4c305c20b5471554c39c6a0b2472454bd8c92190c2c44e838dce47324e6c5651d0526a62658e690d920cac02084cd1cf226a417d8d9f0a1e52f2488c911099a39e42658e690a1a0b8444e89cd1352208c05e87e31b3e019c04c54c185c252fe909889ca97b019c9b854bb8d3e133426594bb065e27442b485671cc552ee11a82311b6a36dc6d786c105320b1c17882f305ea36cc6c58dbd0076149c03386e70e0e23043f1809b03da07ec0d28da8a97337046df86b908b6119c1a3823508c208dc6d8836506ae26fc1968daf04e245fc0188db5099a36dc039850d11d926fe11a8237137e26f401854b7865a36ba9acc701010e4d6214bc3b5052d52d6074823ea9670abc21a830aa9631c8c39486b4a95f2b2c3068ac6a95b194c89187a6a95713e40a18596a953211442b54a784ea09cc1b154a58caa4ebaa51c1d703ba00c2a39c3bb28e5528618c8368a93f132c2678582a93b129c0ef8264a937129c0e58260a93307341325497894e076c13054958caa521aa49c655290e455433c54918caa521ca47d1550cf5523636c90fd09d6522e084824ca91319142f952d184b6459e8b386788b334b442cc548788f6038411f4ed38a1214847695485855e0d9aa41c12f0a06165aa40c6990d4651fe3978740a8fb046c0b2547b8146059aa3cc5ab0c02170aa3bc19d078551d605c8168a8e71b6c14e436b886a0ad4182436786d6117c1b3544189125102a38c13506d151be04085048c6b19449dc8634a8db1edc90e546b8f065112a34c41d08223492976c2af25da0d929e3c41d278d519e2548784a8cb1dcc8c55463a1ea4e7aa30c6652219517e0818246a8bb1d84a0f945b91de23d4425883f08a1513625187bb289951663de8688857f1bfc15f545781ba0912a2ac6532285514e0ca94518b5e05f2a27c63f0be54f8e33284850492128c3dd93e30975513624084390975512e03f82bca8934a342cb5447a82223d2a22c1d307f5)))) (q (q (ReplayFast.packedGroup 6 0xd469b8e750dce273a69bc271046a08c411b87c10aca41044338a3b19422fe437387e500620a2c9b580571a6e06146f247c39b22368c71d82ed0e06192411a82310c8608dc26687c31cfe3804719827122fe00c473285850a9e015c3e085651bd2219c5fc8d79030e1f949b54e0185da4cf474647c39b46364471d8e011c0a36446d18e3b11d6380426682ed046a08dc138917f0062015c3e18e6b1bc61b8c71e87070d7639bc0078237046a45fc9638e710f1e394c725c3b50ed538f601a88bb118245643f1936b0e6a07b46c78e3c8f87133401a82ed0f8622ec46091590fc6392c3e0936b0e6a07b46c78dfc8f874ae43e18e849c9708d411b827122fe00c402b8de70f82378a71ec235046e37d46fe917f0f8237e2700c2ed26964db499e882300c61f8c9b581ed1b1e380271dc8eb05da36ec71d8e3d1b5e1afc01c8e4b0fc6230438386e31b81392e6df809903da018c7254e3d85da38ec2668235046e09c48bf80311b6a00cc02b8da91c7a36fc39a81ed1c97363c6d54e3d8fc6230495c8dc09c7708d411b8db71c761b9c033917f1b6a00ec4e64e3b9b5e36dc71bc067268938c632485909c0701cc4764def819e052c1f94deb80da4a0a6e9c2e1269536962f192ca9b4708d411b8da31b4a362c6cc917f1b260b8499e8da08efb00d411a823326d602640f6820103ee01947168df50efa38aa6d2c2ed001e08d411b87930f1a36948bf8dd3258e370c71d933d1d2d374e1768dc51c7a4cf474c4dbf813a4dac0ad8db89b4b39bc9638e709b47003c3c9878d1b460bb46df4da39b464b1c6d24dbf801e1e646f58dbf22b222ec95c878d0f26374c0074deb8f1a1e4c3f188c12572374e74c92c71d2d13d603384f49b7f0bb401d84d310ba49047058def02aa4dac04c81ed1b7e01941188e4f24e6377a6dfcdef02aa0264033936b03ee07b411a823704e6374c1788deb1bca01746df4deb846208cc6f54def846236a46e183b7034e07b4106809b00c636aa6e9c231046605549b5809903da07dc0338dd31bd750f40d383b71c05374e6f291571bb136fe26680309b3b08d411881a49b2f4bdc3784d8f846a08cc2f281e299870a3c1a04bc38a0e13aa488c06705c624424d4c2d71223080404d48cd846a08dc93748cb8c92231e37c8590918b1a8c39748b38d9e14fc983486582b2159455c400f801e387239ac06303de02522c5c0cf029603ba26fcf3509b50a5e26d827f90c20262134c5691eb5003e488801b003a116c23383470c92118432184650c8e437c1348365001e0b1c13f82df05da0ba42c584df1c723a4c14b8e5c8b1711943238daf1b7a36cc14bc6d10df6499414b44df8c861924488864721be119c230826906ca003c163827f05be0bb417484df0b160da422d834702aa5324197813515710a5e35a82970ea9137e00d801d08ca191c02d80591b5e38d47168ddd0df61b3c93288270d6a1d54918930f0a0e38c497c8fb484ff003c163846708c209a41b286430c92191c86f891100360074232827f09be134c66182e105ba36746cb86fb0d9e499435a8755261e164226fc27f1b160cbc22d8467068e118413483690c92190c2c58d990ad204d44d48ab884ff119c230826906d204d4488804d296e190c324804f0b16116c233834708c209a41b2800f1c3e08c4323827f198636d417082dd1cce394c96d9187078e39c46fc8e650be6174c5e38ce701c62af213fc46708c209a4488804d296e190c324804f0b16012c0078365069a00cc22d834704fe36bc2b48ab902b23ed213fc2c705ba5324360871504622f0c39088c51196233446788650f9e1cd426f82830dc21bac0c682c31bc20fac6f7400f88ce09a41a689110066116c1a3800f04fe22cc661832d0d8646bc40f88c9118e36840278e6a918f330c361832d0e2a1c844d4804f299122ce22d8467068e0d3413f86490c86134c2c588b3118e26a66c581591b35231e0268e0491671b040198231065a46bc40f8823119221944598dc11b4215a40258bc318f226a426f48b38d82134c38a8dbe84ff00cc459827f1b16013c0268db5296e36bc3608381235e20d68bb883484ff0cbc1c08835118e45dc955827f1987330c02d804f1b25330e6cc804d1c5d22ce32486431b823684197804f0b1639ac2b48c79015e2ae2007c46708c209a41b2834d122200cc00794b711661b0c8d7881f106e23ac1c0400f88ce118413483651222116c1a38649046a190c11b917f0b16003c475c15b02aa36e241cc87111ad003e02b8237046a45fc1a680330466003c4758cc31b1e0cbc1c088351072231c3f192ab012a378c0f681ef03f637e47298d9587d2489a661c237046a45fc6ca809891d73704735832f0ad231e414582af05e2330c667840b1cb9003e11b823522fe23ac007809d1b2b1f743ef9159106e0e041978db50d82532426d400f80c6019c11b823522fe08cc0f68d95001e078c0f08dd307d237940fd8e549ba7018c007933b1ba617940fd82011bd1003e38a8dab001e37e26e9c7151b66394c007c32f0ad2003a6cac06300ce37b473d8e0103f64cec72e48eb801223ac6c7cdb50a4236e2475c32f070220d43f494c901dd22ce01994b71b5e38e40aa8381106a20e446387e90fc64aac71780591bba209c04a800901de159c7da4827846a08cc0f681fb03de38b46fa877d87d2) (q (ReplayFast.packedGroup 6 0x21c0184e3b8d92011c71ad1d7235d0b3616680989c331bbc28f82cf208127364f689cd1cc5384e74292451c8937c6330847f0f4d377687984b29b8f021c97d4dbf9c360b547034dbb85a60bb47244db99ba620d641a83809b6b145498a4daf86ae4aa492240138026064a6d3c5611099237628c88dc9b3707dc2e891c89b33003c6d6814b02aa372403a8d90976b011c3648bb5257931e634f86a100612ed68a484da936f374c35f92129197164c018422589621112007c225119609cc5b482350462003c4db82c705ee0bcc5da8c791b5e36f46e08db51b66011c35f851f257222ec8bb8281231a0e5c6d4804b035531e611288cb04e62da400789b7058e0bdc1798bb508b6119c1a086490c8616142c8815905e609cc5b48649046a08c411b8233099a00c405780b7148e16540a2834d1b76219428f8d98976b36e47318e851d02395c7da933d0a46143473f8e7525c61e3c74449b7801e19243218225119609cc5b4858508ce08d422d8231046e26dc5da8db91d0238c426692fb00620d3402683411f6a0b846e98bad18f2207c0719346976b089446582730c9208d411b8bb5009a366a5dac2251196003c4db86490c8609cc5b4858508ce116c23083411b4e00cc0258e3125f60d341b48bb502b236ec09a88649b77399c7178dbb1d2220d46e94bb59b7a36d428f8bb49b77399c1708e2e9b4f192411a82371b3700c451dc4cd0b2126de1908cc1136e28ea660c04d299526de1398b69136e330428f8dbd1b330cac71a4cc184e62da44db8235046e22046cc84cd006200cc0258bb502b20cac2b28fa11c692ed61188daf1b7a37046d486c905c21b8c82592b90b7222ec6dd91770a760a040c68bb4801f192411288cb001e1b2c17d86fb1982164251dcdb906563ed24dbc9b71b6900262b280089247381416e8e0a91970894007846708b6118411b823312460d045798d8d06ca38c40a28a3b058e530c36588cb198314f43894a3b828e330451d8dac998333044df4d998c92190c3238db7065641326c6ce0706ae387a660caaf015e31d25b4c235046e132c027803095e719242ca4a4795e62a040748ab694770cac70249b7865638ba491ce15046e08d48bf86490c8616141388225009a00c45b48dad046e08d4138804d006245fc70781590aca14244918a3b017a26dc70382d505a2386c7058545263638646ed85b9148d2da62668e1291d7119c230823704660d940a2488189de38c2004c5090082169457b888100121fa407747c388760c12112ce310f86089470d44b98a4238ec6c642259c7a089417c92651bd10896007873b044a12e46d38e730a423a2a3bec77d1cca148473f477d8a4a14ac73144b9844a08dc11a84cd1c7a09cc018800f097214e43be873b1b8e397c74782e9040236fc3ee8d9b22b23a2c7398e3f0aca015c26c8df08efb3c6c00744b9801e3c6c32485951c7a23ac25c82f523960ba470544b99c7a477c112846708b611841a084b9255e1ed225cc8eb0c9216543be8dad065612e23bec46108ca2adc09a91630f060fea25ccd9911d63ed47168df51c5e07d42b2931f1b7d089600786cb046e08d42668e3d04e600c4233845b046211948bf853500b20d048ef8f1b11d612e47ad91571b320ef46f492af044a2da4660832b1f6a38cc3be8ddd0fbe209c4418b1501d216926f4c4610f6933061188bc119822d340c28de19bd208046f04b6988b611941de8daf1b5236cc0fd839d16d1472e97d91a3826a2a9a8abc64705f2455c81cd2fd0be53d6e2308e87a3061ed225cc00f1c7a116c2338237046a45fc1a08f1b11d614d48ef85cb099a09cc018805900661c0425c8db91b5e36a429582df1b76460c9148dc51b56018c0b681ef0e6a4d743ed8dc30ff248c40df82f907aa36ca25cc6490a6a16548ef8237046a1334139803100b245fc019845b08ca12e47da8de706563a1c73f81fd1eb6461c1de8e57073a2ac45a3813503a6458a7adc2df1bfa1cd43ee917726be3d6c9334e8785be1c049148dfd00c607bc39a935d0fba3a1c8bb923126be3d6e17c8e56897314d48ef8237046a1334139803100b245fc22d84650a5612e48b192fb05f20ef47ad8e331bd2396c19581fb073a2d1c0e982249eb71184232918324520fea25cc135046e08d42668273006201648bf870109720cac79ac73b1c7d12e6365873b09722a7416f93111c6512e622d846108ca0be415783bd09722acc5588ab5080a397a78dc73b1b4d3a5604c91dd248938f6324846708c208dc11983651c7a1652748d3251c5d39e672285211c8139a603292b1248938ee8a48f509b4300d401d8db49b3f1bb48e64d9b8fba45dc6c68e729b330b7c1748e2c9b27468c0774d8d85be4af26c5c05728e51f0e3e18235046e362c8bf89ed9b1a149c4f64d8d9b36147c6cc4d8b8f8608dc1198e3b1b1636846c98d9b06560b849a58159103e20dc6cf83811b1a0d3471ec169028938ee11a82370a5e0bb4293852d0a3623ac7318e7f1b723c6c7428fb51cea132c195934b103e208c41b87e307020d5c7228273267200c46fe80590e6a379a700ce8d257239926d1d1cb09e9273e6c78df88f8736441768da311d638ec01a87c3139e3a0c17686490c86191c826933d1cf534de7308e371c5d273e01a88eb05da1c0c32482350c8608dc8bf85850a96273c7418e60939f) (ReplayFast.packedGroup 6 0x1541e9808d1cf20cc400a800f00a6014402a80331c3a1b2c12985210efa379c7da92290f9e1b246fe8e570e6a2074948408d8a42387436582531c8a379c04680910a42141c8e985cb0efa3ed48c192290d923a246fe816d0f9e395c94883d510361fe40df47cf85f24c221e9c015001e014402a8de31c821b941e9815b1cc51b960fe86e51cc90f4e00a800f00a6015471780511bc60cc4283803304a61df48e985cb0df2460c9148e711bf2018c39a816d26ba1f6c73787f9246206fc17c83d51ca50cc60458e1d07a60cc4283926913da386a372c1ed03de273a323c27100a600c2198c3311c35132e8ac9331022d0fce36a805507e50cc61e98e1d046208dc3238331006600ec01c88a3022e0cf47da433187a60cc432384cb099a1b9471e80551cc51b9619886470996219c1298235046e1b948bf8fb51d0a391435f87ce8dcb390437280651b9e053c04c8dd5118d219e129805f010e22da265c6470662094c265886700be22de0408e451ba2053ca6688b690cf132c35e84d30c8e094c3728dd510ce018446389cd829e0262463c7db0fc643ec460858d1b39219e6e68e850f9f019447646e5811623ac74281470dc6391403289cc8997191c19883d30f9e051c2668e3d00a6094c70e82310dca22ec8ac917709960454190889d1f69209e0a78dd08f9f094c19883d30c8e133471e805100a61af441386e5a5723a12323c33107a6094c32388c7002a015402880531b52056c6d886bd104e4ae496a8e391bda1b949ba8e991cba0fac8fe834d1b1e218c43388370fca1f3c1c1809d050212c40f6914e9b1f4ae43e3885d1d2e36947004827802a08cc45d88c122b245dc3f184dd0132027403181ed104e37646ca8d8f1bc1209e6d588269b6308cc7178de30d7e39ac3718707117623048bb87e3231a027439a8e5303da36546fc4dab83120a026d4c15b07a6231c02880150c8e0cc41298da901320274032806303da377c6fb8d8f03fa391a6d4c3d3118e014c02a82530fc623046d48dab0fc623041298d9c9b57094c3f188c126d136a67178e2b0d7a1ba438348c78c8e0cc426683d304a6387411a82371c7a231c2ad857f02b636ac6d880990fba1f6c8ac90fb234a38bc7208271116e00c40408da89b6308d411b805f00ca00c41388e2a9b570f4c32388c702b60cc42668e3d04a636ac70e857f0ab6094c3ee87e322b223048d293691c81231e19884cd1c7a191c1e98253046208dc08b91ef0642051c463889d10461f8c6d5c0991b43019470348c7a3de051c70e82370462045c19e8321099a38f41298e2b00ca36bc71c4647866213341e9808b1c3a00cc01d8039006e38f48ff8e2f1bc61b5c491833d053a0ecc18544cb8ab637fc45143f38afe13b2198c3d307e6051c0ad8e751d0a1b9c1298e1d04620cc445191ef022a00cc02a8053064238bc35f94be86631b9c033825306624ae21f9c3d304a608d41188233118e09cc1f98da11cf61b8c26592b911821f8c04c809d00be018c0f68dfb03c20fa472a81fb249e3792265c2531c3a08d411b8e6109960154018864700be4d0a6d0c2531d0534de1908116914715fc73143f384e6094c70e8235046e00040198003007600e401b8dab0c8e0fcc6d4807f0062132c69b8de3067a51cc4518e6e8c8f192411886430c8e08dc8268da11cc136ae11882371cd6368471c4da9846208dc6e78dcb1b4315fc19e8116918f231c70f86e900ca094c1ab92c2918f0f4c04582531c3a390c72680671c6e38ac36b8923067a014c185829d076a393c451c6bb1f310f4e129800f118e36ec03f8dbf07a636c47218e4d262a39121e9c253001e36ec03f88c71b7e36f403e805f1b321ba46e28da1006a00dc6db8dab114637046d48e0311fa1aec6d983d31b853716007805f1b32094c04c87db21f616341ab82530dd236648e68e7a9b7b003c02f8d991b7a392474980351d29228e6de8dab1b62371428d88a29bff1af426d48af8dea22ba6dfcdbf0a3614547404dbf9cee14b473a4dbb918e1a326cece491c9a4ae472048c7801e020457942539c3a0b1c1298dbf1b763674491800f010e0b1c1298dbf1b3a248c0078dbb00fe1a32129c649118e399c6ff82c71246003c00a92230d96094c389872d269213f42a44e67858e1b2c32487130a721642491c053124537fe1298f1b05be3cd26fac783080136fe1298d909b3b38141738e1a99831b542724c7983a6088a5b4c20b0181248e36b833d0531094e5b48e0700f2094c163800f18f2248a5b4c25305a2382a129c2c704a608747338b6924ca469c10e82110c8e49942f98649252a16425b4c2530422087416386471c6236fc365853d20724a52466c15d001d094e32491ab04a60b1c11a8233001e012406388cd18f233046f981e303c20fb45b44cc1858e530c9ab8df505c237fa63cc33d19812da6323853d0a8a17ba129c25311970054024800e8feb08d411b8c7884a7399c5b487f5035e0b1c32380c70182003c0ae88cb298614f42a285f11b3a094c164809e9197192411a823704e6232a5b4c7f5058e399c0638b6904e6531a733c64923551fd616386490dae0a6419e91ab001d094e32381af0be2391c7218e411bbe17442dc81f317210946128825325bd0e8e36383a30fe9397e17f93089c7f119c22d8231046e044408a8053068538f611a823704e6))) (q (ReplayFast.packedGroup 6 0x4652465c487095a0c4c8a093db0686232c3da51df919e1cc28ebc05509d9472e01381e6a3570dfc1bb8c86a34f01d413151a580f20af28c7c0d7063d45fe1478344a2e30eac234515f895e1ed28abc4870cce043412683b30689453e46787369f431dec35a4f9d9a6a3e8482084ad08e645048a78f9d22ad453e2128411229d455e259849106fe453e69582af1919452615780bf0615418618b8552a0ab1244891504d90b612ca825c3ed04c941061be8cc8a0731c443a04fa186ee33e27cec85521ea4e8c6a34f998cde096a7adc49504b53d4608e8f35836a095278dc41109653c0625384689d330a146d483bc9d2f06bc1114e9583763a4e33782589d230a341864e8f8cc2521a746ce1d053201342a74e8b89fa165a744c38b1cad22d623183488eb71d6c45a4e8789120922742c0bf050a0c32741c48705223a0618983429cff0b7c9b84e7b9bb2500a57bc50915ed0f8628683e09cd30b4c7344e7988e652b24d4c0651351244628c89109cef193ca10445188ea114273ac2e126d939ce023915e9ce3144c7cc4e6f8dce4b72735c2f52609399e28f90409ccb147c7ce40f9802e03e26f2c6d91bc936ee3358dba897300e425c4e63895251aa1b5c0a706d53986096947a8e6b00dc39a4e5d89124f2a72dc477275d395e24393c89cab010c9af4e5385c24cf271bc2e71c6d394604390549c9b00fc7a843e5808a45c20bcc17907c908be30b92ee82e308bc0b8438984de0e22724c47b1bf5365623f8d949c8f198c96b4e45808e4c5a3e3c0450f8d390e03b937e9c8311f4a0f4e3d89164e2271cc059269d38ce04293389c5f0b5498046f180e21bc2399c6ed06b21cca44dc2311135233636b88cc9c5b1b644514e2b899a38f270ec05b20c1384e180937c9c1f150c9854e03810e477a700c05b23c937f625094989bf7197ca5a4df98cbe12cc89094b49bef195423b861b0cf24554a524df388fe198440490f5047a4f0c8804ded8cb2061c23f823c9bcf0abc9054de589ca199ca4649ed8cbe27b26f1c4ab028609826f0c5910c961bf42f485049bbf01d41b34dd59baa1ad41c791129bb70c4c2569113071a36926ecc1012881375615991409ba312bc09987b5284e098a6e7c2312229373633586550cf1372e8c782589b8b165432086808027033c01e80129b8719bc0db82589b8304cc0b04dbf8236096a6dec13321ed36ee2fd91169b6f12949c24db3895e1ec26d8c1cb094e0fda6d4c46308ae0a141a14da586ca0da406993bc9b43121c9d383be9b3b11cc9d14d958cc208fa6c7c07f23f923ae47585949b1b01649f74d378cce092a579d3350b0d2a863eb825a93db038c11f49cf8c1e359a47ed2770aa223ae90280810b212336029833d053915ee2bb857b0c95232e178926487c300ec35e86e707c2026c3ee87db22b246d426e85ff09e90f86373803b0d7a18543058f0109b90f7e1f0844d07bd1cce38a8732858b0b14132458d80ca163219dc6d706760a62463d17720b1228e02c84ec91031b3c9914647846a08dc323482780fa07aa3e7c07d02891b9635e852311d91a3621e8304855301d446642538d920aa202fce1d1c62017c465807b001e094c02f8e3100f6003c324815d0b291a2e0da8df287a7030c062821d060d0cc603983d28553011c3e7405f80be364213fc0470d9246ba129c231046e043c396811080bf38c4324805f1102003a046c08111d5017e02f85071c3a49a4198846115e60204743877c80bf38c4346808d0662094c70e84cd1c7a49ac02f82a911d6051c6d08e0f099a38f411b8235006209c413f803b01321f6c87d9245118d09fe13f8e40855313340468e3d055201940308dcc855313340468e3d046e08d402f803104e21a341988e1d24d6094c451427f846208dc715827f0dca38ea02fc68d0662387493584cd011a38f41298231046e017c0428081104e37544518923067a0bfc08b855b11fa00ec04c87dd0fb6456487d84db0d161cec1548e5091fb37e47208e6b1ca61bbc47e48a3904e231c4518e631c2600eca6648c7846208dc71c8e6b007238ec04c83210fba045c8ac9318914708c411b88a30642045c2ad827f248a4b64415427f9c56390401c827f262d228e6d78e2b1c763902346c649001e1a34440c0810b291a361298881001e366402f8db7006a02643ed90fb0d1a01fc72192451cf5219e17a8922904f056c4134025804a479a3e7c4db229246ba372c55b1a6d119645181fb246e208a046c08d1c610f4e37a9248811b005400780550662119c230808d053e0f4c8c192290a720d942328e150a42383a232c46508c20a7c2008d8d1c4e37cc1eb8cfc87a70194028805500660054129877d07a61b946f3815b01321f6c87d92451bd91b9602a877d00ca00cc12986e50fba1f6c8ac90fb248a1f3c9b18e8c8f9f014c3648e388dcb0264960815b1cfd0f4e1298de31cc61b940ad8e691cd502361988e1d011a056c39d8e8a811b0cc400a800f00a6023470383d300aa00cc12987cf10ce231c0fe809d0fba45648bb89cf1ca64cac71649cf802a003c02a80531c3a3cd41298e1d11461cec73948c79cca38cc72d88b78d924dd2451c6c92521219e00a825308ce08c423082f9251a371c1b49055155229dc0c3818d14c210bc55047cf802a003c0288dda87a700547ad408d86620054007805300a2) (q (ReplayFast.packedGroup 6 0x34346bb8bf70f6a1e046f98813277a3184a68c11d09363e629decdb103964ef416054878b460eb47ce94d1095a521c8c554d1a8e64aa2a63d44b27b9530e1508fc4a96b44e488045a38b464b6c2d18f9d075a530c704543d884a50f29e1cd9d1a3d4b7e5f689ed1abd3cd65eb89ed1a3538262d18f9d075a52d494884731c1251147ed84b310a643c4948837702a630f45b18f351a054b669028015240538262d18f9d075a52d49488473095e457c3b993c3288a12cc4298855101243d496c8e09070a4b7c9488473096621542438df306ee2f5a96cd445298e4b62a66d0dd0b2e04e418f54c7895e457c51d8233299a531c2448469225e0c5ca67874b1cae46aaa67d40d28421ad2a66c489095e08cc897915f299a531e38494c6a99b0e3c2318a3b0f0a503427c834321ba0a4435a54cb8eae1e92a64c767077d382642082651fc638247e281af10960f741ad8d028693121c39582910691531e25780ab2355530ea3991aaa97f37cc40954bd890e12a41c5819d297739741de828505221d9c352877b07f20feca5bc083058152d625494b70f6a28eca5a94b9846e19242c8859509fa0512a5bc23322be28eca5ad49f25b552b61b789f4a93f12a41c58487225e11a4961831728423e82a46c76707814a260cc81a10061168e1d68f9d095a4a248c5948d0b454b5611885510cce4be42c8488586fa4b522d1c34d08e6141ca22826725ba3f8c7ed84b30e6e215446b90f5110a168c2ad865d0f4e1c6c96c927d9d0649f2a35c767078548de119848920ba0674a2090f7293251ac9018053077a0f0c1c792370e9d52361be948725ab334c20892d4a90f0c4c8a086ff260e51ce3888e84a8d7450488986ff071e1e12a22c42708222de2a1ec411192d4a261d68f9d0c864a248a48804a4df49bc39b53058396378a944d18b0f06190c239826706fa50f2456d18b0f061e0451d838b095a08c42449305225e1a6c386862911aa22b436d86d30a8e153c1de903909fa4a22a1ecc2d19da2d54a11c495084e37746e151498e224522a10c70d0e81507e3868fa08c870e2c256831322264504321805f1b3209cc8c5871b1c7e3a0ca4f85531f41500e212842716854f2e249849518794f262138b62a78747ec46d93bd80fe098a055c285060e0c3405588daa75f236c03f90f6a74f12a43da538989a24ab29c2c1b904094dfe06e8d94a6fb104462b537588c611642338996a6e32e540dd8b32a6db118c22c83be826f04dc0185363851a02fc1864593832e00c2267c4cf0b254d7e132911d03cd4d76983846308b24d2a9abcb791ac606dc62b534f871e1d529a5c3bf0782015c14c4803900621629a3ccd3081e2d529a2c65d0cc230129a1c4ad0286459299ec5570e3149f6189848722820da493e834304e6034c03f8e3f050a0a3c83391130d4e4ce61c68030a603197432c8d84875b3e7405b9301075a4c9666e931f86e2343298cce8f101e23ec9cf8d749bbf1dd4a0b43ad895a337451b93250e36017c98f921d0e764cdc5fb84890cce417498c8249075a01e46ef533788fa198474791390f4d4c7e66e84031ae2507447a87d323161dcc99b843b263d4cde5c18d7526631d7ca115325a64a3372995c8ef21e2096a992d039263f0dec64f53019f3a02dc980531984621224333824b0af215fc2a5854f266618a298bc66704994c564048e8ea62313e43c2530f8eae0f127d0c7811f410eb6244912f075a06840cc8469063200c2985c19900614c06201930110094c263228590a60f0d949518368a60b1224118838b25ed4c0621692d8a5f71bf43c252dfa5aa3a3c96f52f9a316192c37e87510bd21e1297bc4ad0f021dec4cb51ff849247fc12552ef833a0f1296fcd9d180d265e897899708d14b7624a849118ad4b6e1bb837d19754a462499290a5b30df496ac47319a633ac24891231b394b2e03f9264a54701fc16151ff80a2044a402c37f06fa31f205bd1ff25461cb46b8865d0e561c9438d8a33146e017c05b8c61100a343424d92c31aa24aa421d8b831ea2204c87a87a10ebe35d2961c4a9281e1ed2954cc9f24270dd46864805895a4a0c8c58dd5255102de909873b095e1ed41338d0d0ee628cc51b84870806099487b81af00fa47ec09c8375193e10ec1428b830612022c05b94a3006235dc89d860b0eae081c3cd880511d1484e90e874524263432955cfcb1fa61e1c7e852a3a3fe232c686874124271c44905c375193d47fe905872d0e561c9438d84031476484c2ca85970c8a13ec95191ff091e117423987ab0966215487a87a30f4e1d5c32e875514961ad2951c71b00be121c897940d071e11a419c919aa4274a8c8ff811b0e5a1cac392871b08e6100c39d92ab091e12cc429885521e243d490987a6a55728ec02f84870f6a44bc95582851baa4ac405592bd80fe0c22958d19d240a447a955d1ab255345040a09264a3ff1d1490e91fea54728ec25781190f6a1cec87b84870e36017c8978139027e050c2398487080609941f691fb235610ec1428309016e00c489d87570f4623ec42d84b306ee4a462488d02a50712b48b2527381a6447a938c38f08d149be2d1926b910a235a927c1bb04a9492634e92378d321e1245ac8b50789484e318865d04b631b2905c8cb0e8247fe38891aaa3df11a489783170d6928ee2678a3aa3cf0a441a251e59bba) (ReplayFast.packedGroup 6 0xc1ca898d5107160fe41fb8e57077a1bdca7b80770e961b3402580310d6a08dca5e5513890e12dc68695131706105c7e283571fc5544e24384b71a1a482c1428305028e02cc053951118c24ac408e8f3906ae3d1aa88ca33146e5392905c487096e482aa87c7670789543614886cd077d502623f9111101e5022a85c075018a0bbe00b814485970b2c17182d71f590b2e75682cb1d550b6617782d905ae3ae2177cfcb05de3ab2a84d20f071a11a2a72c26529ca43daa83c07f01063ccaa82c0911ad5540e03b81e6a7d7105c5c15301828e44548c8823700be3664018871b021638fa78dc01903cd3a0e03c82c29c13287c3928dd49bb701e48fe48cb8962232a511c1db27d5287e3958e829197072c7048f1b25be51144658313223e041c1428231143e124423991232601287e5118a1f1bb54c0624393009e37072c1bf8b431c120e5c0a38f1aa6030d041a1810d0e364c043d351178c02445a9e4c1af04c94f0e88f8463077938260a381cb072e38248d588cb278610b4243828507160ef40bf84732a0623d4400837716c634549e480910c3a0822a81c42d0716395c3ab87a50f46197432c871b1b0a0434a7353c38396511494884730966215487a8377278553be25494eea9ff19742b387a68b33020c2cc54fd8cce4b5a95dd2bb0be13cd615f9163057a020c2fa4e31811e024465348cb83960dfc0a388cb1e6a38c496f83971e37382478d52df894a0abc8a04f1b828e329c0648f1b084e53fa79ac38b06ee121c8d58bd7050a10b423983bf077a1d5c0bf94b52221232e0e5837f1e6a38c40a383971c124b7c189837f090e0d0c465828529f94b7e239871b0e5a4d143d388f911f61f5442d92df2a03124420784b2a9fb051ca7e8ca7019253fe0488eae9c6311cc1898487163a2d0c3308285223e0d0c06e871b1c613cd61bb81cb23564a445b18d03081e11cc1428bd7090e12cc42a880921ea3cd4987872d1b514c3e888910102fe4c3aa7ed4fd0846103c64b54fd96f210345a154fb811e024c5c554f9895e4ebaa7bc38d02e60ef2a7ac463078953ce23987a4a9e30a142318da9223e1cb439d91f100920c22a77c7830f6953b6253826507da1ed2a75c11b290953a608d82548aa71c8c2a954e7850a0d12a72c1c3241d538e3968344a9c30c6c99e54df8c8a17c2984d3090be1537614583bca9b70a2c1e154d9895a0d9437f915ea9af1dcc3d654d5a4ce161aa69c19f077952fe23889ec8397072c21d8805039610eca5f8f1b86264f6c2568f1b231552fe0e5843b23554ef603a807d0441499610a82649e3749948a04e5d88c64c1a442c11b0b4713e42cb41cb9e36067424481cb0b460e2c72e83bd0db64ef48c545a38b46221278dc5a3039652fc78d838b055e36c41c58de7035e0abc252948506ca046c22c837d179230b46f984951026095278dc5a308e60df46698bc90922534c40488551e35534e1be8d9502b2334c2088fdaa97f168c4025487828649da93ec277267148de15d9140a10315a48404e318f4e260e89c8d948b47051c1cb85a30396260c243819d262e08c42398147095a38c493e912f0e361c94395923725ba0dfca4388fb10b612cca1e8dd50822288aa43c7a7290e19746545237895a48dc8af4983828e0e5c2d181cb062611cc256928323224504139837f1c6252fc4c188f909224b743ea8a23192e4b7c09b810b223d38c625691410716398c88a8e031c61260e256914104e60c4c2438473297e23e447d87d510b612cca1e8285223e0d0c06e871b0e4a1cac6ca805f13063752a5fc4ad22824a0c0a38313090e462c37f9307050a521c88f8343033e1cb48f854bd862e11a2975c1c925d5521e2438285290d522e90790f6a62f043498b41cb83964b6a9dec77b0ecd072ea45838b1cc611cc0e594bd277a046c93b934506ee3cd440788fb0f4a46ac3ab8e56a77b4f2c243838b06ee30f45eb8d210cde52fc12d41cb890e12a41c5823322be072c89787810ef6098c9de82851cae0ef40cb819f241e1a7c3b354c38eae3972a4fc0530225483e09f920ea9174a441bb8d0308e61044259885521ea4f0aa43c3bd078636a43ab871b0f45378693b8551027e378298fc6610f4d4afe24d825aa4df050495f5191846a0e348894f9d8cc211fca5a823c915b188c1134137827a04da159c28f033e0f0a055c5a3075a3e7428382b3170602ac66e931f290e46441a688ad17ee4cdc937871b085240e464f519198c212a45c18d0d023a1ed43b987831aee35d430585ab23214c7e2d18f9d075a0acc0558cdd08fa2e0c6a8931f23161dcc20b93e71ae9521e1339324a7cf1d7c30a93e6a07b12241c68199078240f43b346438342522a055ca37015612a432193632972527c3da5363946e08cca4f915e81572e0c6a880ab095a0c4c9ed8417268631840da8e0b1f1245ac88940ab970634340558c61023a4d8ca438711050a4ac418380790619521e6868d51193e512c20994c2a6c72e0c6a884171e7502ae6a88d0d170602ac64f84130542531c7e240ab895e1c4405542b38b460eb4a4382b3264a4524988cc9f06f63372159c5a3290e33741d68f9d264a462c1bd8c9f0e2202fc81c936306161c6c159933717ee4b5439786ab26224372937cbf7266e3f8c7ed871f24dd521e2d183ad1f3a121ca399487071612a43218e63297a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c66240929aa1d74c648758093072e051c055934727d7334c1be8d50a68f024c9a3862f27223f74aa1837d0c3a35aa9c8d44527d538c67188eaea68f051c9a38b55185a02440da8eaf1f1246b691391aca63343ac1cb8147039602ac6b580930396337498c8bf720ba51046ba8d7101ba1c7c2ce84d50adf15bc9c8941ca633024c98c50eb854a12b487547a3a88a3542193c3270f45551e36886cd07854aee27c92ba812302445aa5505aa0a550c1be8090aa8b050c1b3554397060df45aa554183325142402c805262154fe0dc81b518e55126a24836691d31aac351878490932124474553d8dfe1e12a9dc319288554e613a827306c91f2e15c87cb00fa0d9aa98d26f2a6120c61de952305310cce4188332aa6f538435a5535aa5e48420edc1db03aa00c2a99c08306c554c61b394a1057200c2a97c05100a60f0aa96c8fd11d653ee320855923fd38c6a7d8e31168554ae30a8d88a6cb098c2cb913b26c91ffe3ff80c28c87199c24486429bc337848af55299706182c6bb54dd8b5e192aa45c489034253729a3d34719b951e688d948aa617200410240f9891208c4333905d113603e49858e86a78b1d5c0bf9478949f16542cb85572789292e5258a4f00614d86a9193610779549e87a93a2aa4b23bc9d15523877a1b6c1e05521891206841e180530489288e2538a229e030e2c78052dba5b64c92a8fc3bf0dae4d2aa8ec47d2745080e40a88010405536e183830d00f245b2152c0931196536c1bb82a4a9b7232c04992db1a191a5e0cf94da854b0dc466e42a3854a0a8c34b551b80fa0782465c4a311954c6698c8cdcaa0b54145c15519a40a00549085517895e0994a8ac55122be4abc2c85513a21e4402a88c5631c8902460488ce2a813061ca04550d8852081a2edc7750b5617fc0dd85daa96b0e2c73147c58f8a026a747d4b51d1d541e2519506aa07203ca81534181b2155c9a0550b8da61b3439e55078f7212ea465c7b90f650b6616c88cb1d5d53c60d78204a2434484259540380a247ca9e1c7750b56372e3378dcaa0eb196c83a5301a40a00548f852a98392098a909c4f90be146ae1338c60a0eb061c11e4f51859e3f1279cc1cf0f950ebe23183af06853b26a018c9f08522e0a753d1ab25510eae24383ab278502de276934900aa0d02049c0b7095a024a752c0f701b53a8623f89ec91970bb41699074886f0b447644093816e123c4658397028e128c25784a91a1a31846a8809308060eb46b5843708762e0c7a881b52a1910de05b84a31196327c46580b70946484a049c8cb016e128c68684af18c204742548d5108ba121c1cb843701260a1472b83bd0eae4c045c181b52a0e45a420b8f888127354464f82bf28960af48d280931d4e3a9404183d51d4110de46580b7094634342578c61023a12a46a8845d090e051c79c82851cae0ef43ab9301170606d41428487060a10dc79e8f32a603232c05b84a308be121c0ce93011aea2fdc407865908fe23ec3d4871b06853ce646580b7094634342548d51193e0a841cb8093095e318408e814701563ab4a858f38a60305fc0ce8bf7226b11fc8884f3f89f6165a704d40d267a1ad221bc075256102de89a88cb086e28cc51b80b71c120ae49804e09816e0c4c21b88cb226a28cc51b8e0924e5024e0a380931e7d1ebe1d98244886f02dc3d7842b086e44d418992729c130c4c243828506861c6c02f8e08a4e7462c37f9306a26b450405b47afa26a02da15bc38b07ed02de4658397028e0adc20180b70f5e34349398c61093654449545273856e02dc939842d29f149ce967915e8f5f10dc96787b90f5d02de15b840311960e5c0a392731a1a02dc630849b29e2544621d842d170635440da8f51102a0eb44008d6b01221874103550d902a024430e8801040d53c64659273255102de46592731a1a0dd44659273193e04649b180b6a34f1d2c1e247ff80ee469a05bc8cb24e60adc21d8b83028e02dc6b5861d0122100c3ff530f89aa42a23ffcd6b1706099487b81af040e1ffc40490f5261e439c9968d7109ce35d406184d51d614c3e142848717ee53c423f930eaa0723ec3d453c3866e11a29b1c26500fa43da996c4870342041c1225299a65a0912939c4872531482e9078260902320443d04f43890e543279ed4f700ee078277ec6f70f693a8e8ce9205068d376e27c8590856f232c2438147096e28dc5198d0d2416544c1428ddb07160ad415b8e57077a3cf418686cd1e863184958811d1d4637240aa94bd08d23bf435a80510e9647b40b983fa9e87121c46584b7072e051ca4e90ff1aee18a45c1860b1d6e024479fc0ab1ad53cf64659513050a121c6ed838b077a482c15a84b71a1a28dc1cb81471e863cf463092b1023a372423491ed032e02ac0614f3d9e86121c46584b7028e43fc9b180c29bb7544c142920b090e12dc6868ddb061a1bec8b6807f01060984630811d1d46056c79f4ddb890e12dc6a89513050a482c6868a33146e051c03c8ddb17063cf463092b1023a06d479994f703c13cf61328f43050a121ca7b95031e7a43da7a1c285090e012c02493c29e7b528c8f692729bb7482c03c8ddb2a260bec8b18487096e35446868147016602fc6b5951118c24ac408e8f3d1e963d0c79d83d50a2e3ccc1098f40aa27121c25b92a8a417121c25b8d0d146628dc9058285060a) (ReplayFast.packedGroup 6 0x8c4257912f22be0c141468a3b2b7956fe049915f0ee656e2aded4a3207a483a353c489046244bc474918f24e211a43c2838d0d4e483a3d7c3312b7505e6a2084af275e457cad387b9088605e43bf87790f5e53343ff950906115506907838d2a8154262448231095e44bc51d920f03321c62a66c489046212bc89784f9299a28eca8447af89121eba0bcc13f091208c489788e9231e49c42348785071a05e4353920a839712bc049915f0ee6569c0d081cb2a4256f4add95b3092611cc25988570fa62a7414583c30eae186c3cd55b3ab662b2aadec4af0396457c04995210ee656f2a90c48929325104a9092490e9e20120e5c4af0396099238cc70f0e761ad43b3855729ea1c62adec3312b730ddc1be8cb72b6711cc9f3548d8e2246028e5c66b0c690cc61bb837d1689072e0d08019027e04e48af95a7091247fc122923300aa014c0e589cb03cd072e25793af0126457c24482312932438cadc843b042a463c93887851dfa1bf40e591b30662413e302861719490cc67e48eb71ff63fb41bb850f0661377e13191cf03b5279624481a1123b548ca46489b8cd6175a18dc47d1961007e00f91ca8127377c2448231095e44bc8af95a70f7241a4133826526c6226c09c891d0636413c1c5877b07da0684a9180932aed0c6e24491ff0636272e2f691f6923b27944e583711239377e8af87732b4e12bc24482310f7243fc133949920ba5104871906904ca363cad892492406014c8c781af24e211a43c28767070a3bf4a9084030876377c8d995b308fa31daaddca6714de36743af860f08222392adcd5a7091212bc834813904ca06bc8af82670ee608c489781cd21c656dc924831f24e211a43b383852a42100c21d95b9153a2b0aadcc49107ba210c87a8a9d1b3a2b2a54ec36f06e62a72adbc1cd29ca1ac635886a70f0956d61ba836d1569377e47788f510821f4c1ee84971a12377c68555b3ab6656d41bd8375196156d69d18c9aab674e8c576431b8912079c18d8199048956c667d8adf06e2332a049c6ad0d36024c82755afaa06497c74a55ad8266526aad5c0b902cd56a62538dbcab4f04cc834557f9c3a50e490d8586a63f11fc40490f51b2a4c7c06e957ea81712846de5371855e502a9abd37126ad55e63b0957888cb00ec23250e5a1ca0fbaad2c09b103a46ba012d587004a1ad2177c07505de030aa9fc6d70539209e88d8826aa37446ca8d5371aa7e4dc2203c407192e32342028c9eab47041cad0c19b048946fe3119212a237009c01081448057446c8df4025804a00ac0a2559f88760a2c0598304ab3b0e1c9c8c4992721566e115822d1755091e333819b048d553e0e2954ea62f122c98b559989420992ab3c1852acd080e0da820304b1565e23683a6848f042412340898a060222acac4730f4d564e41e84510f910f661a783d8a553483c9548030ab231bf48df558f8ec21dac81a558d88f21ea2a6dc6990dae536aa3cc11b0b2d226e118912f0cce226c2a8911d28f152a6a2294a907bd0f6e1c38491288a52a41ed555388ee554aac5cfd1069e1f22ac4c18d1ef1561e0148023028956163ba85ff0f35560e8308fa0ab0309e4abfc71b068955f624b9398a70b182c9c2480d870e2032abdd3111b2955e63af8d46aaef3e843da5575880a5112aabd5752aae34d2abac41d08163542ab9c39307f155c61c383a4aadf16c43aa556d9e0e05647ed556b872a11a2a9bc2710c8e00c423483952a6d07063b2865903124f3a0dec1c1001606f2ab4c4f90a99559e0c48c06aacb540c89c93b6aac7106c8908e5a850f0a1c059830caac309c41398306aabf012408851118cc24442aaec7832315441e28c86f5220d556e2ff93c6aaaf10446954db7aaae36daaacc7b92439555e2318de6aaab1ee4065530ba616202aaa9d13710aa554620e84b2874311fc1d0554f8722379aaa6c34300a6552e368829aaa93203c47d9142aa871b441a255058e36161a988c80f11f64492888d31122490e8640490f522220e84880550388ee196c0c6823ca7d319840c693e8a9a72154a22c49109654fae02581a2a4e70c4c9394e9589323a529efc7611d1d49ce9399140a0cb016c8325391837619bc1ee93df04b14d1e3668768a63303742c34407880e34ac20c8d50880f101c2068d34a62323e43ea8e5aa50f006401080c0a413198423f95031b2943ae1a383431ea3014c9434f1b8052006c0884e319ea23f7a51bc05107892016029805107790c6e18d8f1b02251f2e388830c8f47012c182431b803e005408942a58516534a0e5c70909f6152a017c2a504ce00ba064d3910f4502ae24483ac81271d9ca904091906201341de402fa1d60244049802f085a2012017d0eb054a0244252838b072e051c0e580ab01920abc6f383f906ca54e43e5878308b20c6c0f19209005e548c7d040c9828e03247648e30839743ac1528091094a0e2c0e58a3714664c441578de707f20d940e2877b0f02116418d95310d6a067ca91531181262012875d38701210eb60ce93612881024698c809327d64c64875840301260e5c0a39311075a02441be934718c11876a22861d0c2a35faa22cb930c262e2a9a3c62f028e550c1be9505036a35d430a8eb7235a3e32913d22701854c4698c90eb012610ec0e59310812333745aa8c2d19c6024423992dd036a18742598803040d)) (q (ReplayFast.packedGroup 6 0x575638883092692153aad8c7492b7256c2ae3d0f5283956c6ad895c7186556e6adc8c1d06ee2a32adcc36f06fa2a3aa96c85310aa43c487a87190cda096a38cc6052ba9035e00e8489046244bc3da871901ad47fe0ce94412466088238cc489026a04bc0948a3b2bae4a2474382450c7e190407d95c10b2200c495792fe81af1ed42448231225e007438c86a524e21de4aeb80d725aa0504a7d95db0a0a164272ec66d092a2a8238cc01d0126122438c92d50cce54b41254719a3fe17e43da801d091253ecae08591255e1c640ce94410442034c02481128e331224a7d8591003a1ed4ae08a3b23fe1dcc118912f0236024c3dc913b293e19b424a825b21e2214c38c9203048a066493781cb2b6e1ebcadc95bc8e331ee48ff913b01021ed437e8a3b091208c4897801d0126005c0d08145048a01240298e5d0e320c343a095d98806572638d8e78a93f57241be860f152d39762218e5d26c147fe3da8489046244bc00e95d925aa050409d949f003a1224118912f0f6a576496a81410276576c8ff4c8faba646cc64755df86fa302aae8d5d1182557765468379151547fe24491ff0c8228ec2c892890dfa4abc12287850226015402485e30442401c7f68eb71eea3e340ad852103de29aaaedc48923fe1904ae0949f94760e3c3a59289078a527c12255d98f6a007404984891b1e575caec84890ce254b4a20824504960bbc31781a10cce3adc80c90071f923c34273815b06ae3fb42b28ac8abb35704a9686410495575e24482310d56463c93855d59b3a31baae9d5d3154a31dc64c8c130b3e19b431a55d3aba21d2424c8adf06f6332aae8cc2306f62a5289dc61b2275573e33684952b9b377412d55cb89361d2220acc13082a3132ae4cc250c2630a234fc66d0d3d571e24b8749212b2a541b88c22a0e710446104f23892230c276bd073212a420c7918ed70082055473455c5a0e60d5c84a55c38b42167c68749cf8c2e273aae0cddb25f61642650c59f194156fe1b68371154956f63078abaab6f11bc259944506fa12545494c658cda19ac632861318dd54263028c2aa6cb4d9433695090932096c87888a50cf6181457795b38b3e35baa84c6051a9d4d963028c5ea5a3183c6344f439e861ab4647c7ff25a2302a356cc8f193a1ab460952d18ffe0df45454f439e864b446658cdb0d5a308a968c7ff06fe2a327a1c37906f62b7c5778a950d5b19bc34fc49925a1007634f91cf099e12a43da9365003a1e043bd8489046244bc1c584690d5a066401895312b660c7c7d08321281a0a44a848f430e81542625487b529de10b41f586710c52165c3a084fd00f6499ca8455b38d3e55062ab85948d5b473c26784a90f6a1e043bd8489046244bc1c5846902f210b41f583670d5a52f4a068fa10522439681e83c48d5b0c7c34d92988d3f08c424484a9071611a406b87b526ca00743c0877b225e53bc049869f033253dc3569115297a56cc01290e505225502ad9c10102d1550619086710c52009439587410e1a1b3ca84c22f04a73f2475b8fed202e3edc80382d30a42158c12954f780ea533651d80308d3f08c424484a9071611a406b87b50ef644bc0bc869f07da4454a6682451d0e53b632088eaa99b04040978a3b284f0934018863f02f94d961c58489033a10bc0bc46ad803a12a43da877b091208c4897838b08d21a7c0cc86ad147654c2356c4a90f6a1dec1188489071611a4897801d0d3e066406b831f0d5a00c404090dc8d3f0e2c244817907da10b494c869f0d36463ca98817d0c7e3a1a94cc2992a1d00760d0801d052716543208e86803b007425487b50f021dec2448231225e0a4ca06828f020e0d12149c4890342190c1499233048944ee3078b7e955f18145a9499786f20dbc59a4293891212a43da838b03421dec00e87810462024c557899705260f14963903d8d9a1d0260acf8d1fda40548d98ffb0a1a3052557c015002e051407d816895471ffc4f2c9e5181a0dbc60549e586e60de460e47ff8cda12549684093812641a2358c423081e2a8a0bcc3c10e962472049c09302f22abc3ff84af22be1224118912f0d6227946efca3b241d27962448231071a066494c94f68d631ac451d95408d63492481e86b1241d1ffe257915f091208c489794cd095e4d0c9d7915f2b4e12243dc8443050a27941318ddf06121ffc9b292c70e81377e388942693cb0a142448231095e44bc8af87b913ca0c2477e873b2a1228ec6d48751241e06643a5913b02f927962448231095e44bc8af830314761d0490792c7071a2792557c1790126122411884af225e457c1c5877b155e11a409f94ed123a06645c8ca3b23d92a7e3078b90866321f433e4179a65a024e1338093091208c4257912f22be05e41c5846906622abc8258a9e955f133c6ef4a9f8272463c356869b241e076c81e49e583320f12198c38b22be1dec87f87732b4e2794201842d066256e4ad94a9d953a2abc1bc8a9eab672a74ad94c7586fa0ddc1bf8c74aa43186c3ce433186622a7453146a78e061d020bcd15f095e08c40bc86430aa2199c93b86a71bb637820bcc093091208c4257912f22be569c0bc840303965484a66d5b704c9072e21381cb0822299a0e5c41116920dc45ac4179895e43dc25793af0126457c3b995a70396480ca2081790f5e1a9ca6687ff2b7e56cc54e81390912) (q (ReplayFast.packedGroup 6 0x54e47044141803a439433884a90f6a1e04a778a3b022a2abc3138a47069a0504a9c850521ba3e84ada873b258e1b5c36a953111a323448038fed0a3e4052adad5390ce2189c3a091810da21b344329531845e10bc1e18197033e54c2432d0171e1a401c7f6832f10c9291eada801529f6139c2178a46ab6b141490b54fb80fa01fc15b4a478ce2189c08a82ef045e3adc78690071fda14840ac8a46955f1ee400e90e509521ed43c0877b29de19c4334811b147647c40a0813b283e1cec963871b022a19c43298aaf0bf218a4217914929f6543cae88a7f15da1f46336875f0fa1543e3ff95dca9f755b4a578ab70b3e402478582eb01c62ecaa57c7ff06fe577a557d539069a141c1c588d1207e2abc21791492a3e11641b283f5044e088c05a8592955f186c89d837d155d234678690072032405439b8e5311a23edc8ac93490f823fb2a0fc4a92a721ed451d874129c2507a8f8d11b2972134432593210aae485c01280750e1a1d0436a854aa1cb12a43da87810ef60e2c51d801d046652bc08a91f11e36121ca5e8051051e50348728fa0a95f08cc25487b50f021dec1c58a3b295e121ca5e912f281a3e84aa18740a95f050c11984a90f6a1deca778671003a19a43dc826521fe47ec0ea862909a2192c9908557295e2b261178ac79e1a401c80c8fc902b20d5c563859b159152be338862928ef4bec9dec7410a8e1b5439752fb8e22201297cc75f24112ae6564836f15712ade5f8933719ad22ae32994f290eb133c43a836f295d21d630b8ab6899f0df41bb860519710a4e1b88d0a8407163c97c88ea81af3f7480a878f2039024e3da927125f5007606b84cf0406165c2ca86410ab21ee400e887501261224080824d223e09d445540938f72007406b820310ea19c42cb85950c82443491c85590aae133c93b8093091208c414988ab00461a8489791690e5e1eac3a094890e22474a149c0d705254d862448231267344bc885d33908d13c8e79195d690eb1654320910d088616542ac86410b2e133c244911311560934080887491574a2403d816690eb1224126936101f611741c6838f0f6a00c437e94830f09080e06b848904064ba488545318cfa532445592bd10ea285c63f8ac51a0a053c3828530a57b22c442d8403087631d40e551ed86ce47b421d928c942f0d641aa8fce900b285c40251ed895a462ca878368a07b40fc27c8cb18c1e185c57a4c778c1e2beca0e8aba98eb1254af14a9d984630cc1b88a94900b2014ada95bf18ed20166588c7f06f62b123a7c8052a5e1d3c369903c942f31d454e420381ae024c3dc8203227647b450b51ff8d4a1a643b351eda65a57ac24a84cf091216542cb86410ab23a1c0cc91ff251247b413891132bb20d0a8ffc4fd0a0608ba889c27104ee47fa101c0930f72035c00e911306424a0c33885950b2e190491c91631d0e40648038f411f9205fc0a9835900d636bc5318ac3151e2b1416982d1092219b4101511381ae285e93b848929f6165206bc0d721ce444c06b94770ca6046c00e809309121ee450b913b26ca273c885920589f247da50bd11301ae51dc9968653023600743dc92bd0e921264609848f1426285c8c8926ea227035ca3b801d012608c4af485f92bce0674a2093bd22264812af3d5e901ae4cb451d95e7095a4644a9c926eabcf17e406b9477265a0074049951b2bce01d404085910c8a17c4117854d0a921c3427655e78126035ca3b801d2a3617e49968489233a3a8c90292b12bce0d0439d824b01824d2431f854f0be608baaf5c61b0c1e2cbaaf4c0d728ee194c08d87ff257951de9968489020204bc0948a3b048a066494491ed04e20d0295ec65301ae007404982310f724af4a2095e9222712b49399113143e0a14a3b55e98236481403a807f0f86532295ec0d7265a4af425691912a7228ec93752bd81ae024c3dc867103960b1c14292bd200e40649588075010201fc75b8ffb1f92145482b52bda47218bc90b871100ea4af2af3d5871476481490b8349091208c43d586fd24e23822a3bc74f087651daaf2c28529ce447c39d845f11b60c22a87c46302f153260e58c1398261d22791c4931e451f0e14287c298271ffc1d6c49b093233ea0e5c3ad03960ddc1bf8c0c875b2a3c54a83731515072e61983751825035e00e809309121ee406b845d091e12b40e583ad1a6f040c69b51ff8d661a84a64499984e21acc350950e875b194c08d848913320674a20910b246619042c8916329960eb4a9684030bf247fc0d795b70c0a273c6ed8d0b193a0db466d55b793ca56c412a552d8e922a8e5518c1318660db461154cb887608a41859229043d266651d8129025e046c244952d2276532c94482710d661a844cc87670cda0efc12d84032b6343c4af254cb8ca61224a65552d8ca628ec338874913324a2474386410b22458c91c90191f92575c1ab8c3293332664498898513221c7c2138e788397035c25680932236072c82e86430cce23f447941cb81ae1eac256848f0236007404984890f7219c432994fb25b25104125951b0c7e164491c85f32b6244ec30d952d155e072cadb55e590a6578e23984b2a997575c336825b102643c487a885308e612cc20194cb0781265e2fc8ddb2baa186c4cb8aaeabaf575c61490732bc33674aedc4732245575e1b78b23186e30c438f840f1cf1) (ReplayFast.packedGroup 6 0x2de02e85510b22457c37e84af0466020451d87b90a0a04fc05b848720a61cb48978711011a560c08587850126483c1c7874b066a36841e28197088502de02e85510b2202048af86fd0a0a04fc0a184af046628ec00e87b90ce202dc9d788e90f0a1acc3a8874b26be083439d857b0b0220141a4862925c6499418543498a0e153c05f88d505fa4c3c101903f202a3c3480c8e531f6d080e0ac8f0d099e44ea0a0c6050c1e35ca05bc13f22be1bf4257877b209602da09fc729284102de1c587672a6a023439194b12a6200b400d82731b620692046c7410b0e1c44933405d947600743388669028204fc02e8487016e02342c890dd0c8a19242ac82030692462c3e785f68693121c3d5877f0ef244bca068ac9148e0a4498083448407007451d86710cd2050409f805d090e02dc04685910ab21ee4313820323161ed49808145104e117c247807500fe0d1c563871b139e08bc73c8403044d080e00e8a3b0ce219a40a0813f00ba121c05b808d0b22156432490dd0f721eac924912f18ee492433886270ca64c046c78145104e2b1c03a89cf207e08bc632822704421f0c95e83b325fa19ec8d985a11941023604082030a020d248c5958722c63a8c04685ad28190d2628087af299e1de478d940d1c7d080e04085051c061bf4046918b22362ada05bc05d090e04fc51d801d0406164486e86490ab202dc3d5874d225e1dfc3bc940d28422b2205bc48723161ed4980814508be0d2403a80b7068e1cec2a5474d8406164432490dd00ba121c09f814114761eac924912f0e9a31de6ea92728e9b49242c885590ca6046c3dc8145002a01d4276854b0a921c44647420380ba121c3dc801d027e19c40a086690ca6046c04084f909f6467434f8461091e12b410193212562458c75191f106921c6c39d874d016e31dc647c5f9299131de3298bf926ca39e420188d497f340647e4835711a11a7e27c84870126017ca5c871b207249ca02ec7b9003a04fc33881410cd2045402e918b0f6a118434f8bf90b22485c322807d00fe17dc3138ac710eb21d44e74bf9a236045433886690ca6046c2c7808122c64c8455b9333158e273c81e949f1cba16842cf95c306de337a55bc5050d4a134234fd18b156e164490b864500fa17dc34f869d0d3247c234fd18b21ba1a7a55bc4f909f647c434e86ab0d3f1cbc106d2fb0e81017600e81150f7204fc33881410cd2046c51d87ab0d3e1ebc2c890dd0c8a2adc3bf877915921a8402e8d8f25460d34387828d0e824b1c36a820d0c5e10ec56183c2841b194c2f888d1035e273ca4f8e5d0cfe204c87a8c770b42167c1be8cde80bb28ec09f87ab0f72007408d81410d3e19c433481150f5e437455b877f0ef22b242c886450ca601743a092c70dae08342f885f90c5e323c21d8306841b01f41068309060e10ec913405d947604fc3d587b9003a046c0a0869f0ce219a408a87af21ba2adc3bf877915921a842c8864523021c3c36886cd041a17c4317880506ca118c9b6821b043a01740be926e841b01f490b836508c611649b683c5041a110a55bc1150ce2194c924862709ca1cbc43289cf207e3194a4f84951cba096c2d0859f10262fe498a8cde8f5f020437e800f299e141234fc7ab0ee6007408a87b9027e19c40a086690ca6046c51d85070f5e13e43bf877921ba2b243868741277a1c6c36b85f90c464c3c34f86530ffe341464d842706fa297a34fcab7152a1a7c56f4ab78b3e2ada987d00d20123c2c7298fb49a0b1ffc64d846f06fa56ec9f38a9699372e64614940916412b2635a953900491ebe329811b11d2492439787410e221c2495187850d660e3c3a8874b011a20149ae93070886116456183c50f5e17e4ae994af2a1d2b0e0cb819f24dd1ebe9a48e130a9102360469320827f19c400e8669147608cc257915f0f5e121c897813f0efe1de4a67940d21ba1d0435a86d1155f1b348f9834506860144a7a413f895e08cc3d78487225e2abc0a08143275e457c00e8a3b0f72492409f94e5051e567cada924909ca1dcc20192fd0e821c6c96386710c4e46cc5618ac91549320e1c690e49593273c56483751766326c3af943a9593570c6838d09261e3412561c6710c4e2b0c81f837f209d2b0e5648ac3092639e2561cac3092239e2564c37f06ee320cae1875f219104fe243813f0272050c8af84af0f72099489881e700320e340b9811102f2579422147af955e12bc0a08143275e457c3b9813f0272007451d87b9159252643d755318d6a1d9c13883c2a99f17a499047af822a19c43178ac7139e186c3d74ac9895e4ebc8af88e924921cbc3a08efd0e261e14359838f0ea22b24acf803125d643960cb817c959319c4313811515912abe8af84af0466050451d801d0ce22abc243912f21ca13e43bf877921ba533a872c4af0466121c897915f0cd228ec3dc88e9249243949af953124ca5394adad15b056554c62578233090e44bc51d94e5051e02d42a685490e7601541a25477a6920f129afc58f2b214396924813f0cd218a4132935f03ce163c00c838d02e613b40bc85470a920c0c2214aaf8286457c25787b9155e13e486e82650bce51da557c1410286457c47492490e5e1d043dc92fa828319c400e8669147653bc25487b50ef61e048728141148e4c04ac391f1281a1d041a294e70da24bf2523c313143e)))) (q (q (ReplayFast.packedGroup 6 0xb2482b46f3826a04bc1608507025204cc08d814704e24d2435a838f0e9617e42a2816900a6488c0188487066a55ac0a287ab182655bc1da84151f8a3abc7ec8fd71fce1bcc3e8c03b05a6473220ac415084a104460847cf9f8a3abc7f18fd7007639a23a5c1470a921d2c05d815d03961e368038fed1f923fec786877180e62bda3aacc1315451d2e3bc921e8dcb12a43bd95728a63003409a812f0e120b04386873b025204cc338801d0cd228ec3dc858f24ce13e429c853d02d21b9412981410e96121c1a1845f08ce09d4298474b822e265c00c80510452088421781ea84a7094c80b832d1f6d1b96386870904e2191c02980312642488c2d883351c111a7e3d587512b82134421781c5056d14c618b95910f690fae184842d11b50ec634f928c856320e4398426988b2118c10d842f22ea0f120e5c61b0761027e03d804d0189003600685950aae007493b85970396027c1a6918b25060d9ca4282b1022a466c81e82690e821cbc36a92490bc62342134c73b291a460c432409f839609a400e800d24ee16542ac859714760fac3a0809f0a623c6caaf92c322c60c22298c7410e56121c2cb9277147619c48cd8341207a09d4961916306124704298409f8e8216542ab859724ee19c408a872f23361b5481e853122c6027c34fd4ef1c05027e2cb850709f2291c186853b013e40647868e53202914c61838bf9087648e21f5c1cb04d20074006867124ee16542ab859714761ceca4686f90e221c3c1f58531090e539c6d491f306863c6c02886e48a6304548cd903d10c90fae91c8627087653bc28185e322c61ed4182845d08aa4a3c1de41cb84d21ee400e800d24ee41a42cb84ef0b2a15643298a3b07d6371c40284870d3e1d2c3a091b30e361cac3aa919b02223c6caaf874f00a2006400a92c30886072c3368771044217e4298815318251dc60e585950c8a165c51d81af255e07ac3da8a4f091e4d3c12c875710211d2e243873b0df22abc389469f8f72007400692770b2e41a413483eb100a121c6e385950ab2155c3298a3b1e7e1d2c3a091b30e361d548cd81111e360ce4aaf874f00aa4b0c34f854f0886123c2fc81cb0cda1d2433c8a17257a31fa3aad03d15162aa43e88a768e97121c39d870d23e60d141a1801b00a2118c372c45f0d6a0f143a587b487d7165c256918b06ce512415c836907d61d349b692c7283d09a600e800d0ce249dc2ca85570c8a165c51d8271269209a4142828d022a1cbc8cd8741207a1be438882f51c26219435a862f0c4e532c1c785e307761d52134c271001a16542ab8597147609a48c5836728920ae43a68fa10dae507a134c00d24ee4d2413887b9003a19c483485950ab2191432985971476371c4028291051e04448cd903d04d22fe491c86e50c4e140c52785e500620e3c87246e58f72007493b8597100a0a442ca8559051e04448cd82690e820cdc1388a3b2586191427e869f00621174247819702fa06bc0e584fb8cda459c12c42698e761be438985070a723d0480b8f0d04d23fb21d9c43b03490ec63028a9e863b0ec48b8414587163d62085d24922b502de97f8030811b19ac33c405d8c36185c59e40259f6e3c347f690150dca401a00bc48700aa016445a400d947601742a88591010202dc006848720a61cb48ce86f91d460d1c1a184ad143e04ec0859536801b1ee405b805d0aa21644040811b14760234163800d0e9a00943a087230e521f3c8c588fd028a005c27585850c7e193418e83b30bf2304c267d5b915390ece16391630be6546c21d908b0766056481e901d1f921bcc10143b39e1a3c3c3c68f16863b02040a2801709d619c428286270dc221d4101d0151fda3c347339006804b15442c8808114761cec38780250f9e462c47e8145002e0832012c55329c20c740a2400d811a1ee400e80b700ba15442c880810236376c27d813f0e221d0438d872300be0ecc8c587b511fa446c0a2802508ba12a40f58017001a45f429b853323422b0c81f901d2252406a006d1630ab61614006863f0c9a0c1c1858755017e14ec41287712116080c81f8c1314bd0ece38d805f0aa2164427d8ddb0ce2156c51d87ab258e2b2435987510ef64d7c2bd864d0b020ecc1a68827148e133c28382c70a9e18a40f68ac3110e16948048fdb0f2a403a443c87f110e233c3f28737013a3af2561cac31e16055475a4ac382b2056c74d4a4788760bdc314854e904f209c006c507058e0e5c338843b0c52153c17e930f001a056481f8fb7202a3fb4372d0191c323f22006cf0d1e263c247878f031e0a003437243b38ee6141c08d918f1b1e024c1d988278616133e29d88d4876719c4201843b076218a49878203207e304c6828a9c811b1ee400e80b700ba15442c88a3b011a133c3a087230e520ecc3e7c0810f561bf456487790a091d36a7784a90a0a1e043da44cf8aa21644040873b23a61be4389926729de1b4436685872a324844256930700a20d262318459078902363dc801d016e017409f808d0e761c8c1a483b3a31620121a4c71b00be15442c884fb1bb6046c51d87ab258e2b24359838f0ef64d7c3268805260e4d7422c844315860f1474685f91e8502362a8859109f6376c0469519242212b48c5941f260e014c028878508c611648d340b780ba15442c884af22be02dc2f68264841b1cec38784eb0b0d) (q (ReplayFast.packedGroup 6 0xc1413481688e33319432987192a1223e43ea887d1bf61d3c33d460398ca273c968849504b6204c87a887506de337c3018ce690eb367468b477d98263b5c3be887518b2317c611859b239521d643a907301d20dbc7938e9d1e52148461a477d984e30dc1b78c5a8bd310ec17f822f04a5163e3a0812f026a28ec2c791d3076217a43bc8e1f1c0e364486f83570efa279c35a43b98e1e456c3858a3b071610b43a6877b1cae164486e95310c924d047d083b90feb09cc18246ad801a01740948135003a19c405e87110e821fd4356843b061a3a1414588d1822e05a2356d23902d21ab42a5487597360dbc5cc47f58e2257542a7854d22c64d24216830c8e9f2e8c2cd8ba48e13531c7c293a68de7141455b86a50d3200640bb92988bd7163c47e45318e36017c243853102d203f419c93388a6302b437943ed84e21b5c43a872e87631d343b842a9890e4ea2134c6b300a6045c0188487066a55aa02ec00d147600743dc867104d21d0429883b10b22437432283ed00ba18bc313821d042608642fb92c70ef21dfc1e186d72a61017600683ed02ba1ee400e82690a620ec486e874119821c6c094812f026a04cc51d814700ba115424387b50e5e3e1496386a10dae1e3441289cf0786279420184951cf1017600683ed02ba1ee400e82690a620ec42c886450e82330438d805f025204bc09a8a3b055217aca63871b00be051c3c691b300ba02b437987ab0bde413a379c7b5225e4ce4963882529e917ae1c584a910ca4d02154c00d02ba164432290dd19821c6c094812f026a04cc08d86531476051c3dc82710dae0134412872f018e00c44328875071a531c24787ab02fa1e342f78211139e31941e082a90eae096c40990f529e50fb6298800d04d21d0438d81350266046c329801d0f7219c40b480dd12460fb42fc862729de531c60991b3182e4be45cb43ed801a09a43a0816912461ee400e853107623304094812f026a04cc08d86530bd6115424387b5022e3e14963952f08061bcc8d994ef085e0fb402e8c148bd70034134874102d21ee400e85310e36017c09481350266046c32985eb022e3ecc3a7814508061bce22186f3139e1d522f5c00d04d21d040b489230f72007429883b10b221914660871b00be04a409781350266046c51d814701fa0ce443294c723664ce424787ab0bde17ac9fd89bb136626bc4da87f5137117ae2f78709209e40543738ffa87631d04660871b00be04bc099811b0ce219a4329858f07621d343b887b5091e23f42f5815d17f2273c154866d04b6204c87a95948bd719c433487410e36017c2c788fd025e1d343b887b508aa04a409a813302d2248c46885ea91fb4ccc31348d188aa117439586d3146e045a3b8d3210dfa533c52045eb876246cc33886690e821c6c02f93210bd61a942808767156e0e340bb83c48bd7194c08d874d110e19c433487410e36017c9908a3b0a0a533c2f587b5224e089c24784030ee239e44d84887888601747ee8c13082921d62438337051e442a432c4a9225e4b0a41ccc5918b6313462e8c5f0feb1dd485b47718ca614142d6940d0ece547c201952d139e2794239866d2b9914c600682690e8204d4099811b0ca6051c3dc85310176057405887f51ea619c42a385f90c5253bca638443182610547ed8fc51e0e3f643b88fd68feb371c27c853b0a6e072c5fc45318ce2007400682690e821c6c02f81350cd2194c0b489230d5a152c2a78dc7264246cc29846ad8daa475a298c4f9001a04d46e3858f0266046c3dc86710bf248e434f87b5091e12a43a486ad0553105473c4269801a04a409781350266046c51d8147003a1ee439d826923020aa42c886450fea14c40ae834510721a9435486991dfa1d9c412845d08aa0f1241cc67105821c4c35088252a8e100c41c878d043a18ba41cc9cf13ca209e23995ce904b012c2c980c68a6328ec099812f0252460415485910c8a1fd486e81350236194c0b485310d4a1aa434c8efd0df61d9c22a845f104e0d0c412453182d228ec099812f0252460415485910c8a1fd409a811b0ca619c416087130d421b3429888270bf218bc217821b0eaa121c9fd838d0789209e09481690a62100c09781350266046c51d8253139e209c379848727f60e340cb83c4904f08bca7784428feb046c36887130dc23bf437b86fb08aa117c24787f502ba0d1c70947f584e2051c338816900a600c4384862f0c4e1f460e385f68e1317bc38489cf18ca08bc0cb82290806578c3a5c85310aa43c487a825b0e311c268038fc91ff63fb475b85210fa10aa68c0812f0ce219a451d858f07621d3437c91d30e261a8436886cd05521c248c18de926650aa6094812f02ba0aa43d793210f6a16bc22e84550062012c1e247098d4204a409781350266046c338866902d2094c4e785310806110c37980fd27f61fd42d793208de7045c4f28051092a08840d795b68a6354bc6d0811684d31cec0068129025e04d4099811b0ca628ec00e87b90ce21c2438682c10a62164486e86450c921bcc3a5854502d22094243834308be09d43da86b50ef2456c31482691b4120962fc81170eaa006c25495768e97164432290dd0a0e04cc08d8a3b104a209c05d80b11c1e57ac89d874b0cda125423986b504b600b487881a510a654c420184b2904f05a48eb8548904b40647e48fb71ff6) (ReplayFast.packedGroup 6 0x95a058c07f0e11024e2cf8d6480bb1b543a04025a2be12bc9578264803b121c8f7400d803a1ee4338800d147601742a892772832164408d8133025e04a4329809304d21d34058802501fe0574091862f016e1d0418492690b0209c432380d7264200c42d7822e816f1cec38791d309d6160c31f80b6824710eca65830504e20eca05bc0dd0ca619c405b830504e200c40d8862f01ae273caf584730cda125412d8813101208fc09186190c1a2c62091c61b1629035e75b8fed1f92401c80c8c130a420d5c61a40b78ce2100c21d82ff0c5e02dc1294025801a02c4163805d24ee04bc2a894190b22024c1348133023628ec3dc867102d251d4057862f041a1d0438d87230e524fbc2c2863f004a558406b89cf045e57ac280866d092a096c35a88130ef24d3c87a87572371035e80a82030dc64062012c6710c5e100c17e8025016f273c41395ea8163003402e9277025e15442c880930e9a50641348653025204cc08d8a3b0f7207ac0ae80b10e761cb439491c10b0a18fc05b813f0a0a048c05687550bf2035c4128031038e088a091c6710c5e221c063804d236502de22192a5043a02b405b812301ae00920f5c00d00ba49dc09785510b22024c3a6941904d2194c0948133023628ec3dc816901fe04140f587410e36160402f83b126421ed422e84550de616bc3aa80d7006107ae338873b0df2499c38991d32446160c350863f006206c4317888708860b2c75782df1f5d06c61c683b3247904fe35286fd0ece1ed422e84552a3d02c6a6a87408127003402e9277025204bc2a88591283228ec3388093017a1c440b4874101fe15fc2a7923908760c2cab09163076600c40e2821e8127017493b800d0aa2164427c8e510a0e194c0978133023650642ad81470f72024c05d8169020a02c409f81b10bf21d520d8c229044e065c0f5413f8162003402e813f0f72051c2ad85510b2249dc099850709f2394404980bb02d2041407f8299025204bc08d94191476100c0d8871b0e7616042bf805f0ee2153c99087b50436117422a8999253216c401841b18e8214e49338253028211cc4f2866d092a1d2c25940b1801a017409f87b9028e156c2a8859124ee141c27c8e51012602ec0b4810501fe0a640f68129025e506451d838b09521ed48ad842f0d3e0adc0e2934b00620f0c22d820f264216042be825302821f3c16589ab06de269a049c6712472072c80390191f9216941ab926b0e6d01760068a3b003a1ee4338805d0b2a165c32485590126374405882c7036218bc0b38165014602bc3a684e7022e121ca00828522c60ee43a083070672100c99c848f0f560fac4e7822f2bd6522433681af2b6209621f5d0071f9240547a08e651fd90ee614284870e761c3c18192951b52395c79e915b291106c62ca85590b2e28ec05c8163036209cc04383b30e9a09a4256947108b247b205bc443042202b405b41b3a1024232091c07b04e20a6441280310d320e3491e850481af185c3078a3c81630034049805d0b2a15643228597147600743dc80b100f61d340918741036602b406b848702ca248c298845d0772444c41283bc8773084495289991141048e03d873b0df21c4c35086d10d9a20941e182a90886035e056811702c902c602e81670019024e006805d012602f40b34093801a024c05d805d02cd024e338800d00ba165c91c84f909fa00743dc81670a7a1d04049918b0f6a1c24254844302ca035c491861b2366048a049c59714761654324855909f2059c29e874101621eac0b28117090e219419c8092876701442c942698e9a458a0d8d59f0f86045a02ec6ad00ba0034094812f0ce200743348a3b04d21ed422e845508c206c431786270bd610ec1528591222619143e88030836309a43da84a9091e117c356800d00ba04d4099811b0ca61ee40d880b902ba02bc88f84e70766164432285ef045e1d24791883887670074006812904d21ed40d8805d017202bc1dc86ad09ce05742548461025e04d4338866914764c848b183b30b5e1cec1178bf88773115422e94f7034a26620d8c2690f6a12a4247845508ba1ab4006805d058e04a409781350266046c51d8147003a1ee433883b90b22437432285ef07d61cec66081b10876536c18682850e5d06c611781e51ff63fb480a8f8d203a3adc28681b123d50fae3298741291a1c2c387916d0bd2444c9fb83050d6a0a2c9a78031022e1d5c1dd817d03ca07b43be89cf0c063194239871904b64f5440943b988c204a409781350cd24c848b183b30e760c24145828511a10ece22f845508ba1d0499e870b0e1e474c2d785ad0d6a006c4cc83b3222509a6356800d00ba04bc09a8a3b0ce21eac134862f0c4e02e421d94ef0bc61dfc3bc88db21ba0c2c182870f23b109a63d586ad001a0174094812f026a04cc08d8671003a19a451d87b904d21c6c39d8cc1258e017c1d8859121ba19141f683b9017205741f582f711a90fae5fc8307139e08bcaf58403085a17c4336849504b645a48b590f1078a214c23584b287730fac18642698ce219a40a38741291a1c3c8ad82690172057418082fb060602bc3d7878d07861644117919929bd09a63a0870f0e1652340978135026619c43348a3b0772236c2c7859121ba191413487790be21ad4138802d060a10ec0f042698b22192409a812f11b604a451d87850bd2))) (q (ReplayFast.packedGroup 6 0x42a60a58db89f97098c2f685968e9f125423886550e9e08fa6c6c41b210108ee0c3823a8b1316246c691729e5b118c22c83bc9b730b841958db8806328ec07a80309e5328ec07d926c96773ca459d841d166d3ca62108427191137ae1f595288c8f28ec323800e800737ac00191cc9e4f006491245699e5a15a479485631e4d15a62b3856921513cb68638f2d0aca42ca756cead1d720b4c7e54ead85da0b547565127833a4ff2891c42f24fd44662388c8ea21704c4a4d50f390a627427aacf55114d43be09884ab22c94396236841b096511961718464a1bf12a43d950db82020d02718d4790e9126564ca82dd1c61435e09a8366a1ab186c33c50d1890a3ee285bc6050e91428632c85ab031228da7cfc4811f3d427e26a90ba853b0a74186509981ba05923c7c7751b751e1e3c7878721ae1e2c84c47878f0e1e54850478fa13e436c3c790d4a147120c9d250938176059a845c47b065e08fa840c7c321e62742799c1b5023a3cca83fc41d0ec21dcc54e50738aea12ca837c00d0f65413e3298a3ca09b18a480f504ba75a229a822c33111f140fe83682c920fd2a8e24d8aa2a07b196c3b19118a02f540c9ec85c2a02b0d3c4254ffb883a1d842399143279e23ec226904c9fdb443c4e84fb38cce040c1264f9f88563e7a7c5c4af29313d66333945e9ea70e1c205877527213b1682282d31d893d46242929a9b5336a472b4f2ba15e15a47954f4388e6540279fc28507853cf645390f5276d1a1633286849b431b0c6d04f2386564822773c48325353ade7f68ffb0a1e3ada76dd2f11fcd144625590f68a17142c76d85111db9142e28e850b1dcd3c0678091348f9f1f3c7244f0d84da09bc3e44f0988fe202487a94ff1b293c162b2856313053c0689c8df09deb1d5c0bf8f9c9307260c6f84c7f8a56146485143e78d8631fa1f1c3e707c5052603c92a4812b052404a4edf80c2054429680989bf3018c6fc4e3580ce00e471a4df9807207d4171809a9b2f0adc4d84bb580c6365a2e9c485273517462b28bb48b9f1b046fc45178a2e405480385131ff516ee2dd8f8b0ba6400a2ddc5d10b9e3e4a2dbc5bb1ee616dc7bc45bb8b7616e47f94ea38d863a8a70ed179020a387228bcedf2012145c7fc4edf8a5214447fe4ed78d7e0b847374ed1808e1372751c32d05ba46ba715c05b1c564d6274ec53f26693a6e23f91231be1383e16d86e902b6383a746c21d018d2da603b8b688b1b0d5c2c64e8580da4b126fcc0411bf13996033803703f6026a39cc0570e71394e949809a9c7f0eec4664e1990e24b12709c6bd0a4e498a707c707256a2fe2704d4691a96102c69644cd899a5642703c533266937ee01a8157013137e62b484da9be7141c99a4de98a4e4cfa6eac6dd2381370e29d85e5042644c26d2c07905ee03126d0c32d235d341603c804d05e6031266fc80f1d4132d6242824489e714242b186c109e6000426d4ca1830e4c2c83a4c9b8cc61a1a64ac1ad2201323e208944498ff0cb416f95a498ef0ed47a84c6580ee012c9454c15a3620252609c03505a64ada166c03905992fe603282d301312e1637a91e296330c044914ac9808e0a0a563cfb521a20e7c8494aaf8c3619f2554c1b5093213ea45ac487050a22d2552c0dd2a092a8e72d925f1b852a7ea79878b09652a7647294f28abf183c3af865d0b5619aca1288a5114e222c87a85bf0f4a1e84225855f109929de25985750cf9293eabf827b1f69291e3858740948311b4aa84a3d8cd6181433c4a37a76e1d94a234a1780fe25922edc66f0bb5279e21a914887c3019c1f04911807224424f2c2d51cc926ee24c924e937310d4aa7469788761a5a4d9c653268926be23b94a4933304eca9d445b88ce017c38d845b068d237ea5388de932f11f4a2e4251845a094247ec0472651236ea9c8da491ab122c9e848d1835e32521a5c07d06952316261913c9143166c33e47f588e21fd2042c5e50109221e76f851f1de921d630d8b2090cb11f43d24839a83a2efa413c60f174d1fd6890823e8247065c0914437886e41bc1698ed0886f0ba421b47d1823a572a3e7d13928391f0e24a8dc28f5f37cc6ca846321dd1e3624a91ba8efb507455a47719c06165a3aac11d257d021604285048e9f19b4403880921e2229c12d81530cf51d2e552842714c1005e00b84e68e331ad418b8e088e131a6428246ff833a08a2089c0270032044a301c2710c051bce30b861b14d51ab629390a88d3f08cc78043ed88f637e21d7d28904910ace1ab83ec851f121c14782b3075e0ef2324c471047d180e13a83428bd719443278d168bd31224944927d284d048e2d781228b630ddc65a458f8b1e2efc2c9c3771771163e1be83711799160e2d0859f0c1e35e22bed41d151914c636992430e5d143636686d1077d13f655c8aea89bf167c2d08d790c222e121f6c6ef23a10ec61d884e687d70fac5bf86071ae50fae30885fb1701005e02d8016877318143078c6e875f121c1d743b386fa26c21d8c4890342015412243398ac61b0426f42cb891249f41e083bf04e24a22162c6ff23f60b1215bc2710fe90a6612b891904d3278c1b889c684af094c489836f1219094e1be8377137908366118e491741080e615871f18d500c607f803083d70e2c0d8c4a907ed04fe36b937a82470e3491e40d78d32231205bc66d22ce) (q (ReplayFast.packedGroup 6 0x47a43b48ea913063c6448a82b311fd3aa61388f7d12cd0ace13982711d5206147b7806505663dda7bac485090211ac485895d135a19847ba880f11f61d84ac64f758cc208fc78cc0dd02d1275e02f912f13ae1214561c01b0052051c0878ac28d1b09cc138868c93af3c6424284812602006c0148147021e4bfc4eb4f19890a006c0148147021e3dd4ab084b51e3205648094f75890a006c0148147021e12041818f3781961cec35982711e223f847dd8973268e27041cf90289e1f1ef464d4ecf8036008c0148231021e003a75bc2df05923b3a49fc93f031a24b2711c18512ed142e2858eb69b9302e415b4a01a63e534a4f0c49109262782479d3b7221e4392218c1870312259a1d9c4772ac509a61348409080a251a134c93f081e27f20f5c14704e6006c011827704e200a40f583b304d210c43ab88f309520fdc50082cb0786043c1058f0701861c443ca8f0e9403280425489c12a720dc44ef4a018ec210c2479c3b304d20ada24fc761140110c621886a10d661d9a218c26903d6051c00d8275004609dc13880291e2a388c7f28fbf021e23cc165843108d2090c7bc839d093e2702218c2731fa2129c2528f3684d30ecc2188dc9028e099c12b82689b930ecc35086b3085a1da46e4843104e609d499782731fa2051c79bd5871e923cc612b835513c53bfe254912e9b930ecc2168db18ec24ca26d6c7611381127e1be89fc893b270449b818512bd0ece1d9849f134d0ece0f5827504ee0dec1d98dad06fa26c424e84690902275a6ccc1851dfd275e4d686a10d661da43b08f148767051c00d8029021e23cc1bd83b291e708c498742538ec226b20f5d30103d64ce412983711355094e99c81eb01c2039406e802d0d6609dc6cc825313d62584333855111e6192c21a8e6309a1094e1b881eb83d64c044d38db1085a10d421889c1126e271c236825304ce261487990f10f8655744eb4253a602269c6d8843104a6271a6d8c1eb028e4ce44de8db1094e2614ac3811d1e7536c613981eb1f8a09c47d79301134e1a8413b83c907f20fdc6d8881b22ee43ec45d92151fb24abc283871126d23f7a6d8c03f04fa46bc1cb86c724023f920f5d33903d6100c13982771b922614119949d094e36c41fc8937084e271c7db86a904ea1acc24091ea9b9307ac4de8147049e0474ac38f37126e3dd449b8dc9003600b424e912f090a12044af81a3138206147984f3784e207ac4de811d028e093cac38f371b92100c98a89d729a2204c4048253138e127489784850902257c4e0839d22694ce61398275265f12941b2531584ee398a7dbc42113813dd621389c692e70cbc1958fba91e7006c01688f283d707ac4b948f38cce23ca4b9c97302aa09c41958eaa92e7051c00d80230186030420187112ac107ae2018273262a25cc0f5930125fe09dc1388f75077a082c15b4f7581c212041be896e92e74c0498a92ff01c209c44b3932f017e25cc99c820b03a6084c4bd86091f6e0e747ba5339880606c6139827703614cbe980931525fe100c15b5315a62a0374a208231080609cc13b80e5005a1acc9978667049611541fb81d327114cbe501876514854ca63af8a06a62b0374a2086a10d661dbc138832b1f7d4c3e24e8485225d4c061bd849f84e609d41bf8375138e26f424f8364a5ff269c070895ca5f71dfc3d65091855e424297cc02f15f14bde0178aac9ed713e47b551038376102c3ba849922054bc62ff93c29bbb377412c52eb8cb21fca963c1b70c0e13ea961c13304c54af6255813104c14ade30984d50cae172295ac65709aa15ca366c6cd22b54ac630791f2a553194430d929b8cf24a66ae388a6a51f181c33c46b7890a19949c086b704914a2e33591f2a5131dfc3bc86b49b9b181c6e646b7ab3248f435b47558cda1d5209dc31301ee04eca2148038f76128c3d842098412200c259527da1e219fa939d0f714760992937c42724db11cc840526b88e2109c931d12120e949763b0841d1539405e32d818d202d493e29088609b4700e40ad85151b4502d637b87530d6902a605a80a92999490e1699244852f00ec2908065052d48f606980511475489e292932ea44b43dc22a824a9da301ac9224dab808645648bb8dab1da1488e36485b91da1273603089cca41f38bc8ee9376812b018401a8094a41740447a581511d8147ce3278678802744d40098d94a23b12bc88e458589c204242c251f188e64e8c8878f42a3df16ac33585d8a3db07140e78030a3d705143c250f98a2a4dca51dca3b21f10ebe51d83ae859728ec165401d9476007238cca3b0e31478e51d927c8bd328ec2f451d994764ce28ebca3b26c1209651d8824a3a328ec94441db9476076a8e6ca3b2551472e51d92eaa37728ecabb40f9947603e28d9ca3b241546c651d94e4826f28ec09b51a794764dd27d0ca3b1f41468651d940ea33728ec97b519994764b0a46dca3b11b545f651d940ca2eb28eca515171947652c28b5ca3b24b9459e51d93fa9cf728ec73d48df9476237a1a5ca3b06951ad651d86b4a2cb1484a884c7f80ae433a285c50b0a4a31fa51bc659146d3e167c283fb0579452601c8063013544f60b9820b0096231a89cc1530241441e10091069bf701e417d92a690c339344308dfa859b0194166513185ee3a3271ac5151c6944a63608047065a5302863c2df1b3d) (ReplayFast.packedGroup 6 0x26421adc33f01ba278c38d86a104e61acc4c1890d12de28a4080865d12321e841ba88ef1362261421a843b142627f43b48497070e11e43b0846b2b0e2644116811d10963d9c1ad8f60930b26c435086b304e2365cab09113017e1cec4fe8769144a1674563493784ae09d4138834104ae122c4b7848713fa559451647a184ee09c43d387a108f21d5c97789fc921b0374086898312dd12f621d91128567122c86d4257801e271c12b89a706e60aca12bca0704e6095c7e28fe306ae0ace49689bc84af09d412b89c503d6243415984a526e10ace00789c704ae271421684bd140e26f424984b310aa43d44e084a905661eca12bca0b126e003c4e38273004600b41e4892d137a095cad3898503c206d47c383571f1d282e00789c7086a10ec4e284bd1382003c4e38c8f10aa43d44298387092209cc49689bd056638a480a8fd4940f003c4e384030822281c4e2893703d637244864a07884e003c4e349f983763e524f6c03f1b2646ba4e9c65f0fe926763128688931710141c39596925b09cc13a892c92ff11dc4f6496b8c3e1a0a4afca13092e278a4a6c4710cbe08f2498c76f13f924b625683648903259c4968481138d1dbe218868b08e236c43b78a0f140e195445588f911f621f442d8a3d2562323c505866d13f225344c5476f805a006c0d584310d161dbcab28a548edf36c435086b30ede562420e865508e244946fa89bf11f22674248887d143228f44a68a508863006c016897f034a24c42188db10d421acc3b38f7892631a2c330897f12d64f9471184030d421acc3b3802d003606944af861f09d617e449895e10ebe125454e8773148524c633089d312623a6c55287f4926312542488931293a2862711c6a1003600b43598271034a51aa521c97f0d1624c43db8db293a7290c3e789d29b5b107420889f892ff25ac4bdc62127c925ae3db86a90d661eb4a3387b292cf121c4964931933a5024498495f84ee09c494b495d885a42424acd53904ad24b613b8271077f0efc77a83bc91ff3a6c19787f48d171a2c4bd88ff129a388a47fc1b1125a109c47f89588d1706c449684730d16508c4ac468b8d16240e3db81188d1706c4496842708e61aa435086b304ee25fc329895d12f6508c51e8959114e22c411984af21ea216c8a184b312ce124c00e896112be1a2c1be890292bb06c44bf892d084e11cc13982771b5a25ac4a684a90f0625642008495035e25720d8c1b11c4736b44b54e058cb21d7c2ff8a9c9b5b10446d6495d8cda37720d8c27304ea06c421a895d06e64cbc4b041b183624c544bd4df58ca6375e239841d1fda450a0d8c1b121fe25620d8c1b1080623fe24a88fe92ef194c45583c3a2a628f20d8c1b1035e19bc24a84730786259c20e8ddc87871a84359827112ee1d9c32c85ab1b3a1d7c2ff83c311ea05fca084dad892223fa4b9c97311e63c42561c2711f5e0cb4ab08fe90e763f82479c32f065a3c0a0e0c8f3089a0702501c3870381276e1958e7293af1c443a2494b8d421acc4a549bfaa2612ca4d6c60b0eea1e6a235c23308d526560dd92f092eb11c4931494fa95a276a4a6c4a704e609dc0ef8df4928712cc42a90f51286259ca2a897e928712cc42a88090cc2422c74d493f8cda186c49ac6530cf123feaf089768d1b1854650468b84e609d425589d6897b11b423789c0896b24ec4d78960893b25d44a689af1405121630891f288d712bc8974431886224fc4a744318862388c50342b38f6e51544ed426989664f5c3ce425384d227e4509841b1285032e1ac83571ec5003e25186a10d660acc0659555001e11ac2408485096a094c3b48db1093a0c0c47f8934893b1c6c3a34253819655542358485090212d400782b3087a36c435086b30ed21c6c354801b04e200a4129810f01761c4c3a3446b801e0acc13a827708d209c415bc32d1c09003eaaa8275004600b413b800f08724e1c2408937138a11a4119898503c21a2a007d55501961a84139801b04ea008c3598277056e11a40078ecf0ed205741b189bf1b5a393c1aa8dd6856f1a843598485096a1da46d6849d056e269c21e846a893b006c016821703450ade1398271207d094e197832d1e39032e15982b7097a032c2428481093a094c3464935805a006c0d1827112ba26b449a818512151a3635082730d6609c43b48eb7134e0cb4836425384e609c46d68253065a3b1c1699048893b1a8400d802d0d6609c434691e90ed212746d6832d1f851276138906d093a3e0a485c32d1ed912f615b84bc893b0cb424e42b7856609d413b82b708d20adc25b827104e6531411886a1003600b43598e05065a269c876868d23d236b43b4846b893a3de215bc485158612d424082730d6609c415b8995268e09c41398db11d6d0ade25a82b7090a1204235895d135a242c3308169224a037447c87d5047d3ade75b8ec493af04c41b142b380be44bc4eb82b29d53147c8a242b389020acc13982751d5227041b6836513bd3aa635086b30ed21d8447fc27304e23f441648fbe8567121424086a10d6609c41598ea912ba26b44d387690ec223fa754c48509023aa4139801b04ea1acc13880292ac2032c79b93470e76043c0ae8fe11f763f3481483631e8a0e7c1aa89de9d5312d4181874491ff3c8c7df42b3890a120425886a104e6006c01686b304e23dd4182868d096a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c5c16f832b019e0254090834d1b8e0be47f3806f1caa20749bb4095819e00dc3f787f10fd245dc3ef80eb04fa061404a40859eba01de7bd807700fa01d4040807f1f263b048018fd300d63f0401b82d31b360b2203bc0771f820214164ce9d20390aae7468fe6810b01dc7e081fd010a400a0fec5352669021603b8fc1010a3b0471393271fa60b4c7bd81fd006e019428c9252810b150c99a4077a0223dec0358fd300861b3c03b901d0a7e1db476082df02b622cc17c8fe700de0e7427284eb0ab6015478b832b04fa207c41187eb0fc6305203bcf7b00d63f4c03b808505563b0417d804f01890aae2fc808b05be056c29581fd154e29ac17c8228810b3dec02185070a8614d4760900305be056c6cf902e80ef010c03b901d010a141c2a185351d8205a480181fd00ce0f9c153c3f32055021603b901d010a3b0417d8135142d02160a3804301160b7c29581fd02d2027493487dd205645dc6d04077828e14fc3b68ec102d20b7c02a9269110240ac80186c3065a38d2037c20103f6407492c8f7a80d7286480188291d8201ac7fa920d204601bc7a5902f06ae01dc0a3815d1b723c5a03bc06b1fea20a47608a19200640bc808920d2046013c29b807b04f20a7c1e98a0f0a524072037c8291d822864801806b1fea483481190110a6e0b241aa8e2f2152054c4158f17106e49a41c0832d205501ae808902f00d63d2c4148ec11432400c16486ef00de174478b804902ba416c811853d00ed01be153806b1e96286480188291d820b2471385070a3e1474811901d0df24a5404285e11f264c840378daf06420cb4195902b1e2e160491942a780d63d2c364804710523b0450c90030592389c0a3901102b23c5c02482a71b4209fc81583212406156c2c08579205e1bbc1558ea90a3a408c80e933325290a9e40d90fb205e40440358f4b10523b0450c900305921bbc1ab82ab248a0a9c28e806f079240746e18f9280d701ac0a9901080d740444f2902300d60b248178daf065a282e815873b206d20a64148ff514aa282a414c06505922b2481186e9105249148174829807220a487d917714a2374c6d085071e2e49a48154ac99592282e8088a0b205d2b2650c90030a6a1b3c37c806505924044817815b0a56491480e882d1c7202143f18f7b0e6a3e4a503c521140d295629090109433286452a8ec10a2a404252aca1914aa2b1e7fa85092021295650c850724762952552ce0f2021295650c90230a264042528c6bf11721c1a521cb891cdd286616488fda0ae40ba03bc2c911fa290c03b92d3018a030c80e8303041628647f34a43a0060b245218303078e4074525c5f50b763292521cf9305923b6a47ec2c9053e01ec41080c306063f9c5218f9307fa0f44570902f20220aae16490572006282c760807b0dde051c0a981591e963c5c0248a0f1fea416c811853d1042030c1818fe714863e4c155882922b245dc47e4a43a452082c80e8a19a2f63dea507c07b04f20a7c90685372046031406186bf11da0c1c108806f1f25282e0ad8a07859a217e8ee89128eb71b8c139815b0a5a367c46187072006018c4608f930fc648f404e8f7b03da07f482385e5203913ce16382f3067a3f4c9198ed11e95135e3ca8fe6800b158c38a86e30a3e1af4261885f09e63e8c72284d710d600140228fc10eb63dec9aa903290bf1c548ef885e90c31e647f3446590c2119478b923d1ef515be38f856e82d7194c3b088e52285002e01d816b0016231c3ee809a93eb006400a81e693e7013497949b785c226da4f5d3b7174d277e11a916708b527164d791551b9927068328586936b10741a041f388e2214c42a90f1101219fc0f9823c87b711b41ed49958466378246acdd911a90ade15b805e930b17ec8f745858cce16124b0c499132924de2368d8c8477196c11d491f831a40f248ac0651825244e0329242816b09dc05a490d80962da2468c5451bf5052617b8148916f144c74247a18d922b22393c45f234d180e3939060854709ac15143db880a0f6a25ac29f11a10a3e0cf828e802f330400b43af89120eba24ec4a923750e6e36594da86b7105c9c2403f807e39fa1a7c2e3116d0a9621d82a4868341cc33c4257820a538a0f0c25706820782065c0cb1ed20d5483e43418906180c38d805f04ea09dc251846883c3095c13a827103c2180c1a290e90916037449883412af625ba1a0c93101ba55ec345433faa9236520f0c92d04ae078419f8455091e09d4138834101ba1c6c396834f06b627ac239865d0f4e23ec42d84b30806107488989de86b70ddc48f84730cba1e9c47d885b0966100c20e911312290d3e13a82710566260c345433f8e3609d4138872d067e0acc1ad868b0862197c1a789f513064c7c6f880dd114e23e41a087d5090e24c425a8df5147a2624a4c89f2869f09d413882b3069d0cfe38d872d067e1e84245834e867f09dc13a805f13d60cfc234848b12c10d3e249868b08e208ac38d827304e237c474d88ef11f2100c3ea8967226a24c41cd839d10960d3c1a9904286b709c413a82b308621a2c00d8023005a00a44f58a4b130637c424983731cf2037447c89b508061f5488f8dc909390cfe48980e31305078638d892d04ae24dc06e833f06b6260c4b7810103c21e8638d805f225d078648c894713c6008c01684a908d6284c0f095871e66) (ReplayFast.packedGroup 6 0x544043816705be2aac03684f92005021e16f805ba022054408d80031fea148404580cc8017000c7fa8fe700b63b0400580872022482c29082e9019b059c55340878016016c7608fe7142e0ba4808806f80063fd4290815b2345002e02d8ec11fce09cc0018ff51c4e141c03790030a72021c946901d202231fc1e482e904023f0406685d102b63c5c913923d00a21f6c7c982270ff2018c00581be819b000c7fa8ec12022482c91380958fba45648b28a0a80df016c76080671fce389c174806f00fe31fc8178fc10dda368c808406f9fce016c76082e90a0e01b6760806700063fd401d920b2526026202dc27300f2012c4b2834d00b631940b9890d0a0e14f4a668147024e400c0668f4b00da4a04278405b80f225941a686fb1d061294713922b1f82012c7f3827300063fd47c9927f07f60e44a6680cd00b6141c29e9011200601c40378f4b01a63c5c16e85d080df13c443687f12271016e025827300f21bec7418391299a118c4b284a51c4e41448b593f8800701bc760805b2046000c3b68fd280070254001805b2046496480e806f1d82150c0778c650b7617d47c9806b1f824c6c7f382d1096903be02d902300de3b04076c30100ed016e0768fc100de3b0402d90110a824074283809520061b9c00180ef117246d481d88b71f263d2c0358fd304e648f44db8f1681df03b47e09011012a3b5c80140ed80b601bc760800301da40cc7168d8b07764d5487380bf034d03b602d806f1d821504153409580de3b04906853700b6408a037c06f204602547e080ed03fa400a076c00300de408c04a8fc126363f9c713805904fa3e4c7358fd305ae01941359259203a0804138817f1c4a131428c82ab1e9648f451d8f17019a00d49b587c5220e47243ee87db0b9a1fa487d9215079e0f2c0b893490ab640440ab80ed01de11ec1888452855702547e0806f2046389c001805904fa3e4c7358fd324b2407428c931b1fce0b5c10088af029e4dbc416427d800601bc8119259203a02547e0931b1fce080404581af044e09f480185f50b7623747e982f505d22d0213ec00300de408c92c80951f824c6c80e8fe70a6a43f40fbc79720650256001806f20461b3c02c80952646400a04ac2df000601bc8119259203a146403384ef007202547c985bb03ee394a04ac06b1fa609cc001806f2046496480e8519012a156c01c808b00b205cc8c380831fce533448880cd0fba1f7c3f48883202209f490585a484fb09cc91e8f171d3e4c7204ac085000601bc8119259203a016498190031c5a40cc04a8fe70d9e13a428391871f2616ec16f81f700ce4a4c8a440958d8e00e4488839f05c64d6a03bc06b1f8101be0379003205e0bb403390111ce236d435c809480df016c299901d00061e643c98fe7276a40ca02dc00321fa40cc3ca806f1fce01dc00190fd20661aec02c827d00b601ac7e982f71d8200e48c493ef0ab640ac6d0832d103e45dc46488bb0e421a44383405b84fa021417b805b1d8109f613e8ec100b601dc00190fd20661d7c65142a78f26407213ec003029202160358fd280ef000c16380771fce02147e082e7059e3b040a48fd2810b1b7439c407785ca01be99a8fc080870b1c17582aa8007000c7e086dd0086470c0379023008640740018fc1010a12fc03b4085810a408a03bc7932065010e0018fc100de3dec7608037008637cc7608fd300ca408c176901102b602643ed90fb0b1a40ba021c06f204640bc1768f7b006e000c7e08e27202214b40ad8d9f20064d641788fe70f32381c80e403d85da00dc296815b1b3e1cd404e90031f2607ec99d8fe68007000c7a5806f20463dec021803d04fa40ac03b88bb22ee374c1f98f1680ef3b0481182e100ed09f6760902305c2010c6d09177117601de02d807681d71b8c817405b8a5a404201ed0230d7e00f440f9177119222ec02d902b065a03ac80181219dae4042075d02b009e14dc81792750ab6139a02dc2e10d7e1b548088e6f2382400a01ec2e11ba622746d08f17064240ac2bf9232800701bc81180031f821afc170803d00b63b0429b9003202222dc9238e6e80b700f428380031f8201bc8118061029e39d402d8095854e3c5a03bd02f0dc64d9a01ec0031f8201bc8118f7b008600f41ac902e80b701bc81180031f820b847bd80431b42208c3f1806b1fa6273439a8e370a5e3e4c8018e33203900f601e8ec1029e016c815926921523c5a02dc2e11b420cb441a403d80d63f4c170804f21523c5c934803d2056400c6d0832d103e4b9c41b90330702051c6d284d6807b0b84934902b1b42206c8da805a800701bc8118f7b0006000401e80371e2e3b0403b811b05e638ac4919003205640bc39980eb11ae141c70c4003823601bc81180031d8202541798e2b200601b481780eb0a0e4b146f7886d1e2e234c4918733205503ae1798d051c3a059204ac0031d8201bc81180779fa638bc41688711baa400c02dc8b72021000e36e805b00de408c7bd814f05da01dc0fd81ef1fce3e4c0018fd31c5e20b43f18bc317f1000e1f482f12676020c15e82c320060d34370851b000501de1768e27241e3f4c99a807720064d6429982f1010b218480e4077a66a141c17693770fb646d403092c480df3dec03b8f4b010a400c0378fd300d607f47e0406fa41a3b040a7803700c222040fe80551f82)) (q (ReplayFast.packedGroup 6 0x2c7e980790012408c032806f05c2010c0268fc080df002c7e98e0300ca179403a928d1b8e01bc7e0804d1a0a27cca009123052901be032800b1fa601e403a92a71ef6371c9468e030bca01bc78b804922623f9c93f8c8a80eb002c7e982f31f8201bc78b902f0012408c0018ff50dc64ae482d88b91e96233c1ac873680df000c7fa85d12021019680e806500163f4c17b8fe700121e648114065a03a012c0058fd31c06172c03c827300063fd400490230d7a389c9468dc70792129406380c503a6448c09a8f930be63d2c03485af118a53347bd916b1331012e004902300063fd4024804b009a3c5c7bd8fc10b72276a030c39128a1016e0258c65299a05dc2f9400b8012408c16a800b11fa400a01fc0092046000c7fa86bd1485002e0358fc10012408c37480031fea00fc005805a807f01ac7e0803f2056002481186e900063fd435e902f11da4ae400088b9228a43ec2ad84f300b73c5c7339010807f01ac7e0804d04e2002481186e900063fd435e8707117622e48ac90fb0b9e3c5c47e900300160bf47f38e2f1e9e3d2c7c9815d247a4b4c7bd885d2039002e004902300063fd404f815d202227947a5400980123f4c03b800b00b600fc76080031fea013492b900300c240742a2806f1ef6019410e84bf018e40cc03a87c71e96047c8174065807e3b04030901d246a3e4c2a2800b00b600240328fd280df00fc7608061203a48d47c985450016016c0048fd3263601967f383fd07a20b44648406180ca3dec98d806080cb404401f8ec100b6495c801800b00123f4c0018ff5233e21ac8ac84d90ac615948158b191e2d01867f3805b26aa07da005c00b00b700fc760800901da3f4a005c50700163f04368805b24a2400a02dc003158d00fe0048fd300063fd401f8fe700b6143c2929003203a01ac7e086d11cbd016e0048fd305a640bc02d803f1fce00247e9806500163f0498d8f7b10be4b0202dc0091fa601dc0308f93007e3f9c0048fd300ca000c7fa803b26363dec0f782d301361f6c87d805a80c300247e9805b203a48a48018009247e3f4a01fc0091fa601940018ff500760b5c0378061105a1f8c43889a9013640740fa8f93245200fa037c00314aa3fd2036c0031fea136c1f285630aca3dec8158e3f1e2d01860048fd300b7244c817403fa33e400a005c0850013000c7fa800905f63b0452a80031fea002417d8ec100760be47f382f51f82002c3ee91771d46282a005c00b1ef6000c7fa800905f63b0401d82f91fce0bd47e082c704e627346fc8f4b1f2648f480885d11e2d002e0018ff500120bec76082f91fce0bd47e0901100da14841a74009807e002476080031fea002c7bd80451c4e4044290806d00b63f9c1a78fc105d2018403f8a17219e40bc03780531b3e05a48018a610a7208a2030d011001201b402d8fe71d820ba40058f7b00063fd4290834f1f8200fc7138f4b02ce01845538a610452087c29c8e6b2006014c57b8f1680db40440ad8ec080b7002476091871f26018c0018ff50a4200fc0058f7b008a1bec04b87dd22b21f1c819923100b63c5c63b8fc12446407429c902f218e400a02dc0031fea39347258fc0807f0024760800b1ef607ec0f78fe7230e3e4a004c0031fea002c7bd80451c4e48ac7e0803f00123d2c78b9011029a000c7fa8565019e1b24195858b02ca27b43f582dd10c63f9c72683c70a3a4072004c03f1e2e389c9158fc100f2259437d8e8300163dec808832b00063fd402281590012400c94a853d253a04d40f681d31f2605b402d901d246208748198fe70b7a0b741d1405b8a3a4a1201fc0031fea389c9158fc10d9201e44b286fb1d0612941e4800b1ef6012401f835f02ba236c41090510182400c2838545038a40747c9807100b500fe024807912ca1bec74184a50016404401f88de80b716ec462403f8092000c7fa8e2724563f0437d8e8300f2002c7bd91871fce4de4801850900b6084c01f405b8092000c7fa80c70a8a00fe80e82dd22f5002e37d82730016172c01f8ec111a201e4741804b252a40744b284a50b76082c4868e43069643da01fd01100063fd4713808b0076148401f8f9300c6016c7e0931b18fe4d547f3807f206607d490586c5012e1f748ac84db0ac6159481588671e2d016e16f9011007e3e4c02d8fe700c6000c7fa852100761bec713924f1e2e01440368f4b142e4a8c1af902f07c6056c6cf82431c76400c1908e51242101b60018ff50a4200ec0a880950131016e0018ff50a4202546fc403fa0221bec13980031fea389c0b99187010652dc7f38c7f069a0ba47e0803f200648a480e820100b63d2c91e84b91e2d016e0018ff50a4200ec0308151249e026c78b87db00a21fb495094cc807f389c0418c7f1f82461c7f382e902e6000c7fa90110a4200ec045827309de019c92784651e2e3d2c905805100b602642a487dd041e231a005c0031fea002c98d8fc1007e285c4b28dc700f2400c760850f05be01b201fd01100063fd4005931b1f82011c8c38f93007e3b044688149042e4074283853d200601c4278886b22b25444920902b20661cec1db84450ba6069a01fd01100063fd4005931b1f821b2402391871f261bec71380630a42021c7a592a306be0f8c16f803f02b6026471d8f170fba0c8406980510486132a043c0031fea4044290808b0236) (q (ReplayFast.packedGroup 6 0x9c41398309017a558420180770d52008c13b842d0952252c01684010f0618b428280410a2e08bc24f901a805b008c01694ef03c5006e005807500ee09cc011802d04ee006c18181e1158600fc12984a907ee0fe43c181e2803701d4007827504e2010c15981470d5e1a8400d816902061c4427480450e5e1d0a022c27304e21cec0f08045065a3ed47d88eab1f5a158c3608296808b09cc1388fbb1f9a3aec8058ff1140e409a021c06f00ee24b414c400b8d4201d400786b300161da4496807704e636c402195871fa23d240f083211e61010e03a800f0086002c6d886a10d661da40f6827304e2051c05c83090e7609cc13881e1008a41ec8358efb21b200e4734404584e20cb47df4043801636c435086b30ed240d2014c665277d003e03b8047005211c4007804500da09c402181e106420adc2468eff1b5a250a021c04300da0784190892d001a253a021c2711f86021c0f04029808a01d4007802900f201bc0214079928e01b4519896f04e2095c4e3807901ba05a40b280bd0236289430c86550e92021203cc96f128e006c0168983034a09c44858187145900a603a804512de006c13a82710052246403c809501ba043c6ca872d101e43a447d912513f902561388095138e23cc99b409584e2538a03cc919128e25bc00d802d14523c6c03c80e3034636644fe406d886201b203cc27500863c6c88f406d928e25bca048a2c808b0114218896f00ea11fc03680dd1b2a203c47d93a3145901b6138806d087612046e488f3266e2462036c6a10d6609c44fe87690ec23efc78a832b03c1010e35786a1003600a44e3811700861cbc0368f10808b011403a807912de28cc4c8866d012a100c21a843b142627f41c393e914590256519827304e20c146e480bf123228942d08617292219f44e3931f114d01e60228075012a372403c81b11252241c6fa89312226259c22a8958812b10ec3b7408786560cb44c140458d521acc7c590ff0f0a457a007c07500de0114007892d13c2257a022c00f03d6011448c892d13c6126c042d5a713210116042892d00890216249846b21fe24b44de893b084e003c246842d1585020e006811880f30df40f0407580ea26c403bc06f001d01d603789a706de24b44d5406f86420782036c71f145101ae2448d3680cb040c33381332449018e30787488097040ca7e40478d1625ba022c493092a2622021c9c712de03a451440419466268c4aa926d14b100fe350801b00461acc01487670596388a01ec7b72869002e24484bc8013476c455400585123a02001c16d00d21efa000c0092046000c7fa80010a3e4042000c04b00023b040018ff50076002c46087e3139a3d2c45d9159000a3f4c139800920461af4808815b0f82026404e8f17205e018c3ad8f931fce48f401e400b80960024811800300863fd2002c0031fea0004760803b0012408c35e8aa480034044000902b000a3f4c0358fc1009a09c400490230dd2012c0018ff51cce00fc4f28f1720063d2c0ae80d3119a0cf403d9233242216041d740018012408c0028fd30dd2012c0018ff50d7a1c1c45d915920223e8c00088ed205d0016004902301d60014025800b00063fd400490230d7a1c1c8a288b90ab646d480885631cce40ac78b80410a76400c45b8f4b20b648cc19e8fc08083000c7fa804b0012408c00286bd0e0e40447338f17228a157445d915909ba195c45e883722ee156c03c800b203a151c3c985b507ca1c048198f7b00da3f0413f8281227a416c1948323072e3e4c7a588e702a6010405d80bf042e2a2c7f3839904a1010613f8321009241640898175017a4a346e384a5069a0fec1128382800b002481180031fea010402280471e2e3dec7e082f326aa248c819902b000a135a025c06500963b02032c00905da408a025c009204601bc025902b00ca3f4c03c902f058e00248118e2712461b5c026813f1e2e0a6c833833b066e0bac3808fe720060eac1f18def234a0d847a5406580120b54811404b858e002481182ed05c20bac7608fc11fce001625f903300160024811902f000a400c29d82a6800b40440049023000600147fa403d83f63dea005c00b1d82000c7fa8009204600ec03291591bfe40442b28f171f4640ac03b804b2006156c70986bd205e1b8c38388b9118243ec3f18edf1e96020406980751f8209c44668053067a045c8e8858d1ef600f47e94075a2ee000c7fa800920461af4140876300ea40ca03bc00920460b1c03b404b8012408c0018ff500163b0435e82ed07c2407402586e700ce22e446091b50fc613d46f485cb0ff501de17389231f81019645d80031fea002c760800920460bb4021d2b9205d002e0018ff50012408c35e80652006010c00588bb009739bc808400b80063fd4025800b1fa601e403b92a71ef6010c00490230d7a45648bb87c72066020c7f3821d097e2cf46d58fc0810701e400490231c4e46347e0804d0db647fc833407780163f4c03290030086002481186e700063fd41798fc1225240ac17b8fe70f2a40cc03a88bb024101d68ac91771c8a09fc2ad83210a61012e004902300163f4c80e804b05ee2182025d01d0096010c004902300ca292c916886080870024811804300df0b847e04043858e01940058fd300f200248118003009a0bac0218fe7203a12fc91681490b7616dc2fa8d7c80cb) (ReplayFast.packedGroup 6 0x4994205908685fb1eec014829b05f718ac34442f5853600a43dd93e30c561a12167c88b04a3130c26482508537232c3db824b053618844a48a2f0bf2092c26184c90cb21d7c2df888f101e37b4a1a897085375164341824b0052289c3328971145e184c14d42a789921314167424ba866092c1538a450c2609aa179c855191d0bc682e8950854f00a41258a3923f200a42fc82a685db06ec74a84c10bb10bae12384af010d092e12593e485cf1edc3d68dc50d0247dc37e946e85cb130c26493b705031d948e3424b8f6e0a042ad824a85c709ac4cf424b8052092a170c1f726a50b761bb8962854f09ac51f42818c420a042fc826a850300a44a882a70f6e465c50d849108e2197c213855b22223a6c4df87cf0fea28243ab89d501ba159c00b8f2a8497130c26290051fee073627384e5002a1c2209bc665091616cc07b8249020e12bc09b40298502092c0e6899f04d617fc30a89a105ae00a20e6d5a703990a563b19016839b07342fc8295050209ac153c03d12f10a563128903054d09fe3db87b2839b0a0413f81cd052a496c2579499125e25e430a826a852b092c92d895a839b0a040e6827f04960b5c11984af29320a544a8911106fa28244ea82dd10aa2024a5f91f914890b761bb911913e2445450d42959b3a1d7cab2940911f63a3c4a0893910b60ddc88c829485af267c6ce9565281223ec4c6893310b644644c782c9871610bc731427f8502092c16e82d705020b245298d9d04d6502447d827f10b643fc88c8a1c85930a040e6823323f20b241be94bf1012203c42a88fb06ee44646ce9125143627544f8911514110b261648a448053256c014893285af0a0492d82d685bb2684164899e85af25f44bc82c98bfe09aa155c4112bc10a5e27c9308839b24941258909052e0a0413586150bfe24044938683039a18fc9094297850217e4135892485030a0416482ab05ae0a5c492829b0bfe18544938dfd12010b5e164940b05010b3e0fb88930bb10b2e5248e4113b10b2614b824b0cc20a041558909098613244cf875f273e0a6c47a85f90c2a223449985c7017605fc0c6822908722632161d1c70f510a5e12582810556130c26382971212256c33293d3229645344c380dd1336197415bd41d0e3e23dc43d8572852f0a041558121094236f448242818556130c264891b145e0a044b8925b27a617e44e4865908fa1d7c8e393a285030aac48d824b132628bc32d84c309920a044a4862501761d7c9cf88f5111a171c0bf85bf044217fc14b42ab85564f92138c6610986132413842ab85560adc4b884c3099217e43128a2f1292196c13842b784960aac4c9866524b625ac2fc862520d249345188a2f129242844ff84891d0e05349c042ab8496130c26484c50f76200c3b982ab27661a24326866512f217e430f895b12fa56640d785dd11221d7c44485be854f092c499847f0bf2267c15393d920e90aae40187730f76092c9d986890cc617e430f82ab035e49344cf899b054e337c44742ab8992131415582a7148a294c2ee889310123a82155c4c9098a22244478891101e17747508a48854f198426184c90ebe16fa138c75f04e237b214dc661098613249cf82998ebe471a14bc1cd14610a5649e911512890896337822d0992131c30092eb04490a06a048a2e844b224c112427f92a617fc4a8424b84964f9213ec84d2a4909de239822d0992131c426885311de27443cb94f284eb02ec0b442738f0617d2138d39d101509ae26184c90ebe19648e38d9c84a711cc24a8a9e849708b42fc861f0c4a092c4a98951048719bc32c82428497187c125888b04a617e43378225112e20643e1826b0c9a09c49d98a2e84e308b426484c725d509ae337822d03ed094e2fc84c30992294c128c75f0cb216fa125c61f0bf2224c1258631044a1964529424b91c6187c2fc84c30992092c3378a530ebe16fc44688f51b3a28c440187bb09461dcc998939f080650ac4be424b912617e4116822514a6090e26184c9098e1d7c117d39d109d089626484c5036e1762109c5c50c661722107c2890e1e0c32105c3350639014e189845707220d0c89680530059080644f8b3a83fb2c5c5ef8c0117e2070620e81c083f727ac5ce41f7898e13243f941f5894a4bb20f5c611276e28dc47c863910fa12120f1c48b020244b20f0c411082e102c5b341db88e64154a7941b18102474a0d2c195023d013e02785432431068e066826482ef0e5c3b0876b1fc905c697c8d3c82af122c125415385a23b2a02dc13106cd002e005805a82a3002c4ef414d801648f2054c00b0151052600591ec827f002c9444137801649ca090c00b0d6d047e0058f288063002c0184113801628ea087c00b075d03e6005871881df002c2f4402b801600aa076c00b104903ae00591d0819f002c26640cd8016076a062c00b2399030600591ca813f002c24e409b801603e204ac00b2365021e00591b0810b002c6ef4079801604da03bc00b1f4101d600591a080df002c8cc406d801645f2023c00b22e9011600591708087002c8b3404180160d2a01fc00b0d6900b600594cc80472dcc5a4836f16b1006e122845504c9002e03b800b03c20de41b6892d13c5002e00595a70085003e9dc91428017002c03a800f007a006cab0827504e2010c15980770d5e1a840118441091234dca3f40238086)))) (q (q (ReplayFast.packedGroup 6 0x131c3078a4505e228244cf822f228509c62cf827101764b0c6e081c90386047a153c6050c1e294a138c9270bf62492128c40503b508be11693ec83bf06740919441023e074405082208337183c4a8410989164f0202cd04b0cf1006e0cd801b00b1026e21a8e62811b00a42018411083a109c5108a11296a255a02cc02900b2296c329808d1462128c11789a126c6294c128875f05ca223450688f501363b9c165408d84d6294a02cc271045e09c404681df2b4e194c26184c7249a41a402c80dd01a6011c084810712420adc4874059a0d249340eb949d1f1602143298059196a09142448441054e2544504842102ed0a9e13582e513fd016626184c502fe01640d0876b054e1d7c85a85e521490a9e4a88a1b14121084a0341df9ea20b8c4c9408d84e2077c04688cb13250236153832b011a1ee4517408d898a0232153c4c5054e0236046924c854f1ee400689fe83bf09c413582a705ba100c208842714361e0c25481df2626263487f894083bf077c0e9893285bb09ac32982dd10aa215c87a87d32b2a1c6c50482ed001a1dcc39e87030f390bb63d6915f001a263216ec473191e12cc24787b50f0641bc4fd42a78ca61a54349868f0ec2497420e914303b61ddc47a88f911321f4c43e88bf0f3e19f41bf85a10e0d092e26484c7045a19b47cd419b805226040cd895b045f19b419b419b8496066c4b8906902860b72112c473191d066e00d897d098a49343dc808d9b66179c2f690c2803700a426484c5011a006c4c0866b033608944b882a712b6128492681af0bb208bc449844b21ea1e943b0913312d10a9e00d822512e2128c116819b00522604335808d0992131c11781af037625b421982e1109a1dcc4779313228625a2117c01b033600a44c0866b054d089600d8029130219ac11782ed12da066c25484950992131427d867905ea06bc45284031122226c3b98224845f006c4ad801b033600a44c084af0cd6132426282f50cf2100c4528891113617643b981af07aa25b4112d313083a25a20cdc01b00522604327897880370234117801b044a066c46582710cd60bf448d830d12120464257800d0f6a41fc48b42fd8cd6089426184c705fa28ac2cf86770c6a229c4e488790916515c2b642fd8cd61324262893505ea2294453889121ea226c3c588aa84e3232c014827114ad066e0ce8029065a066c11284c309921314263866b1f36385c706934d1c21089601486530cba29320e7c1c5039e047a00dc08d045e0bf400d864d0c6218dc329910d0449006e00d8195033605fc26184c9066a17044448891033a00a41a5832b14210d2e0ce8195033605fc2628985035e0d2c19dc12504c50cd64cf812520d1006e01484c9098a0cd452b899f148a19ac19d82450036122c0d789d50bb24544a0e433580520d3c52689a506c203ec078835f066a28d21b0c02909861324a2082451422122c3b289dd0b7e4714720435f805203ec07881010182277495e836f13ed0d3e33584c9098a0ceca20824509160d3c44985d9035e006c195898c869f130c264888b21ea16fc3b28a05283a270a19dc0dd01f603c4080833b01824b0a19dc4c3098e261c15b899a866b0304acc42fd845e0234337822d0052130c26484c7066a4434a208dd90c9a03744268877061a277417e8a4c866b19bc1168337044b00a452b8225142108be04680290cce0cd4081910d1eb2091c0ca834f067626941178a57142208b4112433b82fe0cec1a5434fa44a0496095812500590d2e264899f146e263219ac33501190cde1168336866b0cd4492905d0656245a19ac34b066a267c873824713aa0df41a78a2e866b0cd41a590e720ba091c1af832b13fe0d3c4c6435f8ca60b941be89c2869f1284043434b86760cd2176c4c9098a0bb219dc22d0cd60cde26384c90ca63e6a19ac02920ba0cb65088a5706571964172422f8cce00a433789a520d21544123911d0109089626184c9098e19643b2822e811b08940148957011a193c4a8408d8052255c26284c906561dcc44d889511520232195c5cb274e2514195915f03c90cae01489570cd61324262832d0bb206ec195432d8992131c44987f3045a0cae9268932865304aca4b430d8992131c1168f9a85eb13242638679061a2294225884c844b0bd40db81af044a49344cf43238ca60f0c8a1430d8992131c1a0844f1f350bf638f857285eb0bd426284c90cd6176444a88a912690bd6112802914ad0a6e0bf8f588497569c4824225844a00a414d824b13490a6e32c85cb0052132426382e50c520a6c70b82cf8cd63e6a14dc029142200a401795a71255092e335824b23e509c6014826b1469092e16788a684870a841ef40299196092c138894905ea00a42628243045608b44b8899328c200944ff87650ed639f2121c24b0486240c4c9424385ea0a6c1258a310052289c2fe824284e3092c14d8a3105fa25c417a8029144e17f413842fd861a0bd414d824b146200a451385fd0986132426282fd132612bc92681af0cb2170444488910bba0c763b987b4861b199417a824b02fe062474389fe85fb0bd414d824b044a28c217ac24b05ea28ba170c4c9098a0b8217ac8030ee60bd44bc8661094608ac17e944d141200a451f829b14a61324262876b0c121d84186899f0cde0b82186c29b14a600a451f8609098a009487f90c11436) (q (ReplayFast.packedGroup 6 0x13421d0c4a904fd04de1af81211ade043462f87b70f6612a40f28d4f036a105c7d48fa50b3a110c4eb8d688243099c1af81211a160434090813706e2336a1afc3c711960d7c08683a117020ddc5b0934306fa2d4a1d0c35f074211cc25787b520de1dcc30d842727ce05ac6a243d1862612ac119918b29b211a48a0875307de1e121d0c35f119612bc3da906f0c361dcc1d08d32879f156475241e7a32244540f343cd85260f2e66d837719710f1e5ca810d1b1218a430a875f005e0f0e3b5901a8763186c1d0c42102d50d8693891ea86bf0434465835f172a35dc639802f1a921254872885310aa43c487a91430c62197412d83911b0d0d7e465810d06c20e841af83b0877f103c8f2435f895a0d7c83783b79bea2dba1afc65306be4a0c08d861b0ffd0d7e1be84ad20de0d7a1d8c10d11960d841d08b81075e336c33684ad0762167c6b7906f21ce34cc6fb8bf487630c4c9ff811b0cda194c33d88a521e2096c22383aa875f11f41d5c66d035a35ca1d0c4ad18be2cc48c5877307410e8e2488c548743194c8378c490c3649721c8c11b24ed0d861d1810d07420d8423983770cda0e421b0c65306c2342a1d1c10d18be0ddc61d43a197020e7e1bb8b6082971d3c0a581591cb90e763088d1c85270df41494399a1ea450c5f14391835a34721c1c61b15510d8608e849b0c361d221afccc7069f194c825893e8697450c67b41a3834632e41bd8c8483470dc41ba8c7a80f3144413281c300f1014633293810492014425381a301a643da19bd32d2882034c06043358ee64f9a196c06d00a50cae996910d2882067431f80f70182099422e817d01890b3e40988150f9221141ec42a1890e0a141c583be821b0a84582810d12062a6215bc42706810a864658aef021a2a64257865320de1ed456d87730ec2107454e81db15ce43fc7ab41ada746454c958410d856e0b3c3368b05035a043454341ad85422bbc24a82cf0cda2c143db87b309522b9c20881ac85430b3c3368b050f7648741508acc859f0adc1678b050656043608690a315dd0a86150832d14e10a863dd82b709064e54150432da8122c02195ca8708fe0adca368acd0936232c577832b102643c440490f510a636546f884b301ba1c6c1b983a11556539c56d432ba8da2b3424d87b704b6046c186d2e90d0d0bf6239811b05e90b3e4658aef059e37d40068ada85eb096c172d0f105b90b3e16b82ce8543128c3d88aab069a12ec9678fd505422b9c219842b14e2444456d42d7869a1ecc3d684a920620d641ab8f4d1b1e3f52167d21d15990ade55e88cb15de0b5c15b8b0511962bbc1678abc856f2af44658aef08de125415b82dd90a6229447784b3126a1e5c45542b7957a232c57784950ca60b74566837915560b941928df515b611bc15b822d21e2212c33f825b070a046ca428ae7036a104453881db0876530a172c653092a565473c88ef082243c457394eb04b50b764658aef06de2af215bca87157a232c57782b705af19b458282cfa8da0dbc56642b78cc212541b78acd08f608b4135837921e22aac12d825902364ffca42830f15ce212c1e688fe854f214c87882779b7e49da135c661100e23bc8458df084971ef42e9410d821a2b6ca308a71092a109c0d6d5e116010436239841d13a2215487a8761228646a432e871b15fa0434723419b8ebe427a00dc11f2b41001e0cd801b054e001a0cdc01b000e092c257819a800f092c25788cb00361ed43b982770cd6001c5188783142a41bc4ff840b02d5001e00d82770cd6092c25787b50ee6001c32a925d035a41bc50641ad849612bc3da8783000e006c32a877324ba09ac0d68a1b08220b7213bc0070036195411584c9098e3e6a125c1ad00360adc00381ad1196264c12582d71341092e003801b0caa08ac26484c7059d06b6003801b0caa06b412541f78172058a0d6c01b0cda001c32a822b0992131c23f863d107607dc40788f9114e44040d68277119628ba13bc007003619543368276833752640cd40cd86320332170c13324ed094e23881bb0cde3772046c4a90ef61ed2014c5ad269d006e014801b125600bc50880072aca295a00dd5a70052232c51a89a5092a006c3378a5b011a578452b401b800e198426384c90456213447788530052232c51a847f04ee2744129808d05c2296a003c029000e0b9400380290036295c2ff8a5b0c2a255c7c589a5011a0bc624a95e085db13e496642e5919628d2171c667046215447b585850c9604a409785af00590b2e11885511ed6192c2c285af01090a0e2458101049909c605989b9014e00b2117c04704c1001e003801b0c1e25e2003c01b000e066e30d819a83231d840ed4011891650c2003c6530036130c263822f0ab60b8c172944101ba001c47b82ed10f608b4706856d133e0ec47c58270800f0b8c00d82e5033a12241659441045e156c0f68231000e4d241e2845d20dd001e1cb801b09860044003868f1ee63fcc0c887cd10461e243cb8ff7283a00047eb89d505061eac1058fb08597006c17182e528820374117855b09861d5c1658e0d05da22ac9178a2e85db194c26184c9098e23bc47b884d10f619cc2b642e58ed6194c26484c714120a9c8a187611f1623e4710899f0cda20ea171c60f00350b2e02a91f4845f0a9c7c5822f0cda0ade307899e845f3e2c0f686530992) (ReplayFast.packedGroup 6 0x2a5c52f91f1152501f622081e11fb900861ae80210bce53bc1fd405780fa45a2010c35d02ae128ca7783fb0ef21dfc036805722d2008480f405782e612bc083808500ae0d121fdd15f0f5a45a4010c00d00410d761fd920507f6272c338862f07f618fc0ab8653094606bc8c587b50bde123c25784a909f6546c8b19019151e3d041ae8fc887f7122c12442b18cda2a8204ac4df1fb50216042809483c3078425c415789160ac42fc90e70ca6055c7c58005098e53bc0d489cf0b06185c704910509b219ec3368297abc2318a0d4c4f907f5055e8738653056217e4245913b098e055caf58005035219b4a7781e109b219ec26f84f92426546c2cb4157898e0ac489d815729de07820abc4c70ed60ac489d90e70bf24d0ca77844109d2137c14b84f9020e47dc0ab44e9898a423a263d06f001a1eb497d845f0ef201b407c829121d1127e3078d088563122c158849f0806131c00290e70ca613c4a7784e90a2219b433c84c3914e22c487a885b098653ca288c5110cfa167c20e8c448a23229c27ad0f506ee135a278c6530806122ca7784e909e213cc33e86790b3e19b462d44f3914a229c87890f50eaa132a278ccfb081633c2274c00d20de06743d6845d02f1132e8a18c40898f127c158848b0ca6001426594ef09ba07860f084c689bb53bc338800d20de407c26d848f247238c420a44cba1ce194ca7784b929de0034837901309b6123c2cf84150e920474683449f8562122c265800521ce1364329867d0cf2167c3368c37093e31a226cc8a7116243d442d837709b1136e3d692fb0ef201b407c870f0e7d136663a84d79b3a30e2265c4cb0ed612f426b8fe529de439c21f900f0126188c38880bf2ad1135e26584bd0ed613367f294ef0881132e245800d20de1eb497d845f0ef201b407c829106851326006906f29de1eb47f492fb08be1de4221806d097f0a1487442b1895e3e2c25f8083056207843da8783098f109c20e8b648563020c25f8f8b0ce20ac49a184c58ec21d7c1bb8cf48987450c239875f191e349a25fcf8b095e19c404184bd0f6a1e0c15884b983c212fa158d343095e1ed43c194f908821dac2e5909720ee18bc91c84b9213a141c843909b0e2a1bbc1588b84897f2dcc2108d22897b1d843af8d3089771d7c5bf44b98e4a1cac09f915e881b10345334439952e2a4c21c8a90896b2bb49db8ad28947183c30d8a6e89431d7c2e1410781ee041a24fc4932bc1127699085f083d706240f5448d8c1a19f2083c107008d024e2d080928903190406d446ba64217da232c46d2ae9114e458885b148110ae0e8842a834703dc0d141a9891618fc2d781570492041c0d4444f835a2db2225c60f18b910f63b28c68887310143b281da8863166c8c94005862612b48c594ef0ef21dfc983806d000a03e2215c1c70059100627f854887f7485c0e89308879f10245014085810a07740238b91079d0fbe245912687cf126c08e80628043008400a81a88397072ca958b94879b0084282434b839641320d1c107005905660c48204826f46dc3d041218242043409b8159069651b40d183ab887a49521a5d46d07990c76252942c82b304dc851815928da04da0acc10d02b204dc17ac7b70d0e1d1497491f70e2206c2149c38708164fa20acc159193a0ddc642415986fe0dd468541379196043418e834b02b204dc1be8bc718560ebc67641379aee336c5fa8293095a41bc09b8e8e82b30c741a58159021a0eac1bf82f5181232b401792df1a92358c202838727d2362217ac37f08e612b4941918b20de450408d8773053e0f9c24a866d05e90f9e60c8c4925be0f6c62a43ab863a0d2c6bb8bf518be11fc1d54159821a05641bb8bd51a4230ec1d7c661029505666bb8d0b17ea317c329866d0eaa204c8788809114a36540ac867a86970c74086834b07ce12b41d7837d185633b48378df5198d0ebe6bb8cdb075e317a1ecc48b07b10f9e245834b07b308c41e5c313095a11a48a087b507de1d4ca9e434b821a0a4c1e5831d024204341f3837706fe348461d8c850ca619b48738d190b3e19ec45388b121ea216c4558c750eae100c1ec834a87cf0c740868d771a16317c3aa90f1114a35dc62f866d021a194c87395b30cf50f660ce8f3e863b0484086831d07b24d0c1f3837d19da462c3b984ab20de55149828cc7053e0f6c66843e799b62fd43e783e687b30a4c1e583d906ee0dfc5ea8d21190a12bc33087b520de1dcc67b834b24ba23e430b87d51a263a8438890531a310c76133831c80f312ac1958078863b04840868293063a0ddc0438cb8863b04341498121063a336a1fcc477047d0fce3b0875f1a8909c638782712965021e25780870657122cad1431d9aee050487f832b1a9e34cc205816b095e0c721f3d4871add0f96256906e87c7194c94c867a87c320243d743d997ea35dc257906f1a6655946b943a388fa06b21cfc66d0fae1d52090c3a306be0484a36839f02190e8e1af946d07b1001e24a83a28007001c0014013800e004a151c00705450f661af812112060f541ec84272bc234721ecc37702190f5624a84931875048609088cb170104864658120878f06c486e412182422fd4a048d72824304848b0835e82430d7ca368120826f1d84699412186be04dc09083c687a7134c10943c78cca08c42a887b70f5a49dc32587512236))) (q (ReplayFast.packedGroup 6 0x168c08d913b0e9115b65be859f14d115762ae8653004a53bc2d1811b227615b401fcaa9007e1d222b6cba1281231722aec04716fa2c4c2cf8a6916b63c24409855d165219b424d84fd910a096a023c0470ada13f42c0849507f5160633685eb0cf622c442d88a721ea2d7423983e30f4a2d143ab8c75080611cc6fa8c8f084a2d5c5ac8e89166913f632980470ada3974a7784fc8adb011c012856d164611cc1d6849129de30c22b6c047004a15b424994ef164e1044af08b2e8adb124c1fd42ef800a133a023c0250ca6011c5ad8c330cda19ec45290f1232a53bc67d40478ca600940238005212a19b41cf82ef15d5011ea7786530ada011c27ec11b06b213f22bcc66d0ca619ec45290f10af2229c87a8119232a15fea0e8cca8af32df48ca8d4c8adb194c0128b2918b6313430d867d114e22a487a87d3283a308c87a84cb090e105c1f08ba102023174998875f0ee646e43da871b20c50f86243931f0ada0f822b9cba11cb631022b6c2850885157625781330ab913f67b2859706aa458c83c448187c6507438f863b271504665be83e316950096ad394ef004a046221ccb450f9e2c321fdc473075b186c2138a7685df0f8c55a425fa8aa2f6a0d0d483021d05ce24481a10489053e2088b58809b43dc22f84812449011e1588e5d075900fe24d8cfa804b0034012800503c2110401f85a325b255b40b9403f8882009400284f922be437409f870d0e820e6c4024025801a009400281e10882133c01f811b05de4b647578f0702aa1bcc27e86510e921ffc1fd403f804a11040f08005007e201416380471f1201a47f183590e6e2364417924527ba3f1201fc4cf088207840d7951b235a011c757814f0de613f43288438804b4934006856d04be077400287b529f200943bf8779009a437401f870f100915b6257855d9f961ed2026c441009a20122acc47903d108fe23f823e818711cc1a0404d860e0c2c02680c2865b0c4c19643e1a1ea0f822a1d455158114fea2a8a908a7b11fc0d640059dce00121f4c66d03590af615e8dc7259e0fa42fb43e1a79a0f8229dd1ff0f0d14de3a287430b2e1b2c27c85010e2514ce21591be87271c3c01f432d85720cb43238468865b0e4c15d832c8a471d7c62342739b8e09cc79a451196124e7c59f44f78d96550a27ac46302fa2e42279c4832a0d13c63b08f9c89cb515461741d98d4a45b2030c1d900c1137e8a18d3e85a355341a342cb85960ba416844c3902643c440490f5114a325215fc28526da447a15ed16328960af415f859887cf0f9c61c44a3a7de45ca168c2d11d99103601681a301b50f9e61781eb1645011e0f084411e75008629785231db90016002804715da183c0108a7f09862a5433691f328c6229a023c4a3243a128c02383e70986154439684db11d6137a1f3c0050ca6130c206859f1ada341c1f38c5a881b128c8094139890a45546f640058272011c002800d026f1eb4038c5e32599001602381390946001431180171fee0e5c19085cb0f5a178c3bc877f0bce40c480280f91f2a1bb4148807109ee04dc7e140058946001420644e3890e0a1421694e72806052a206d4ef09b6103209cc4a3203e001409c440d88863fa4358840d0e95128e00680468297121c74c401789ca1b6400b4005808e121c00284c3094619540a58471008e121c27183771872323c1bf8c31181a0e2c21682851cae0ef43ab817f21c2202c404888d114e39dc274c6392561138e26184a30caa052c27a885489bf0034966858724ce1cf2261c083008d128e0108047090e001400684db06ee0dfc5d7435da73e183c82242898f060ff2132c6550c9e2fca0fed4ef0626462c25687790efe4c1c07c806d03531c3c3a04047808e0bb40d480470e5a1544a7792770b221404281919d03fa23ac26f41fd8c06462c256813f260e1c3c82941a9808e0bb4a8b80468127188c0d44047a9de011c049835d0bf204e609c8cb08127008402394ef0ed6194c04984f90b2e046c09c85f90c4611040f08fe51fb6167c0fe82650ffe12f2132cc692aca311209ccddb0c8a13e486e921f012b1de43bf813f00da5082049d4ef0ed6194c04a8139097a273c049867d114e13cc87a9101179904e632985370c2e1684261867c812b53bc189918b095a1de43bf930701f201b4144870f0a65011e33894ef004219a4329823320d212bc8af81390ee61de43bf80f9299e011c04a8cb1094613a428888550cfa19e4278859b0c72476c541901715ad011e38682650bce011c2718546812b53bc7c580948a6f382423991050966215487a93bb29e50256338862f0882078404a807c8a6b167c1cf4533868a4d4436f4519988231740f58b288a23229c45488b110121f4c42d84f10a2229fca818ad28a231444a81911915a114469e38a7c89e32bb4542911915c913a65408af52aca2b5226fc58709bb4cd41a244d988aa418a25cc23529b909ce0e98272804353bc01044b5887651ca0abc495148100860108f8b02ae122c00284b906ba0674006906f0f5a4bec22e877901f20a44a8583c486bb194c1ae866d096a19e225cc5f9035232c225ac653114e128e87a84b523b653ca21cc4fb092a0fee24d8ac486bb10e454a42cb9daa0b4c838402182ae128c32994ef004205cc26e84c882e71dac0f0844123b63f92010c0212499041e33382ca810b) (q (ReplayFast.packedGroup 6 0xd8a0c0cd23135e2f9a06fc6510cd6181c33c88a90fa6200445390f51012229442081e104be11a46918cf103720d6c04a87751be236543ac8207006e06043ae83df0e3a037a151cb9f1cb630fa06fc0df054515f62ae8412847708ec576457998ba01246844291890e12a41c58233297a0a4403b915e8adb2f340248ba08abb12a48374413804a232c20986070ce212f431483c28997194433586070cf2229c87a84cb00920c8c6784413821a34cc20995a718bd104e30d865100b319b402c423b845616ac11d8187082514de25e910088d326bc12f436397ea444469941f9863207e215ac607068106661c5842d050a0ef49e28e5681d70404245932d048a0ca40cc8b910d3d028e080842d050a447c796831501d6028c15a93f683ff124c15b40cd819a1a7a09eccb90f9e2f52029c1ff0626129c2458231225a0d0c07b832d08d20d8c09e805287f706e41fd44139b4e17020f3d53303cd031e5d48e5b1891029609780a48093126c96340258092171c0638b7d004a00145a7837d14d9009601280490b8e031c5be955d272e2ddc24084112bc22e32134cae306fa333a063c0c70092104c29b80250902109c8c5877308e609a2240c491092a3142134c61b04d21c0cae48740877f12541df4413804a099c2e380490c36316c29b81f38ca62aa46a641f188e21954336849503e619e41a081f109f50fee0478413040d0566204815887c7103ca54411988de11b455840c784ce0092024c02504ce031c08c85c7165201240028a5f06fa2c82112c0bd02d101260638119004a171c594955d164e104424880491cf21c7c59040a5814a059a08cc025095a19b406395592aba089400281190ada167c8378df514c90896012955d2ab212b433680c70ca2012408c859b07f61c7ca0e88f910fa19e411284951cf241bc0f04225804a556489d41198ca219ec08c88b110b60f8c1128b4887f717345a641e38b3e0f8a063c0c7000a00940f1855d0b8e167caae84811846308424883fa8abb078c0638005004a556454a8a8d08de55745498c8f221e15f20f1c0c7000a194433681e30b3e19ec45288b121e2216c2e3866d232a0094256955d0af21254872837d0a3341bc65e41e3818e0094aac80050ca255741c1866d15be12540f142f9a286307a0fcc4a523c1078e559855d15bd031e01281f90a6e146406384ad23161dcc557859b026a0d9c83785cd053e313c1ed8c42818f146429b81f9018e171c01288b110b6229c87a84ad23161de43bf81e305f204d483785cd0b2e11040f084730bc65114844859b189d174e09a94488a3300942e381f90a6e313420b861b095a462c837877302d631021c0c4a50462122c1898101225a07fe865923700d904b6093812d005907e60fc8651092a19b428c41f98cda031c2e38025231655743bc877f0702229445390f121ea46542bf81e380da078a0f9c47103fe07cc4e8880703f249f20ffd0e108e207cc0ff89d08b8b110c20a8fe8870319b432890d4841b229c2e9880904190be6a0e8874841b109c10640c78092009425681350b89012606380490b8e051c012831306420d34256918b27fe0d943bf92a3058e0be40f08fe30702453c41940c78092171c01280c70881174e45388b11012216c1068473288a2e7c7248c2085f30c4c50f84bf0e4a04fc8c540c7801a0be2024c025026a059c0b285cd290a520c02480c68ba304d4a424537aaba009217cc1350a6e0d9c17c87448a6f04d429b45cf9cb6392460f45cd826a168a2e3d55900491716a50816502ce012408b45c3a71a450a2b8c65110fa21442b845bd835a2bea240c0e50ca212022ddd207048900964658024807f186c01f45b38e56479a1acc5b306b20d5c7af45b9a01a0d5c7e345b7815e058a2dad41d183916ce83c83551ec9011e30d8617287d00fe3078b5e804b00fc023802500ba16cc329861b084e11cc259834110aa19b487a93a318d116ce01f8047004a2cb43368473035a2e320f8c1f11ea9156e33682b6881b2e4420642538932094a00dc019003507ce32a81f2808f156c02341a98e5606a22d2c48728090fbe21d83ee8b3317ec9454201896208022c6c6012141162e00281208a8f12944ae43018602495a264c47114010fb620e899687cf11c44df4297892a377204ac41713590216249849119fd01762498495186d011e023859b007e01740128085084e53bc8828095049b19b42c24095a9de441414b4085804a0174023803f0b3e186c32894ef0b46046c3ff8085012a123c249906f07cd0256a4194ef0b4613e486e8ddb23ee191430d865102361ffc21383ed09920254126846f0966215487a836f09ad0936af08c28812b122c080824d22d202542fb44c9abc22e9a1f6c4270ca249ac1d983ed18521324623405d808e166c01f802500ba2cac3368473035a2e1a02ec03f0ca2009427c94ef0b46376c86e811b0b161ffc2fc927b027e1c3402e85468b172c8c5938b2f09260aaa2c2c6530a31160e32980c28b03125415b455d88de0ada28cc473056f186c15b41a18caa11c41a040d99e12215201fc03f004a036462d8b7d1aca18643298aa929de353206cc025008e00fc329859b18b2166c5bd861b155253bc6a5403f804a157427c94ef0b0247dc2d18ddb01b244ec08d8653008e00fc62d859f152a068428c4581804a194c5ad8b290936) (ReplayFast.packedGroup 6 0x7541ac8671004a02141af88cb003e038432980c3115222c442d8f430fa602543af8d6c81c31224303866b1a9a2b8c49a88a5116243c442d813d06ee33fc6a683d104d1007e0038085119619c4012835f06b2075432980c3114a229c45488b121e2202487a880110b604f4834924d003e27d4089811101c2181c3358f4315d62fc41fd94931be2440464c8cd70e361d5c45a40e18ca635345f58ae32b2a22ac1bf8d950e361d5c64988b501c1056632992c6827b181c0f982f90cfe3d0c628408586b207540038025010a060c0d081b9095e04f4926939726c6007c4fa91d702b20c7a0dcc653053906866ae8d6f23e2360a0c1cf51010b051c1ac8007004a060c1018085082e06e432980c311521f4c40088a511222104303866b040a081c01b80950eea177ca9083df0eba0b6a042c00703aa194c0c1802506b2080c14e80c3114e43d440486070cd635345f59595084e0684042908b03ce333a14ec6070cd607cc2398481056d080e60180830539060ea058653004a001c0ea8203018622a43e98801114e43d440488a511222104303866b028e0be41948aa9174a11fc89a87a50eea105c0c1875d07be177ca90820705b71bd4039851b05b6230a194c6530186229c87a880918a22fac6f880491b2a1c6c67f80dd228e0cbc66742039aba186c554820282d71dd40b542f9837206dc62841f383e6316a0eac2f901060d620b9d24d065241a40ea811f02e604921adc6532b290d6601286710c52001c30d86530ed6406c1f980c3114e43d43af84de85f31574012800706b2194c17c92c7088e19ac0d683231a7d0d66635834f1a810be61918c44853b35bc0f88c6a84bf12643ba8dca8407502c63540e195c6038466741ff9e4e481a06fc1852615036666a8e4917dd031e47793f311e9014e253848b04660c4c02940c38cd64a3a003c0c301be12c400384af0f6a1dcc32880252b4e0484303866b0cf222a43e98801114e43d40418473084e1e7415b87030926031c6f19545035e0fd48b78207249211044fa808b0539031e0128121095e150c1be83230731030e06f80070ca24d0c25787b50ee60094ad381210c0e19ac33c88a90fa6229c87a808301b2150c21384c50f35001e06380df0ca20094003866b0c0e19e445288a721e243d43e180c306b216d490e941d001a0be2061c6510916181c3358679114a43c43e188a721ea08c406c83cb09ad001e01280df03fe186c21380c3000e161473c866d0405030e09084b10ce212a404687b520de1e04061813528e2174439383670b2e111415c874d0e1a1d04369862907e6425a061c65107aa030c3368c3b06de30aa0ffc121084e50041ea85852bc219b4637418180de02343da87410f0213dc07c413d8916040412f40d98cd60d62063c0c701be11cc3288025030212bc06c813d0cd6181c33c88a721ea07fc133835a827b1ed43b986510c3649748378be281b3060425787b508e6194406c866b1b9a229c458880910b6392472d9501027a0e640a18de306ce0fd428c4399a0de32ba09ec4730ca207fa06cc181095e1ed4239812101b204f4151924911d2174c6e8820d8e5e40e206cc427092612cc06c83ac830311cc328820d073219ac3038679114a229c87890f50f8606021cccba90cda1602106c4b10ca207c41cc8dcd114e083440484a920de173a1ccc1f10f9e30aa1add41d17710a8e8c5813100b60fd413141e7895e08cc0f340c7804a037c06386510cd6181c33c88a721ea565438d88a521e21f0c25882a3010641bc006845f095212fc2e242a38ca219ac30386791162216c7a188a521e21f0c45390f510120d6c25694012686450429f82a3055e0dfc1918c0e86b7194433586070cf2229487887c3114e43d41ad915f0ee6194433586070cf2229c87a95950e3622a43e984270d4e54821adc4e506b3124c2c240c7824250040638083001a0b5c1ad40c788e6194421380c722be04cc13191fb0996124c1ac84b31cf2159c42a87f50731132e5ea911119ed031e213847307aa12cc42a8859101221f449f80c687d7121c34f435b987607c45ea40df81be167c012867106b6181c1f5435b828e0d6a209d4bd00ed0fae314900686b70094090423b811e543206fc0df004a232c1f588cb0826037c012823b0c0e19443358679114e43d42ae865106b50d2e338834a87d70fac328866b0c0e19e445390f52b4e1df21f5d5a702190d6e2bf941d1552308a11dcc5f19b619b49544181a83a2e6206fc651004a15f406f8ee7047606040908adf0cd6181c33c88a5112206e43ba911715d9060624380250202060412fd24d20d227d40208244830300941f5865103020d8c335835b0af219e40dc88a511221e3a11dc57d01be3b9c328802504be048453f866b0c0e373445288a71012222c11d446989da15a20f3c3130262079c131425f81060094a00825e86c712b48c88313090e4ffc9ed812702a2010c66191d884bf19440c0866b0c0e15b433c83e1114d06063288d4f0706317a0acc8e922bd037e2be8651004a232c06f81810cd6181c33c88a91002097c56f8ad303720564576425f84be5004265435b99f60124626418181be04340c0825f8202122c92689f50b7506066a786510ce2317c6f58aa881bf194412f836301be19ac3038679114e20240c08aa921de15ca12fc12114fe271456940df81be))))) (q (q (q (ReplayFast.packedGroup 6 0x34221acc4891f6605fc684831b0ebe1cb41e9924a83e319b40f8847309c50d2e5918b5f0cda11cc0d6424d892a093218dcc330cda0c6a11dc23b000a00341a5423b807e08ea09bc137203d08ee11d8071801a1eb41a58071203d0c6e684831b035908ee003801f034104962e5839c818b4e7c67a400796b6001c683408391960494062808319e10496ad3823b1dce020c11d8125010e162c0628bdb0caa28f445390f50a6d08ee11d8083018a232c569423b810603144658371197d049604180c5024a0d6411d8a6514fa162c335813915b108ee04180c50996232c0928083018a0d642c58607003e2f6c6e6924d115206bc400823b1912493439690392a290d6626590e706b1049604184bb024a299425f8a7c824b020c06281250997232c5b341258976031404184af119632fc5ed861b292619ac699949d1a62078409244bb8106031446581e90976048433584c5835a34c20e4d069095e463c871915e8267167c2af412588f64f2465040c5ab4e1312026c4110995006e0998dbd258611540e181c9023e006c02680c48213042471e832b032a190409244f7820a51d424044e5820a1cb4579825689c706b45e9439d89c6181c1ce44e396be17ec5b044db850a095a057c0af02d11326208828509911316262808309b632bc2c584730cd6137e0d68cf489b7020c262837d1581132e3ba8e04898b020c1bb847306de2ac42c5866b098306b456c44bfa8122b6225dc02505da199c4ca44a79f160482250c60502410d561b78ce086a305fc98b42b58cd612442398653081e0ad2167c22d036a0b3c12a835506a250da240c1050e5a270412b445b82060592193c38708ea2154193883d2ae10cce88188492b0903a638f80e906665072193c85310aa212c87a832688934fe40b0c39902c10b8e33382e2881b0084206407f80fe165a209c4572619008620980210225104e28e85290a563b82206c8871dd902c66e380b10b2d10060f6844487f703f48bf43f59f0a0fda1b5c1ed06d50fc6050862308010fb621585f681f3291c07c4091843e02e404843e1824e5282102c37906de321a0c2c5871c0225ca042c185040a021404a43c982360f22042c0850ff90b8e1718fb287bf11243ec43cb836a105c346436b8c16072a18ac13524ed079e20e81e685c7040c2a882e30b11052e21784bf050a052c1b58315032d0c3e097816281830304056830e8793176c26089ba875b02ec456433b832e087a0fbc31303ee2352055c42f01550496092833b039210320fbc48b0656040412281f7032a04b21ccc12f00590e2609a9092818336f4961845f03860724060804327f10d7e09a95aa865304d40fb430fa58604cc0e181c90086057a17cc31726790b6e446891f1ae90afe122817f27c10ade050802c81570e2c055419f923e31c20cbc197033e00b214ec4351b6d00a609f802884fb0c549fc426f8c464aea136d39108920a5a134ccdd01d22fda103c41104a5080e2d585ff0529079e2128c8c83ab09b4137884a83270dbc5eb416f90061eec2f38688829f16ac250413d8b5609f2073c7b7253e4f943d692e923ee1d14097918281c31254116838707d901d6097947a80a3232c028405383621652028c05328da014c0a7805116ba01d4536837716f901d69e98b1716fa124c3db827f0e8612a438d81e716ed0146029814f00a201d44818b2880eb1edc13f87ad0e8612a4395872516e604fc5bf896117010146029814f01ce0144070813d00a203841bb807481c31254070811102dd03861bb837314c101460708051027b240c591405181c2014203ac90314bd01463db849300a250d41bb8a5d14ce554c20884c9050a2992028c4930f6e01d4245805106ee297a070c495074204f4070816fabc22d7a09ec3a1092a0ddc53384112bc229ba03ac37714ba1fdcaa9807509c62992073c053029e07540c993d30406039c0888b230f6e36cc92692791fd1039e9e9849301ce037409e89d3101e109447d851081cf124caa9820701ce10944818b1e81cf121caa9822b08e6578474d83e713a612cc38d875901ce21541a3880907c20c3c4a683c902dd064e9e98203032603744c1871b0f6e1d0a0c9c65d1bae09a40888b5718ea064c1f0885484d319746eb8473040e064c1f08855191e0dcc59c41938b66121c22d838b0f6e1fdc254841282df1f240b783890f9a064a103c373166d080e5868373161107ce142911f057e3bd479641e788223a6a0eac7b709b60bd20a7c05328da053a0dcccc123021d1a0d0cb4506fa298a0a7c053029e2df45a7836f16b9053e01e8439029e060e5a58b130e3e03a425d9208829f124c1b783a100461044af08b5080a7232c5c18b8f029e29cc0178b71030619746eb876122860df4599825111f22d545bc87d500a625fc58e418397062e3c0a78a7306ee2d8a0a7c14f030619749a18b831666375c1b18b708307053c5c18b5508de197438f87cf283a017c58e88fb10b6323c5bc84a505462ccc6eb8c7516e2100c76484890a8e0e2c15791d500ee0a343878306829f2e0c5b18493029e2d540c18b83019257845c9418389522e0c3da808d0f020dcc07c81a91685053e5c1836f16c504f632f8648822742ac86285251ddd04465ad8425166903860a78b5a81bf07944fc401382da004a061c3f12335025606f8e5a810b18cc884401f800e) (q (ReplayFast.packedGroup 6 0xf4c24f426f886216645ee826f17c50f4e11783d287cb229495843d388de22c442d837917620a746478bd883f7006c93b81fb07ca0f4a0fdc01b104e49dc00d8ba5174e08bc0fd867d0b32166c5d485a31745127e1b7800688f7540c65f423d9c9208f46b6818d1a5d0d2e1a5867887cb0a5461487cf18d107ee45390f503f50f4e1178c1f188a1f3c5ce439d949e2eca1adcba118820a5462e4235892a19b423689b4835706ac11a92c885d7521c041401b873a3e2c87f82eb07ca006c090866b06b6099c23d88cb28aa23e443e865307a6128433b859f15760dbc57643d387a62b2a23dc16b1ab50f9692681af095e3e2c00d81210f6a1dcc6dd8895115216621e9ccb703c6345a00dc01b073b08bcad3839d04ce020c1f283d308f637f45f98cd92622525223dd5a704ce0e8c04143e584ce0e74ad383e515760dbc56543e586fa0ddc65b43d395b22bb46fe83a3864604821cec39d04ce020c14ad5031012229c30784e905290e761d195a71bfa0e74133858f14fd0e76ad383a31bfa099c2c7839c8747099c04195a702423cf42cc435d8ec60d721ceca7906de29ea0b5c60502d50d76205958482d7102c0b5435b84ce020a1acd1510bb50d5647288648697229c40490f50663422c3d3431b8c0a1f42009c80921e208b412d81d5002507e621d8489071626e40fc8f39291600b2092c42f02490bce0cb952281b319b433c88a7045a11fc0d68f0d01b1098613083af046f183c5e241f9846e07e215bc60f1ad909863078cd8845f0e5c1f2806883bb19ac18a8120824f3a2c17140f5892a12645b940db8632049c2aa80f501b5075e09884ab04c207740eb822f00620ada16bc50d269508f623d865504790af614587a31e590ade18c918484bf3a540dd90f1114a4ec451e86330cea097a126cc2308fa19ac0d68c5c8093194c024422782ce0594050803083e3048c0ce944101e203ec08f842b0142087a022c551259a23ac280804525ad032e05682b6811305341134069800e003600682d680c7018c044800700d209342638025057a0b2400687ad290647f432880cb093619b417981f109f90bce30b860f06a90af63288535004a11cc15e836f2b790af624d866d06820dbc20882c915650936031808900d20094164866d08e6001c1bb85bd0ca6126c00687ad290647f406581f104b6046c2d1824c8197126c3a4811b0195093630786171af1036623f866d0e9213ec33c915500250226034800700c60224329866d004a093426380d90c1e2fcc3e78cd881b319b424d874909f619e408d81af114e09bc40490f501b250742cd8bbf06ba3362126cd6d0a7a2fc2044c653004a093429a80891bb2162a044c19d093619b409182ef221a077ca20863f0bf2047c3a480a103a2046c10f843b057a0222177cab507462bb2126c6530cda35b430781ad0fa211f45758dd919ad018e041800700d2018c12642e590aa2164784833080c70b94263806305de0dbc5cc82f318510bbe1b78c2685cb009409182ef221a510408f812f0a064b82126c08300d2316c0128007049a0b945d08c5b18ba112c179d39f11ea22343af847f0ca20d740d68f0527550b960ef8dd92882188c62e8c2301ba31642cd84d50add09360029094826f11fc261406980d2001c126813700d2001c24d8d730282193c1c8874885c7199c0258103094504de0348007026e093624d866d24ee046c12d81f188e6126c33682e4826f001c034849b24ee0bb408d8653139e1d22034c007010601a2038c10504ea1392034c0690242317c1b9836f1832136c615406983e201c4091806900c604da034c58b09ca188c0344137801a04da11dc60f185101c6af5807083e307c45d0847f0ca63174225875f273e06b447a88f90c7222343ea85bf001a1eb497d8d9509a61de4022931883e34174594861b00e1057e74b867e8267122417140c5803e2e02034c4f901763dac2a4812f025201a2031c60f06de30a201fc85b18e9001e041803f185e19b40038bcb08fe137a003c03f0ca6020c61780c503e204cc00384831f7233bc24c81011cf6057c67a811b00c507c601f8083185e19b41268cf0826700fc0f88cae818b00fc560823b195e162c0998bcb0caa28f445390f5018904ce01f90e719ea04cc679424d88e6137a11dc03f03e3020c617866d08fa137a092c38b09120674a2081cf012101a6270802c807f001c9178083000e00fc336865300d2125423982dd035a43c433f825b024a18140f8847303da2f4c4f78d1d00260b2440482f31a0107c630285f90cda11cc0d68d1d03be162c565837d196d0496239866d092a0b74878867f04b606b4329822d000e07b433c8583114e100c208880921ea3c3400988ab0eae138c244819d27ea3402034c49f0106001c01f866d0ca619e445390f5073a067418d8d091bb24c5c2c58ac50266341a01fcc3308e630e426b81ad11f619ac42d8c3b191e00fa009c069002608f2088c1bb04bd00fe1648c30800f232c0038b57010630bc1268cf0800f232c041823b000e00fc012801f16c22c8c5ae866b024a12543288679114e43d44bb858306b650743ab840302221c6c6d48b44807f001c1a5803f03e200fc5cd9409187100fe2448fb302fe00fc1268c3909ae194c239875f11ea06b44469412800f30cc5ad80070c3624fc453888b21ea0d641cecbcd273e) (ReplayFast.packedGroup 6 0x7e0f6801e80174a9c00541bda1de020a0d2c59f291e3a820b5c323183d0026465800882bf02e4a3a95ab011302241144141870e516a08fc0bb0c46424c0b480d301f610ac11081a507e213fc276870d0a99027624d80d8808b19e400dd137114d0026022822f001232fc66c801b184619b423c81ac8013047c022800900360274225866d056e183c0f18aec823f02742fc8045045e05044e7815f01761dac25e90350e3e40a439d956880b3194c62d80591a5d0276022801b045e194c0af876b097a406c04e8623023e19b494d411f823e316204ec04502be194c00d809d2535057e0228009003608bc62d8d2f1ada19b423a81ac823f507447b887b11f221f438f824d0b3618d43368c5c81c71d8c2058332813b19ac3368c5e808b02740228df5045e11cc33681ad198902760228009003608bc6138c1f0ca20274191876102420944a778c20813b0114004801b184e19441178c1f013a30ac07187611ff63094128817f0176188c8958c2081c7006c022822f183e515447c887d11ee21ec47a87d30ec210740048c270ca2166c30b86770f3e18ec3818705181602e40b4874101ba1c6c95a8c28813b011400d8009184e19441178c1f0c0a05ac92e81fb18410116117823b013a0114336837d01c6055cae3885481c711bc2604045813a08ec022801b045e0f941be8651083a0dbc3b08a8f03b655741be8a92813b08ec071809d0cda1254a0e815f11de43c412d811b02ce059405081a4813b038c0a3823b008a172c00d81ed045e09bca0e836f11f223ec43e885b06f2119408f876b04ee02e404e8c3918a604d414e409d8ebe09947c88ebf013a1f840de4277981a5574608411f838e074c0e88c111862047c194426f86f20dbc607835f000d09962cd848c84c30a04a0e424d8b36194426a84310c7615aa11dc22f0036002411d866d08de37d40d68d3e84773114329823b25a2519492e423d870a026a0eec66b03b9057e24a941d02be23e42fc887d126908ee1b78c36808b11bc11780450cda08ec6fa81ad1a8908ee0048653008a08bc11d866d0c0a4a6a11dc653092a19b423786050cf20d0445390f5083a367469f4045803608bc32983b9008a31241b7823b24b90116117801b00120ee4329866b0cf2229c87a804484771dcc8c58c3a83f71dcc9d341dd8c0a26d20afd41d0e3e23bc73c90f10806057a022d41d115610f4622400983ba038c33382310036011400481dd209e0482004c1dd01c6199c118801b0012011695694ef0b5a4b540224009914a2244878800903ba038c3338231024219ac0fd92ad24ee4b342d4811b09de096c24787b50ee605042eb41fb8012006c12640098012077400d81fb04c208ec3368495054e08f211dc26118521664090823b0cfa16841768c2484c3229487882610cda125413b4261914e43d41178c1f276e30a211ec66d02ae0fa20fdc00903ba006c5468abb0cda12540fd95bd23e507ee1178453156100261be81fb0cda077411780091bea4ac456c4009845e229c87a800883f7077400d822f06fa2a44329841d06461d840ed847b0241077605480e2826f1d949db91c50b9102a669b84591eb20654123810327f2112405482e281c70774071801b045e04dc11a866d045e156432a82ef097a4f5445386791d1e098209bc1dd01c607ec11e866d026a195408d822f0ab204dc25e95651a121e9424d932a847b038c11e41378cda34c40038137257d08d6620956518b90776071801b045e2f6c5df8ba10cda077453f81e317e208d42d08bef05da0e8a11ac1fb0036038c0ee8ba10cda29fc5df81e317e24b340408265023608bc1588235073e12645e68be713ce1d320eec01b01c62e8433681fb023604d45e6849b04b643c445292b117e5038e0ee834b01c619b40fd811b092a096c8788853075e0d6c1178a4115610776071834b0cda07ec08d849504b643c413540e380360d6c1a581dd022a09bc6138a8d01c6167c785447ba9de2a4a0eec35b0036133c1a5801b045e09bc60f849f04de006c1ad8a8d045e307c2328c2103ba168461289e706fe302a0eec01b04de0d2c1178c1f08ca30840ee86550cf611ec45341ddaaba077224fc85508f72024a818c2887cb0df4548426f86b60d2c00d822f06fa09ba1adc1fb06b619b408d849504b643c4429813507ca290487888a50cda0fa611792b119890f9624a836f1482001a1adc34b003608bc1ad83e5183e0a5461443e58036127c14a836f18710d6e09a81fa869707ec08d822f06960f94336849504b643c4429835b08de0df44e8841d14f90f9600d834b17320df453a434b83f6046c1a583d38cda12541cec25b21e20b7623982dc86b729045dd434b83f6006c5cc813506de2e6a198d55d024109be5488295152d08de249955283f707ec11b826f17e6336419887cf1ad90cc63028d7306623dac6b343318a0e273a137c60f046f07ec11e866d04ca08bc33c88a7101243d411b8d3117e6336423b8330846f07ec11e866d04ca19e445390f5101208bc93b823710722fc211ec01b045e0d6a11bc23d08f508d65df839d17b507ee0fd8235046e37d41178cc508e20fa211bcdf5046a08bc93b82370f9e34fa11bc60f08e21954336834a846b194c1378237045e08d45dd426f9bea49dc24a866d045e2f8413781af04b243c41f2426f845e2f845ef866d04de))) (q (ReplayFast.packedGroup 6 0x19b487888a5090a34c2004c00f0012162c335807d2506046c04e818108e606b4623409d80fa0024941811b0b1619ac00788cb0ca631043028749088e131203ec00f000e00242c5807d06ee002400780070b1601f48ed897680fb003c4658ad30ca60c6c6204069801e232c5698755188100969a180088047521c00f4005804a0014004400f80460ec43b9915f00460ec43b9834f03d6232c62e800f091e1ed2032c8cb0ce253bc03e82ed0c5d008e011806900ca439c058406980ca01a404e8023016211e43b09455001e107447a844d107e0e9413c8256813b232c589956516fd01a600680658402008e03480b10ca6008c032829b1ff50196a2a88ef0646008c03480b108f200244658b4b17020c5405888cb013a0194594409d845a53bc0ee40698ca600241918761024201a4007825109260684aae8b4906fa299a034d4550012008c1918121004a23bc0348479072e232c3388b4b290e041ca7781dd227618bc22081e11cb101a600488cb046a02741cb832302425574034409d919603143368479119637d40d68b7e80470024465865300460274589832316361d8420e918b0f06076c588409d8046099c01188cb0272002411a809d1bea1d847478a5e813b4f7c53440238046569c0118009072e232c1d1949d00d311040f081768047002446580d9004601a411b809c8047232c00480d90456194c23c8397030a078411a80c501ea008c3d38e9b11de07765ad81dd16e5008e115802321160c9440640d981b22c4a0c2c8cb046a12a41cb823b030a1ca4391807780ee1ed211dc65301ba08fc40788fb28a908d60048b21001237d45a54201800a0e8a024c04915210776188957c838710aca29802c837b03fc2db41a9a1ae04d43b84183a1ae04d42cb90931c0504e618a80b081f319ac07c86070646060c11786530cf2229c87a81391ea206a462092c7088e12f43d241a981f20c8c0c186070cd6194c33c88a721ea2294878822f08e61f0c9d08c46827304e407c83230306181c33586530cf2229c87a822f03524b1c22387a50f4e1c6c3a187b9097906a64658c40827303e419181830c0e19ac3298679114a43c411787c3173a04e4623418381620c8c17540f99196003411780b106462d9c07c8065164a0e440c0c6530c0a1ffa07cc00d064608bc5b3866b161e11c422740d99bea2c1a062cb2306de2ca2058c8cb001a007c11780b116ce0c8c06240b1801a08bc0588025003e03e45b780d904be2d9206cc0d9001a03e4117801f016219b40128b6f0476125430287490b06046ca42820081f337d405840d9801a08bc0588025003e0edc0588495001a08bc336801f01b2001c1b78b470c0a097c2c18b65040203ce037808d035203e206cc00d003e08ec058849508da0772058c00d2b4e007c1178b25004a0c8c598409d88722d72034c18316f9006e03480831649003600d8389001901760138276801b006c05d800d00ba001c04e849b2126046c336825b102620249bf8168813b0024773801b001201740de800d00c602740348c40813b001c004847109260274259885521ea01a40e1409d8822105425a8c3e80bb017400d406380de0be43a0870d013d017600680bb0caa05a406e833e80370024a00801a808b046c84c401b80123b9c022866d001a006c32a81ed01620174003849b013a172c0318e091a5a11fc3c682972bc20b74009c01310a90176006801b008a0024773805c816319b40f6805d013a0b2429e8d38813b001c24d865501b218140348d3a80bb0a546fa8d66808b0024773804480b3010c0b440458012006c02281bd00d2310a022c01b01e631640588c3480370024a00801b1dce002200dc069013a185c006865503da006c1328045000e348c24b80d8808b195433680448037185c079809d001a002400d8c41224a23e4272887d1142016200dc00d0012139430b801b187e311417291188037185c00d867d0b360174007409d895241bc0798009001a02742728234813b185c006865503da19b433c88a71012060404e8006830312a4004800d0caa0fe406e818084cb003432a86170cda19e4458885b03da11c44e88495083a036211ac23504ca166c02e800f1889099623886170cfa229c87a801b03874e8c62340f381820022006c00902c20032058c493001f29048879454801b002400680bb02d2194c77380fd01e60934132827d0182424c08d800f17422f345fa849b216d003e08d83d300122e6c5d48323173a12d41b98b96801b002477395a7280201c432980b1001e2fbc5d18bcf1bae00345ee40b18ca62e945e88bf11bae00345ef400f8012194ca0081e32b4e3b9c2cd80b12b5601d4a3a811b01ba010c13b859b0c2e070c5d08bdb0cda003a0e1c7ff03862e7213bc43b032e16920e1c41d22861d8447a88f90fa615c43cf871b0d4d02c630b80b1174219b433b88a721ea51540348bda816302c40e1866d0b7209da0e1cb9706e62e6a095d069249a04ac0e1804328e909de0038b9b175e106413b427d862604d4a3895ab094a512213bc67b0aea31d2137c1e3073109962d7853282c304042458245032a0cac73d81e302c1093613a80a5008504de32c8136818b009406240e988fa03a20a7c659029d00862fc802080531a740144047808e1872092cdd9024908ee32980508453001c67c4069872e01a20f1c0f304f9) (q (ReplayFast.packedGroup 6 0x33240098c4b21de04ac11483731919004e0098495017e5782009c66f092a07b400980bf817e0352009c4950cc211c43c682970026214a05fd4752b56037408d8d9524be3e62049c0ab2b4e1edc4ce876b286602cc6218c470126311426a81b9217502ce10390350ebe0e8469340ab800a2f943db8c9b133a06e43b58be117be066c5ee40938ec2148a017c02f003f0014049801f000e0484a779557020e0c0c21f401f801a001c0908f8b000a53bcaab876b2af202ac00f409381f2024c0068007024253bc21f80b3014e0bdc06384ad06ca118c18c81c281270014049800d0ed655e407180e5001a001c090809301c60014abc876b018e462c2f18ebf2042146c800409381f2001c09080930c46084410b80bf087e55743c18273289e104c1244093800a03e400381212af2188c098876b087e0b1c09c8093231617b42a64093800e04847c58092803f001456e8af102322afc54d801f15d24b7411681408273001c0908623001a07b42838f911d7e40842a78e011f7e1afc8a487e311821c1c371902c8263001c090800d2aba031a089c1d30511041e3b595791fc903e6002800702421dacabc94ef2aae3f92072c0e501f23be42948ef081f314bc29590cc81cb3bdc869852d2191038e0028d6b19c60df457c4021881a008407181130a4242c2071c52d0d5903660028d350ec635d2063c0c7000a4b6a06ac00503ce34d420f8c9e818f00145788abf06de2b3a062c00515ba107457840b1a2c601fc8b640aba01e056c75f40878e760b42006cee70019007e002801f15b90036006802f8cca001c9df8120804b1da439590ea801b003400381fd024100360038121001a009400290e729de555c1bb801a804b0014873800d0ed655e419580070242021c0028d751ae2024c6b584e70b3a1354856400d800a1dacabc8add000a2bc4873800d11de11b419580070242021c0028a9b045a2bfc5818acf29de2ba4049957d15f2139c1a984d52171006e00282291a36340c32e8190800f006c1338005000e5184017800728c202c400d802500f307e40554025872e00940414007800e51b400d405b8cba375a024c66f045a196409e40078092001c00d82671ea200146958c4b037619bc3ba8d352aae09b2003c0050092434469a800500922b748208007003501267a8800500b601e4aab8049003602c4133837d000a334c61687752b3901e603c805b003602c41be8005016e0dfc63e407980b6001400d8007157e0de405b8aac80b7001400d80c51aa2016c66e807925aa35c203cc0050ec239044778841220646aa02dc07900b50316002876115e2006c0588cdd016e327c13d80c50ed63efa062c00519ba50e49c7921b018a53f46b840c58e3e039479740b7895a0abc21a81f50dca0d943c0831904e21c9a058c01b0b960f6202dc0051aa23d4c630401b807a006a011c5ff238a053a00dc0050036008c114809d159d01260028af100b62c0a011c8cb004612bc834924d0b9608c4024848920ba510419b920303921ed41b091ff0d2e2012024c0050046006c56e808706e23322011c00500360124011922f1a8d008e0028022813b00140174023804600bc041c005160501f60028d74804700140118d3480cb00146a3404980360094024801b00fa4344032407d8462008c244819d07160514217891d0d5601a606a944080cb001466e837115e1012600d80490049016e002804d15d1012600284a90092008c8688d348093122c0ce838b085e52ea011c005004500960128005005e2a6c4b08ae8804b001469589611895008e1bb8adc8037006c48180050046347c32c8765003643fc68180870eea102c2ff83551975008e011801b21fe0ddc00284b1072e555c57487751c0a2c0a011c00500360e5c87f924d119635440d79557092e0e1c3ba83dd1082238400294171ae9007e9db8b02803700f4002801b003e30f41bb8a9a803f006c002801f00460ddc68f40238cb2375a00fc005160610740718e0503f62ba200dc03d1196006c002932515e1006e0028d750916006c12494ed0489006e0bf800f8b5617fc51b400d800a450c9db865d1b0900269db8765018d001e245823102760c4c25290cb22820aec196806d06850016117800f1196001c041918b0ee600340048005016203e4151813121de016c13181e9053e06bc8b7801b037a075a00dcd2907c62dba002c00f000e020ca4386530012003400780070106007c0028b6b14ca04841be866b168e06941e8848b161d003600788cb000e020c004802316cd00260078007004a020a003c00901620c540078009000e0194006801b0092124c21395e1188d019602480090cda124c05883910739012600480f9001a003c4658c4116ce34cc329861b001e232c55494ef1a450026007800900fa2c9400f80490242186c0324049801e01f40048b25152201a402482b5187e0dfc607837d25be05aa03ec0690092002400788cb0cda125403e81210b160014aae81e903c20e44ae6407d892a003c03e809d0ca64b1c1be8b46813b1254336831305fa4ffa03ec15914c901a60248009001e232c6208b670ca601a4699955d0706348a034c01f036e181c1c880b68093003c003806906ee003c465804903d2001c03484930012299454886530ab50126007800700d200242c5837700922992034c009001e232c6208b6700d2) (ReplayFast.packedGroup 6 0x14043bf83ec80c3078c00b805900e2087c0b0866904fa059c0b4812f01fa010c0cb81510b5e05d41b2876b206a06ac2358e630aae1de43bf91fd027e01b4107807f0e8101660f1842b015a03f40b4402589e6005e465827d02c20094059842f0806030421d8037002e0164030837305f90186030837302750186030804d0575018612983730279016609c827305ca0a3c24b81bb0cde1dd41218847102e097408d9092802f016413e8161004a02cc21d842f298e100c03881e300c2037407e8073025e09bc0cb81511d5a06c403385910c8a320c10a8017010e0aa4105848f0a16068409889d304c5021e8ff923080e701640b340678e561cec97e87ac80c305a402cc27d02c20094059843b085e531c06081e30176028405680cb254a084410e91e302fa19142c892950a0a0ffc8ff803725560b5489f403783ae06040de81b9040e06b2012c02503a208440e38058804b0094201807102d2059c07e8101026a04bc02c8151024616bc03385f904365144030876b06ca19a425c846b0aae47f40398741006e0bfcaa540738ee60404395833d016a3adc184943b0301019e0128167025e01640a88169020201c411085af043619a424e40378b5e514427a8457068500960f180bb014202b405c80cb254a087409185af28a213d42f88457072a140403682d10e81002e0f180cb015a10ac2d780b90142002ca28806109ea115c22e8395096e00941b280728017078c06580ad085609f401b80a10172002c0ba80670e861d04366836500ff021c22a848300fd021e043845f096e01fe1fb807386d23f92033c72b01cd00ee3308659032500e6af08184806f028405c82c0806b0ccc1bc81dc80670b1c70f80371f9e48ac0198ebd204e00ec01a4037858e1b4414f82d31d7a1514180923525fa3ffc7c7800100e60f5c2ea86f110de48840df816d1eee1ce410c9260806b148419c40338df61b2c38985070a7215147ff8ebd00663f3c169919f25ea21cc7a3882f0fca24547898035006e3f8c1568e65007100de48a8f1300ce3e3c0a68f77006e2fe40ad900c80cf07bc7bb931b201a3ef40ad82cc806b43e4806403380ce00cc16382df05d23ef47f189232636461c7898f771f1e00d40aa81ef176a025c00087db259e4b2c3f6834d25ca3d1a019d00d09de01fc01940399eee05347c740338132387c0198039219e3ef204cc15b00ce02643ef888306250e761148139064624dc1924005800a4f2a1ccc0052acd079e00281e6840b0014102438f800a4df2028c00500a109a6002826882e300140b84389800a4bda1c1c00526ad0da6002840686cb0014abc435f800a555a064c00501910d6e0028ea686a70014764434f800a4b721a5c00528790d060029290867f00148ae4337800a2cca199c00516a90cb60028ae8865700145674329800a32ea192c00518790c8e0028b62863700145784319800a2bfa189c0050b4d0c0e0028d8885fb001468142f7800a2fb2177c0051a550bb60028d5e85d700146ac42e5800a354216ec0051afd0b6e0028d848577001463842b7800a2e4a15ac0051ac10ac60028d1e854f001467642a5800a360214ec00518e50a5e0028c08852b00146c3428f800a35da144c00518cd0a1e0028baa85030014636427b800a315a13bc005189509ce0028c6084e3001454d426d800a2e0a132c0051ae1098e0028d6a84bf00146644257800a350a124c00515b908fe0028b70847700146a44237800a34d211ac005172908be0028b788403001458e41fd800a2e2a0fdc005157d07e60028cd283eb001461641eb800a33a20f4c00519b907860028cea83bb00145a141d7800a32b20e4c0051919070e0028c7c837b001460d41b9800a325a0d6c005193d06960028bc8834700145fb41a1800a2ffa0cfc0051809066e0028be4832700146034191800a2a220c2c005195506060028bb682ef0014654416b800a2ab20acc005194d053e0028a728283001468d413d800a2f5a09dc0051a4104e60028d0c826300146bd412b800a2be208cc0051a79041e0028d1481ef001467140e78e4a04fa071c72706d101ee03d8504817f121c21d8287051e0a94385838f00d9029e0a3800d000e10ec1f7819d02420e34a20832b01ee068c21580a7043d02ce002801317ee35dc0028d35224a0b6c47a4013800a004c05980bf1a92302420e912511f6216c3c6836f18e64e5c69040bf8166004cad380bf01c651b41ea955281c71f3ca198d40817f0dbca368bd48167004c05995a7017e038c07380f9800a4b74aa940e7800a4b7420e959b08de2eac5f6876122060e1cac9884281c702fc07180e7000a0de405b8bb681cf001420e912511f6216c3c68379016e306a071c0e301cb00140c940e3800a4f2caa940bf800a312c5f2849504d61f3c8788d4307223e62059d5a70157004c05587b72b1d02ae05580b328da0dbc61740b38f6e1dac05940aba8da0dbc5e54093abc22fea009c0130126001420e80e7181233b489288fb10b61e3463990ef025634841b98cac8127004c04980e72b4e001420e912511f6216c3c688f5111a067a049c00501ce2f24002809321de04ac5eb8373176d024e0028bab000a13dc4d9914311de21048818bed09521ed4031877317fe182492e4013800a004c6a487b7193626743b58d4507e606e46a0909f1a75004e00280ab0126)))) (q (q (ReplayFast.packedGroup 6 0x7c1919111027a10743b08479072e5404128801b10aa18dc41e832713160d441944075a93a007c191813b0b1a0ac200fc8cb02721d840c894f311ea1f4c00f8f8b21fe04ec17e835d0561007e00f8397119604e420e8761032253cc47d885b00ea23bc42080ed01720c9404d813b22060bf421a82b10ed6003c2ff817f212e087c31381cf0449026e465813903220014192822d0ec253cc47a883f11de03b420e847903320ca4228884b070a0e1c04d82fc8333002c00f4075827204f4009878d1f160c9200fc8cb027210743b08479072e0cac00f8075027a0ca4330912507ce23d447c844d107e1f541d2864912fe09e406e94e3028103b6465811103320ca44658139072e03b419281911bad06664658205027101d60a3801f00e9064632c82b0821b3d4404740c1aaca0ad2057c09d011f232c18d808f04e20094052c4952bc2020a047c26703220cac465831b092602940fd808f08e2009489080250636554c1f3913504921d5c0bf80c0814b0c844658267018d023e465831b032211c4012924d035e0294047814e814b0644465832d1f1604343ba8025015d023e3468082811b0294009407980f2066c0d1808d06f2025a046c1a3013a06441b98363027901e60d18423058e0a1c0f68397033202340c8808f073201e2046c39703460b1c6eb8379136612040464199872e0b1c200417d84d209920bdc47308fa07a20bcc179046e11c40cd417988da11dc0d1417584e608dc0d195af00f9047e1128103023d05ae1bc816a82e717e40ef40af815e020a06dc09d022502be3af85ff2875016621780588063036c7308031015e00b20b6c16d0842107c0ee416d839210a411f415b831a01f20acc6f929010556385839282a747dc343411d881e106c17740fd91963e2c01b80fd29de0d943b5844102a652aca7c811d00e5054e3178047212d01ce1918073056105461148377046d05361bb81408297061c032407186e201c207ecf8b2b4e457c465877301fa027401b814f08e64f9c041411da0ee0d5c84e4113846e068c172829300f904461ad831b06560dcc0b540fdab4e0c6ca4e82e51f1609b404e8237079e01f2079c36d035903b60848f8b0165039e32182e281b34d241e286d511450356842908d0aca3c92064d333156d0316026827a81870d3c09c849b04e5011647788f921e21f547ad80450c9101aea30806b00a102562438198810b0214318809481830a441a483ea817f1eec8cb40b592ea0b72056ccc109b902ae3af8659153902669f383df11c1025e04b8b99095e09fc0d24097834a1edc04b408982ba022204bc8cb177e0234585824f034a02640568bc70156025c53c4099813202b60d2808d16160296310868881332f1c0468b0b034a025c53c8689178a16ac2fc899d1782232c5df901302222ef42178fe9084a2eb4ad580b91d86145429690050362409204bc8cb177e0694a368592811b02344658bbe811b125421395e11789021e31293e480ff063415840799ee23abc94393ea80eb04f404e8e8f0ec208a2039c2fd079e08a2038c375038501b62ff82b680cf18a41b5806186ca0f0a02ec425006e009488584a508060174aae80b70026075c1f08181037a0e2c1b1866f1e72070c0cb826b21e2096c12c811b035e4ffc989845908ce548c8cd405d806e00941c08079016e079a01bc025003a0144136841d047e01ac00e802506a6032401b85d1064500de1a98025003a09b42018051083a08fc100803706de0cca01bc10503e5009600e802500c209b2012c067080600dc02e8425071202dc01280c680bb019c01b80c503ce02dc1bb805c806f019c87f8067006e007c0d1823701aa0c6c201827300da044c3c180d900fa0abc000950302721e44403849b023a405c878863904b501b601b801f034608dc147820300f9019e1af803706be104404e832c80c3053c20e809d047d017620e8228804b0e2c243814b050a12d472b872d1f2e1d5c01240598716001c0ce848902423e5c0bc81d318f20ff410f86231a0900de04e831a803b109c2108237013a00dc21381ed0192108411b838b08060174151817306a608cc254915f011a1e0402c801d00c20b84132406183d21f3c0d1405d83da0324a77842703da03241a984a9051e1ed43b9806111de017407981e880c309cc0db866f1122505403e405daa3a01f202cc38b14461c3c14682c5060d01061c582af1bce151caae80c306ce0104a9140438e220c2a01bc427063500ce2448fb2804b06740bf809d0106064418c812b0cb64adc23f888f111a203c47a82410f52037438d94e6802f1cd43f089e88017009400581610166016400b80bf02ce01d402e826e802f00cc2438161018201640058025002e01c40f1816702d204d409780fd0086065c8f1821f077a07148bc94c700c200dc16582d9086e14248e98ed30a42054a030c263020e0dcc0ac4033890e058406080590016009400b807103c6051c0f68507212602941268275026a065c0a8801900ba0e340448669043e0f041de817902f607148fa833d264200dca63854b059610dc189887f119e00cc00086eb0e6e1cc41ab87151f99016605d80b90142078c0128e7b001602cc0768487002e02b48f183c12a46032c31391ff0446141438981c50a2e0a9413182eb009a0b72005c01703c601641d68061015a032c09185af0016) (q (ReplayFast.packedGroup 6 0x40412b841d0ec201ac02881f71c7a09140a0864d05b605fc1b9800f279e05dc11e829480d71d8420e810108e643946eb88550c9a20f487a8283285205fc03540cd821203aca4e805105b6095c2c6829480e31254249828104ce0502035d581075100fe0a692df06fe05da01ec1eb007a51b4066403d807a00fc028403d80d607ac01e81eb00e24f92035c1eb03da051c0358137022a333a09bc1eb27ca1884672804d19cd045604b90ff184e0b24673800319c900fe21395a7184e045401f88fa822b11cc9d18ce4821b061c01140d180b204da046c09b011a317204dc049152e0aec1bb946d1871023615d8ee71852023438f8f0f18d102366148049152e0aec0469383266e2e9a046c2bb1e1e30a40248a97057604541b8824b1871012604d82bb28da30e401e90a318ba01241b98c1680932e9c0248c29011a2cbc0689111188d034615d83a10992314a046c2bb011a057c31082f4811b0aec1d58c5d01a210ec3db808c81a30aec9e9809b9852012615d803d174e0c8404d943318d1000e3378661092a08b4239939f004601242d585ff11de23e40c5810d21e207543ea8e9304b6365406880030ac21f9a011c0232745064618a8138831b0de40c8418583d207e415381f504a6025a0b5d541013d047615883730309043614c8d9c80e31884009404f80e210cc2178217009e07240d694ef03ae004c0b581851cf63d642d581c302ee0164086404f80e253bc0c68071085e087408e876b06ca434c94a804f218242d409590c8831b05c40b5830280e3232c0388045001601c402285d3031a03b40ccc1e903230db409c407183220634773837b00e255641944191813a10fa0c6c8cb080606b40dc84910071007e293801e82e3184c00f416f8a42007a0b6c51f003d05ae304801e82c7146c00f414f8a2a007a0a5c513003d04c6287801e8257142400f41278a5a007a08ec705003d041e0978106819b033455c40ada6a202b2021c0bd0085004e25880128233051c01740298d5600a2086c65704c1041e00a8126811f047404740f7803608a2076c20506520dcc0e140df86ca3f92066c37d0b610086010854f003d02fe2b381b28143028443440b5816a203c47d9101013a0d9205ac09d047207b40399134814b1254104409b8f9e30a204cc1a70ed60d940b680731efd023e1178405047d020e06a8f1f0ac63c8202ec09d0089016626a801e808b0174022805900ba0114047842d029e53bc1b58083021a009418d80ab0ee6462c088408f821a009418d808f014a09c2047c08f008a122402e838b01323e5c086829103f602d4418809b1bce031a05ac10d06360114145816a8137011402e808f0912043406680c68133053c02280830c2a05fc02e84a9021a009418d8d9d015623d43b9880129e24c4a02cc059011d017604188cb06360cb424880252bc1016e1c38495083611b416740458492232c047831b005e053c0e08082803f232c02d805d008a007c5bd40459196016c0228d6912f6098a022c05b1196098c1d080451196016c04c8c5912c2359a04cc8cb00b6240c131405d807a016c465826280b7026402e803d00b602d404d8cb30f9e50cc687409b8132026c6408425017e578468840bf813202fc02e409b8132017404d80bf8742441205ac49306de0dcc02e87b7016a02fc86f8044817f1044af08ce0816b017404d83a1008a1044af08ca28137017404d83a10089026e02e803d00b611cc3db8411191e3a6c42a871b263e1d1c17f8fe8813351b402e4093836a53a203ac42d0541017602e812b013a12c4049802f00ea0b740b886591ff5024e0498493092a041c13382888127016c02e955302e1017602e804508221244049405d8962026414484950136041c02e80928137026c1b780f6813356b404c409b801602660fe84732b4e0a2404d94ef03fa0114248840f013202d402d409983fa0114207849108e6569c1449445036a0efc42988550c6243c487a82552b2a046c38d804b0262507407b8101068a1d0404c85968137508c15240998602058a049d5e105b901d608c82dd031207f2039c073040208fc0c682b680e70e640a5819a80b701d40398bef0342016c0f687bb05f5016e0398bef0342016c5ee944d1629016e03a8bfd00b62c542c68bfa80b711e402d8ba300ea2ff487f804517f64e8c9c9835c80b7068402d807317de0684127807517fa024c02287bb01bd024e0398bef03421eec049958f17b9024e0398bef03421eec7cf40758342024c5fd8621162a17e403a8ba300e62fbc40180bf0ee6011424c81b5082e1d7c04c879a81270684039945917dd01d60d0807317de05bcacc407380ea01cc5e74075a8da0682039c07306ee2a02039c1a100b601cc0228b15084e01d4a4e8ba3092a024a03acb1517fa49bcad38ba280e712441558bfa80b7016c4818ba280b71edc1d080450d1218845fd896117f9011603a8d4b00b6313c0228b75092a46f4039405bab4e016a03ac0751aa60bac8b090a317d21f3c666405b80b6232c6a540759e1e0baa039d5e11aa9016e0398ae0808b0bac02294331aa5011602282eb28c2016c692404585d62fa432f87b700e62b843448d550c4236746ab866f008901ce175946d06ee33f200fcbef2812359a00dc3971196007c039839d027653bc00d4073803e0e5c03a80728037232c09c834105fa) (ReplayFast.packedGroup 6 0x3e9c2289399002d027e23c8025007e019c038843f013a00bc1af836504e601f4172822d09320e1c04f83a702fe3d641329475020207a4720845111e1027e23c941a813b00a403f80f9022501fe1af823700ca0d3caf0407186be01c2035c2471eb2116c8738195025a0262033c35f066e09b415b804581ea578201fc3650ed600740f684cc804b00fca4e95a700ba0094033807e807f232cad3802500fe017407e806b088218a41b5836527e10096ad3805d008a232c08c80290026009406d803b06ca076c01f409984520dbc12f4097833206b2040c0a7215d01d63b085c280b702f43e5404182ce010403a808102b2141200fc05b003e3ac40b68eb8803f049c7f7816f003d025604a812b029e3b9204aceeb02de429a03ac075217a3bc409890ac812316ac02c875f0585023e8468ed902de421203ac075214a053c771407582de01d2041c1631d6901de06a80bf0105016e00f8eb4809b3fdc809812b200901069a8905f02d100e62448de5231251da01ac07d00b20992013c4a5026a435ca5082b925d2043a009c041006a00e400594ef0026013418a8026809b00d401c804129de004c21784a90f6a1e043bd800b009a03b405c805b29f604a403b809f22b6437434b8505022e0892042c7cf03c101e60a0836f001d000e3e78003054d01de3878e9080b755040b581551d210136217838b026a3ce4a3883e101c611641794039807200d2020c0350072010401a94ef0165010602080350592060a020c0350082002c0134041805200d409c8265085e12a400587b503d20c440c680e9035a09e405080b928ea56ac18280d323f60cea01ac04d04ce010401a804d0052016c03b827700f2557414e40798406023203bc0370f1a125442990f12aba04843e18f990722014202dc03704da09cc11b805b2aba0a3a02dc60b036e51940424041806a01042228098808317440264035806e013402e82672aba5004020805b006a09b2020c42d063a0abc705942f057a010202dc07700b606f493781d680ef00a423f807680b70de40fa926f054d013601b804d0052198403c805b011e0cdc6eb823e811f01e4014804d00b6001433094ef076609dc937823a80b7198413994ef00b501e6ad48029008a02d403f405b84da04e411b8aa3051d01360268079011e016c19484932bc2078202dc02900fe0dbc02d408f80f20014014804d00ba53bc047832506de07d2047c47f09662154404885321e23a6c6ca80dd02ca046c1978f99054d01e6014826d281201f2026c029009a09b423f94ef00ef0a3c086807c809b00a4026832300b75024158404d80521984249848709523a6c3fa871b01ba0d1c2d9831700ed00a604895a7009a025c048800b0402023c14388cb03460bdc2078473288a42041df8855052e18c4a00807921ea076c09e81810f4e1d5c02d871b03360be401481550e81023e048804d012e002c04e80b7050e0804a778091009a025c46581a3052e023c3e1819b1026222c0c9803b012902de02680970122002c465809d040201e40c0409dab520246465804503460304063828701220bdc022809d0336232c0d1815710ae1f4c05b40c7919641a402281a3028603061bb813c8123024409e84ad1196068c022809d0336013404b918b0ee60f6c14f91408123232c0d183770089009e0508091004e04a41134091832e02440e28149019605a2048c42f0716087c04880b908aa0fd2026c04d05ee232c0d180c1027a55741338297050e031c9378200818f031c0cd804d05ee0174060813d2aba060a063c04d05ee232c0d1846f018204f4aae8297083a099c1439081011e080401cc03900890306465836f034502de8c5955d0ee60a5caad8192811f0e5c46581a3052e004c49b8200809b232c0d1804d040247c40c9404d9196068c0478297009a064a047c08f1196068c20885f9032602ac1b78773231604f2047c8cb034610440478045018e02dc06080b9087651d4ad5819b01fe034c215822102fe00eca0340c1919603040d140b79196068c05b8287033e03840cd837908760602063c8cb0346023c022815f01830de40c040b79196068c13380e4811f232c1be81a280d7023c035826c80e71dac03981a71f01029e7798131217d028e028837306de07741998105044a139203fc4af119609fc8af803704da03f43b982351c0a0ada007c00f04c901ae04782e5081208da01cc14700ba00e408c815100d601fc0ad81a280ff01ac0a3805d023200e40a8837700fe04f2035c039028e01740a8806b06ee03da035c14700ba046427881a28073051c02e8119014600e406d807d046e080c19840398146051c012806b00ba00e405b834f06ca0f9a01cc37f028e009403581bd092a00e2051c147004a01ac02e81190346064c1788286800f001c090401fa012007c7f540759dd204ac77840718ed6037a035c90304ce01ac7738147022202740a880a702f2009400d83770346129c1158ee70b9643fc92694f905ca06bc3b08387092e1dd41ee800110864924900958a80d7099c0a388cb018d00fe06082ee801f003c17684110922578416d400d8916003471e81010c9a0afa007c03d00e2003c0cf803f2aa6095a01fc03d001e067c01f806b028100fe01f9401008901ae1b9807502ed003e01f8045001e373c051814106e605da007c03f008a033414080710916))) (q (ReplayFast.packedGroup 6 0x3cae2832880574a540ae8596804f001401380288043002c001801b231603b200ec00b0006462c00d80ed00061eb439d871b004a0034465800b00121ed4254845508ba006c8c58005003a00a474d8f011306100c01b817f01ba02e448e830f03b20c2a00ec01d017a008493b80a9020600cc32181070252015c07740218e5e035c146802e803b005c0bd862701ce00e4298872f00420a341cd808b01720f14201800f004605fc052400380160024006802b003a000c1188489006200b43a040319dfa1c441b081a900620f1caa04003803a002c465800d002623a49248003062a08340d44003801600344658013249223a400e802b0f6600d420180370172000c39d872f0616363c93b4003803a002c00488cb006a00dc006801302161a5c20180290036009400b81470e821c4490c8627007601e40018084807749dc0448586806b00a4005801b004a00344658013069e009e01d88ff0309007600d88cb004a0074009834f0696174caf0811c803b00743a086cd00563bf4005800911960034118848906c2118c16b802711d2174c0348442804f002c004801b004e03b200ec00b0012006c465800d004a1c6c02f801d091200b60168145004e1c5c018c31f231e473a016c8e924921cbc2a892cd0cce033a00ec02900260d3c00e402b8016006c0068461091e12a43d588e924921d143a1872f0dee1c6c93b8551259a00ac0d886670e2200a400ec34b1d35006e465800d051e01f40128273001605ec004801d003609b401b802d05ca12a419a87b4805b0034147807d004a2584139401d919600a4009939f06b20b9200dc125221a0b941e492e88013002c0068025005a3d440bd8031003a060c054800900fa0a3c0f4809704ca19642ff94750e3e024407d805b2a7e40e2004c76b06ca00d400d81f503c2097c01e822d0cde19642d585ff083a0024847401b81320dbc00d4035854e0dbc09d4031801600b47a8817b001a00941b2876b006e18a40078023006209cc03e828f046e06dc0c48fab03fe3e02018c031009249bc181403185e2070413b4023846a0adc028829b004500b6006802d006a1ee49ca8030806b0094009809c805b0034016803186ca18a40078072805b00340169555016500b64658013087d00760168365001600343b5801d02d2040c02084350e2205a40c1874101ae2334017c0b1061100b6005800d1ea2060c0768096803b02ec05c804e80173b9c005400f86d601b40e5400b801600dc0068629004a003c0f283831f1a50046f5836b0186028c0084017811a09cc062829c801f002c0068629001e12a4465801300c6439c03787b31bd604040568569067d003e258801302020c8400681610c52018c873806f015a011c2b4800e80235784158400da9de009400688cb002200a4016802f002e00740f0836f0561005e02e8017064200c438d872d001e1974aca80052bb500c608085b309120112017c02d001a232c008802900ba1224012827300fa04e432c875f005e09b401f81010b6600d4317803110221c6c022c34709b20c5c09f87b4806b003402e803f002200a408085b3119601f40168139005e09b430a875f0cb200941398017006a00c4408871b07f60d14022803322ae0eec84b404588d2099201ac00d002200a408085b3119601f43af801709ca02b401a90b521060ed48ad82b308be1ed201fc8cb00fa00340088029005a04e4017826d0c2a0094139849b0ebe08b402e817b03d20c44022803f00b223bc4258385026600e413280350e3e42d429890b280b34e8c03e403f82f600fa022c8cb02f600340088029005a04e4017826d00fa0094139862f007f00c4a938812806304e424d94ef0b46024c172402f80ba37640f881e9087603ca016c00d11960044014805d002e50048c5817b0ee600b403e81e90cb21d7c9f3835502e609b2016c8cb001a0174a00817b2aba00440148017004a0d3c259885521ea00740f0941d062a0b6a00ec34f00ba578400bc40303e200da008c8cb004a08e423f8013002e0044016801d005e0d3c4ba402f87960b92016c017119608e4009800d004a00440168037008a09b2008c27300220e3c1a783e6805b08e4057800b005a08e400982e503f21f3c1b782ed062a0bf2016c499055608e405794830016048c00981e9273e23e43ea8d9502fa0c5493b92cd032204a48b1836d005a567c0d64017801a232c11c80af0026198423f8025009201f415a8495082251143fa8e9b10a6215406e90f11012005c15b800b2116078200bc07d009212540da947d04a900463af808c801b232ca77803f06ca00941af806700e210fc04e802f023e003411b80651b3a05c447a80ab00d622343b982572316016404c821302020042006c025007e019c038843f013a00bc1af8365013e005c04d82b5001a0784070836f05b60ac47ac81950061005e012803f00ce01c421f809d005e51d404f8d9d004a00fc0338071087e027401780fb01e210ac081811f26a2040432c809f08f202e408c82c706be1dac1b288f5107e02840bf818f002e08840fc803d0bf201d4ab88059113a3b8c7d388230fc61cd2050c98b05da05c40684017804a00fc0338071087e027401780fb01e210ac081811f26a2027c1a7847901720464163835f0ed60d942e5817f044217e400b80590156519403c401791ea20fc4778e6d1dc6) (q (ReplayFast.packedGroup 4 0xe001802700360054009801103da001c00292cd2302002c0184007802e00ac0038e151b22049c0178e1a802f007c0d8800f00490056007821d0022004c00a92e300f64a5429d40158022005c014804c800b003c002400b8046053c0938ffc800f002c003857b27de00b400c8015019100c67fc8083201100be2a88053259900b62bb8cc080473ae40a58eb2800f001c011805509d61a7434c83cd09a100ae0288013039900a62a0905e804f004c0044003810e000a012c30d0005008e95980028043054c001401d85f6000a00dc2e70005005e64d80028027188400140118c4a000a007c7b70005003634480028017198c0014009a7ca000a003ce470005001604a80808007009400680030242232c00280070052004c02e800901f201fa004c05d02ea0b92002c00d0006003c314805d00c1000e004800d00061eb48c587b508ba115422f84a900420014355869b0d4655042a990dd267a1d9c058812f01b21cec28280bd0086153c21d8628800b008400688cb003a1d043888627000a100c0af8036800b00740108025001a232c005800900061ed425480170036462c002817b004e00ac21d8023210200441b782a68057000c8c5800b0012006c02588cb001a00843a087110c4e1ed422e803900f212a438580b100ee00ac04786ff0e3e) (ReplayFast.packedGroup 0 0x3ca6b8003001e0014006801d0002178c01040058012003c01085390e89)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39453 : (runProg 6 (evenMask 217) (s39453,get4 s39453 0) p39453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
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
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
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
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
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
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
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
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h64 h80 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39453 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R (R Z7458 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z585,Z4430,Z585,Z585⟩,⟨Z1412,(R Z5158 u106 106),Z1412,Z1412⟩,⟨Z2246,(R Z6278 u119 119),Z2246,Z2246⟩⟩,⟨⟨(R u65 Z127 65),Z3690,(R Z7689 u104 104),(R u65 Z127 65)⟩,⟨Z907,Z4758,Z907,Z907⟩,⟨(R u93 Z1527 93),Z5330,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2482 u104 104) u111 111),(R Z6606 u104 104),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩⟩,⟨⟨Z287,Z3975,Z287,Z287⟩,⟨Z1031,(R Z4883 u106 106),Z1031,Z1031⟩,⟨(R u103 Z1808 103),(R Z5525 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2617 113),Z6918,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z460,Z4171,Z460,Z460⟩,⟨(R (R u24 Z1224 24) u56 56),Z5006,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z1970,Z5774,Z1970,Z1970⟩,⟨(R u127 Z3043 127),Z7275,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3493,(R (R Z7476 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z613 u80 80),Z4495,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1429 60),Z5210,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2275,(R (R Z6337 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z172,Z3741,(R Z7732 u64 64),Z172⟩,⟨Z941,Z4786,Z941,Z941⟩,⟨(R u93 Z1582 93),Z5373,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),Z6732,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4015,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1095,Z4922,Z1095,Z1095⟩,⟨Z1831,Z5572,Z1831,Z1831⟩,⟨(R Z2757 u56 56),(R Z6984 u104 104),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z502,Z4231,Z502,Z502⟩,⟨Z1323,Z5062,Z1323,Z1323⟩,⟨Z2048,(R Z6014 u119 119),Z2048,Z2048⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7314,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7495,(R u1 Z42 1)⟩,⟨Z696,Z4567,Z696,Z696⟩,⟨(R Z1462 u124 124),Z5236,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2315 109),Z6410,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z188,Z3799,Z7779,Z188⟩,⟨Z985,Z4813,Z985,Z985⟩,⟨(R (R Z1658 u80 80) u88 88),Z5433,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4071,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1142 u88 88),Z4946,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1859,Z5619,Z1859,Z1859⟩,⟨(R u120 (R (R (R Z2889 u88 88) u104 104) u119 119) 120),(R (R Z7075 u16 16) u80 80),(R u120 (R (R (R Z2889 u88 88) u104 104) u119 119) 120),(R u120 (R (R (R Z2889 u88 88) u104 104) u119 119) 120)⟩⟩,⟨⟨Z537,Z4318,Z537,Z537⟩,⟨Z1356,Z5092,Z1356,Z1356⟩,⟨Z2158,(R Z6086 u119 119),Z2158,Z2158⟩,⟨Z3318,(R (R Z7409 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,Z7533,(R u1 Z89 1)⟩,⟨(R Z771 u80 80),Z4735,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1491 93),Z5263,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6534,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z261,Z3858,Z261,Z261⟩,⟨(R u24 Z1002 24),Z4839,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1751,(R Z5466 u106 106),Z1751,Z1751⟩,⟨Z2575,Z6842,Z2575,Z2575⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4134,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1191,Z4973,Z1191,Z1191⟩,⟨Z1931,(R Z5688 u106 106),Z1931,Z1931⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7104,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z559,Z4374,Z559,Z559⟩,⟨Z1385,(R Z5120 u106 106),Z1385,Z1385⟩,⟨Z2217,Z6190,Z2217,Z2217⟩,⟨Z3355,(R (R Z7439 u16 16) u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3452,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z8 1)⟩,⟨(R Z591 u16 16),(R Z4443 u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1416,Z5178,Z1416,Z1416⟩,⟨(R u60 Z2250 60),(R (R Z6305 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z139,Z3707,(R Z7705 u104 104),Z139⟩,⟨Z922,Z4763,Z922,Z922⟩,⟨(R u93 Z1532 93),Z5341,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),(R Z6622 u104 104),(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z291,Z3983,Z291,Z291⟩,⟨(R Z1038 u88 88),Z4905,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1819,(R Z5535 u106 106),Z1819,Z1819⟩,⟨(R u120 Z2660 120),(R (R Z6936 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z475,Z4198,Z475,Z475⟩,⟨Z1278,Z5015,Z1278,Z1278⟩,⟨(R Z1974 u104 104),(R Z5838 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u60 Z3055 60),(R (R Z7296 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R (R Z7480 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z617 u80 80),Z4518,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1433 60),(R Z5215 u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨Z176,Z3760,(R Z7741 u104 104),Z176⟩,⟨Z959,(R Z4792 u106 106),Z959,Z959⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5385,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2514 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4030,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1106 24),Z4926,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1835,Z5592,Z1835,Z1835⟩,⟨(R u120 Z2772 120),(R Z7009 u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z509 u106 106),Z4256,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1333,Z5067,Z1333,Z1333⟩,⟨Z2083,Z6034,Z2083,Z2083⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7376 u64 64) u104 104),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,(R Z7500 u64 64),(R u65 Z62 65)⟩,⟨(R Z720 u80 80),Z4599,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1469 29),Z5241,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),Z6426,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z192,Z3813,(R Z7800 u104 104),Z192⟩,⟨(R u24 Z990 24),Z4817,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5438,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z6808,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z354,Z4079,Z354,Z354⟩,⟨Z1146,Z4954,Z1146,Z1146⟩,⟨(R Z1866 u104 104),Z5638,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2893,(R (R Z7079 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z543,Z4327,Z543,Z543⟩,⟨Z1360,Z5097,Z1360,Z1360⟩,⟨Z2162,(R (R Z6110 u16 16) u80 80),Z2162,Z2162⟩,⟨Z3323,(R (R Z7416 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3642,Z7550,(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4740,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5278 u106 106),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6550,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z267,Z3864,Z267,Z267⟩,⟨(R u24 Z1006 24),Z4844,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1761,Z5476,Z1761,Z1761⟩,⟨(R u49 Z2579 49),Z6853,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4139,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1198 u88 88) u119 119),Z4981,(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,⟨Z1943,Z5711,Z1943,Z1943⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7169 u64 64) u119 119),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z563,Z4384,Z563,Z563⟩,⟨Z1394,Z5128,Z1394,Z1394⟩,⟨Z2229,Z6206,Z2229,Z2229⟩,⟨Z3373,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3460,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u1 Z16 1)⟩,⟨Z599,Z4451,Z599,Z599⟩,⟨(R u60 Z1420 60),Z5196,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2255,(R (R Z6313 u16 16) u80 80),Z2255,Z2255⟩⟩,⟨⟨Z159,Z3716,(R Z7710 u104 104),Z159⟩,⟨Z927,Z4771,Z927,Z927⟩,⟨(R u29 Z1554 29),Z5353,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2495 49),Z6654,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z295,Z3992,Z295,Z295⟩,⟨(R u29 Z1044 29),Z4909,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1823,(R Z5544 u106 106),Z1823,Z1823⟩,⟨(R u120 Z2673 120),(R (R Z6941 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z481,Z4210,Z481,Z481⟩,⟨(R u93 Z1292 93),(R Z5036 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),(R (R Z5970 u16 16) u80 80),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119)⟩,⟨(R u60 Z3062 60),(R (R Z7304 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u119 119),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4531,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1444,Z5223,Z1444,Z1444⟩,⟨(R u45 Z2297 45),Z6366,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z180,Z3764,Z7748,Z180⟩,⟨Z968,Z4800,Z968,Z968⟩,⟨Z1606,Z5420,Z1606,Z1606⟩,⟨(R u113 Z2518 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z334,Z4054,Z334,Z334⟩,⟨Z1114,Z4931,Z1114,Z1114⟩,⟨Z1843,(R Z5601 u106 106),Z1843,Z1843⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R Z7038 u16 16) u80 80),(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z513,Z4270,Z513,Z513⟩,⟨Z1344,Z5075,Z1344,Z1344⟩,⟨(R u109 Z2128 109),Z6050,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7401 u16 16) u80 80),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,Z7516,(R u65 Z66 65)⟩,⟨Z741,(R Z4650 u106 106),Z741,Z741⟩,⟨(R u29 Z1477 29),Z5249,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R Z6446 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3820,(R (R Z7816 u64 64) u104 104),(R u1 Z207 1)⟩,⟨(R u24 Z994 24),Z4826,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5448,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6829,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z360,(R Z4095 u106 106),Z360,Z360⟩,⟨(R u24 Z1151 24),(R Z4959 u106 106),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5658,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2933 113),Z7084,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z547,Z4336,Z547,Z547⟩,⟨Z1368,Z5106,Z1368,Z1368⟩,⟨Z2198,(R Z6138 u104 104),Z2198,Z2198⟩,⟨Z3331,(R (R Z7420 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,(R Z7580 u104 104),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4745,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1503 29),(R Z5293 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z6562,Z2435,Z2435⟩⟩,⟨⟨Z275,Z3874,Z275,Z275⟩,⟨Z1017,Z4854,Z1017,Z1017⟩,⟨(R Z1787 u39 39),Z5510,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2589 49),(R Z6860 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z429,Z4147,Z429,Z429⟩,⟨(R u24 Z1204 24),Z4986,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1948,Z5720,Z1948,Z1948⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7191 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z568,(R Z4395 u106 106),Z568,Z568⟩,⟨Z1402,Z5139,Z1402,Z1402⟩,⟨(R Z2237 u111 111),(R Z6230 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3385,(R (R Z7448 u16 16) u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R (R (R Z7470 u16 16) u80 80) u119 119),(R u65 Z21 65)⟩,⟨Z606,(R Z4486 u106 106),Z606,Z606⟩,⟨Z1424,Z5202,Z1424,Z1424⟩,⟨Z2260,(R (R Z6322 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z164,Z3733,(R Z7722 u64 64),Z164⟩,⟨Z932,Z4778,Z932,Z932⟩,⟨(R u29 Z1565 29),Z5364,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),(R Z6694 u119 119),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z299,Z4006,Z299,Z299⟩,⟨(R u93 Z1082 93),(R Z4914 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,Z5553,Z1827,Z1827⟩,⟨(R (R Z2731 u119 119) u125 125),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2731 u119 119) u125 125),(R (R Z2731 u119 119) u125 125)⟩⟩,⟨⟨Z491,Z4218,Z491,Z491⟩,⟨Z1309,Z5058,Z1309,Z1309⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),Z5990,(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,⟨(R u60 Z3072 60),Z7309,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3550,Z7490,(R u1 Z38 1)⟩,⟨Z671,Z4555,Z671,Z671⟩,⟨Z1451,(R Z5228 u106 106),Z1451,Z1451⟩,⟨(R u45 Z2302 45),(R Z6386 u119 119),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z184,Z3793,(R Z7763 u119 119),Z184⟩,⟨Z979,Z4804,Z979,Z979⟩,⟨(R Z1654 u88 88),Z5425,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2523 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4063,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1131,Z4940,Z1131,Z1131⟩,⟨Z1852,(R Z5610 u106 106),Z1852,Z1852⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R Z7069 u16 16) u80 80),(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z522,(R Z4286 u106 106),Z522,Z522⟩,⟨Z1350,Z5088,Z1350,Z1350⟩,⟨Z2151,(R Z6070 u104 104),Z2151,Z2151⟩,⟨(R u127 (R u120 Z3299 120) 127),(R (R Z7405 u16 16) u80 80),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,Z7525,(R u65 Z70 65)⟩,⟨(R Z747 u16 16),Z4674,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),Z5258,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6505,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z233 65),Z3825,(R Z7843 u119 119),(R u65 Z233 65)⟩,⟨Z998,(R Z4831 u106 106),Z998,Z998⟩,⟨Z1734,(R Z5457 u106 106),Z1734,Z1734⟩,⟨(R u113 Z2556 113),Z6834,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4122,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1158 24),Z4967,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5667,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7091 u119 119),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z554,Z4347,Z554,Z554⟩,⟨Z1381,Z5115,Z1381,Z1381⟩,⟨Z2211,Z6170,Z2211,Z2211⟩,⟨Z3341,(R (R Z7435 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R (R Z7608 u104 104) u119 119),(R u65 Z117 65)⟩,⟨Z883,Z4753,Z883,Z883⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5318,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6582,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z282,Z3878,Z282,Z282⟩,⟨Z1024,Z4863,Z1024,Z1024⟩,⟨(R u103 Z1796 103),Z5516,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),Z6871,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4163 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1212 24),Z4997,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1960,(R Z5754 u106 106),Z1960,Z1960⟩,⟨(R u127 Z3037 127),(R (R Z7199 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z575,Z4422,Z575,Z575⟩,⟨Z1408,Z5148,Z1408,Z1408⟩,⟨Z2242,Z6254,Z2242,Z2242⟩,⟨Z3422,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R (R Z7459 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z586 u16 16),Z4434,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1413,Z5159,Z1413,Z1413⟩,⟨Z2247,Z6282,Z2247,Z2247⟩⟩,⟨⟨(R u65 Z128 65),Z3691,Z7690,(R u65 Z128 65)⟩,⟨Z908,Z4759,Z908,Z908⟩,⟨(R u93 Z1528 93),(R Z5333 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R Z6610 u104 104),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z288,Z3978,Z288,Z288⟩,⟨Z1035,(R Z4884 u106 106),Z1035,Z1035⟩,⟨(R u103 Z1809 103),Z5527,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2628,(R (R Z6932 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z470,Z4172,Z470,Z470⟩,⟨(R (R u24 Z1226 24) u56 56),Z5007,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R Z1971 u104 104),(R Z5796 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z3044 127),(R Z7291 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,(R (R Z7477 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z614 u80 80),Z4496,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1430,Z5211,Z1430,Z1430⟩,⟨Z2277,(R (R Z6338 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z173,Z3756,(R Z7733 u104 104),Z173⟩,⟨Z953,Z4787,Z953,Z953⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5375 u106 106),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2511 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4016,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1096 24),Z4923,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1832,Z5587,Z1832,Z1832⟩,⟨(R u120 Z2763 120),Z6985,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z506,Z4234,Z506,Z506⟩,⟨Z1327,Z5063,Z1327,Z1327⟩,⟨(R (R Z2051 u39 39) u56 56),Z6018,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7316 u119 119),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,(R Z7497 u119 119),(R u1 Z43 1)⟩,⟨Z714,(R Z4594 u106 106),Z714,Z714⟩,⟨(R Z1464 u124 124),Z5237,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2317 109),Z6414,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z189,Z3800,(R Z7781 u64 64),Z189⟩,⟨Z986,Z4814,Z986,Z986⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5434,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4074,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1143 u88 88),Z4947,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1860,Z5620,Z1860,Z1860⟩,⟨(R u120 (R (R (R Z2890 u88 88) u104 104) u119 119) 120),(R (R Z7076 u16 16) u80 80),(R u120 (R (R (R Z2890 u88 88) u104 104) u119 119) 120),(R u120 (R (R (R Z2890 u88 88) u104 104) u119 119) 120)⟩⟩,⟨⟨Z539,Z4319,Z539,Z539⟩,⟨Z1357,Z5093,Z1357,Z1357⟩,⟨Z2159,Z6090,Z2159,Z2159⟩,⟨Z3319,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,Z7537,(R u1 Z90 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4737,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1493 93),(R Z5270 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R Z6538 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z262,Z3859,Z262,Z262⟩,⟨Z1003,Z4840,Z1003,Z1003⟩,⟨Z1754,Z5468,Z1754,Z1754⟩,⟨(R u49 Z2576 49),Z6845,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4135,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1195 u88 88),Z4974,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1936,Z5693,Z1936,Z1936⟩,⟨(R u60 Z2962 60),(R Z7106 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z560,Z4378,Z560,Z560⟩,⟨Z1388,Z5121,Z1388,Z1388⟩,⟨Z2223,Z6194,Z2223,Z2223⟩,⟨Z3357,(R (R (R Z7440 u16 16) u80 80) u119 119),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3454,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z9 1)⟩,⟨Z593,Z4446,Z593,Z593⟩,⟨(R u60 Z1417 60),Z5193,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2252 60),(R (R Z6306 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z141,Z3708,(R Z7706 u104 104),Z141⟩,⟨Z923,Z4768,Z923,Z923⟩,⟨(R u93 Z1534 93),Z5342,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z292,Z3986,Z292,Z292⟩,⟨(R Z1040 u88 88),Z4906,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1820,Z5536,Z1820,Z1820⟩,⟨(R u120 Z2661 120),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z477,Z4202,Z477,Z477⟩,⟨(R u93 Z1281 93),Z5016,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z5954,Z1975,Z1975⟩,⟨(R u60 Z3056 60),(R (R Z7298 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,(R (R Z7481 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4519,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1440,Z5216,Z1440,Z1440⟩,⟨(R (R Z2292 u106 106) u124 124),Z6350,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨Z177,Z3761,(R Z7742 u104 104),Z177⟩,⟨Z960,Z4793,Z960,Z960⟩,⟨(R u93 Z1593 93),(R Z5398 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z331,Z4031,Z331,Z331⟩,⟨(R u24 Z1107 24),Z4927,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1836,Z5593,Z1836,Z1836⟩,⟨(R u120 Z2773 120),(R (R Z7015 u64 64) u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z510 u106 106),Z4258,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1335,Z5068,Z1335,Z1335⟩,⟨(R u45 Z2084 45),Z6038,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z3244 127),Z7380,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z7512,(R u65 Z63 65)⟩,⟨(R Z721 u80 80),Z4602,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1471 29),Z5242,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6430,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z193,Z3816,(R Z7801 u104 104),Z193⟩,⟨Z991,(R Z4819 u106 106),Z991,Z991⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5443,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z6809,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4083,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1147 u88 88),Z4955,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1867 u104 104),Z5653,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2921 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z544,Z4328,Z544,Z544⟩,⟨Z1362,Z5102,Z1362,Z1362⟩,⟨Z2189,Z6114,Z2189,Z2189⟩,⟨Z3325,(R (R Z7417 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,Z7558,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4741,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1500,Z5279,Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R Z6554 u119 119),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z268,Z3866,Z268,Z268⟩,⟨(R u24 Z1007 24),Z4850,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1762 u106 106),(R Z5489 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2586 49),(R Z6855 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,⟨(R (R Z1199 u88 88) u119 119),Z4982,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨Z1945,Z5712,Z1945,Z1945⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7173 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z564,Z4386,Z564,Z564⟩,⟨Z1395,Z5129,Z1395,Z1395⟩,⟨Z2230,Z6210,Z2230,Z2230⟩,⟨Z3375,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u1 Z18 1)⟩,⟨Z600,Z4470,Z600,Z600⟩,⟨Z1421,Z5197,Z1421,Z1421⟩,⟨(R u60 Z2256 60),(R (R Z6314 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z160,Z3718,(R (R Z7711 u64 64) u104 104),Z160⟩,⟨Z929,Z4772,Z929,Z929⟩,⟨(R u29 Z1555 29),Z5354,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),(R Z6658 u119 119),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z296,Z3994,Z296,Z296⟩,⟨(R u93 Z1070 93),Z4910,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,Z5545,Z1824,Z1824⟩,⟨(R Z2678 u124 124),(R (R (R Z6942 u16 16) u80 80) u119 119),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z483,Z4211,Z483,Z483⟩,⟨(R u93 Z1293 93),(R Z5037 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z5974,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u60 Z3066 60),(R (R Z7305 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨Z35,Z3545,(R (R Z7486 u16 16) u80 80),Z35⟩,⟨(R u109 (R u93 Z660 93) 109),Z4534,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1445,Z5224,Z1445,Z1445⟩,⟨(R u45 Z2298 45),Z6374,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z181,Z3765,Z7749,Z181⟩,⟨Z969,Z4801,Z969,Z969⟩,⟨(R (R Z1629 u16 16) u64 64),Z5421,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4055,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1120,Z4932,Z1120,Z1120⟩,⟨Z1846,Z5602,Z1846,Z1846⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7053 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z516,Z4274,Z516,Z516⟩,⟨Z1347,Z5077,Z1347,Z1347⟩,⟨(R Z2133 u106 106),Z6058,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127),(R (R Z7402 u16 16) u80 80),(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127),(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,Z7520,(R u65 Z67 65)⟩,⟨Z742,(R Z4651 u106 106),Z742,Z742⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5251 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6494,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z3821,Z7820,(R u65 Z221 65)⟩,⟨(R u24 Z995 24),Z4827,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1712,Z5449,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6830,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u24 Z363 24),Z4099,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1152 24),Z4960,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z1905 109),Z5663,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2934 113),Z7085,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z548,(R Z4342 u106 106),Z548,Z548⟩,⟨Z1369,(R Z5108 u106 106),Z1369,Z1369⟩,⟨Z2199,Z6150,Z2199,Z2199⟩,⟨Z3333,(R (R Z7421 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,Z7581,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4746,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5298,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2440,(R Z6566 u64 64),Z2440,Z2440⟩⟩,⟨⟨Z276,Z3875,Z276,Z276⟩,⟨Z1018,Z4859,Z1018,Z1018⟩,⟨(R Z1788 u39 39),Z5512,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1206 24),Z4991,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1949,(R Z5732 u106 106),Z1949,Z1949⟩,⟨Z2999,(R (R Z7192 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z569,Z4398,Z569,Z569⟩,⟨Z1404,(R Z5141 u106 106),Z1404,Z1404⟩,⟨(R Z2238 u111 111),(R (R Z6234 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3408,(R (R Z7450 u16 16) u80 80),Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R (R Z7471 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z607,(R Z4487 u106 106),Z607,Z607⟩,⟨Z1425,Z5203,Z1425,Z1425⟩,⟨(R u60 Z2261 60),(R (R Z6326 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z165,Z3735,Z7724,Z165⟩,⟨Z933,Z4779,Z933,Z933⟩,⟨(R u29 Z1567 29),(R Z5366 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z4007,Z300,Z300⟩,⟨(R u93 Z1083 93),Z4915,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z5554,Z1828,Z1828⟩,⟨Z2734,(R Z6951 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z496,Z4219,Z496,Z496⟩,⟨Z1310,Z5059,Z1310,Z1310⟩,⟨Z2041,(R Z5998 u104 104),Z2041,Z2041⟩,⟨(R (R u60 Z3075 60) u64 64),Z7310,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3560,Z7491,(R u1 Z39 1)⟩,⟨(R Z693 u16 16),Z4556,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1453,Z5229,Z1453,Z1453⟩,⟨(R u45 Z2303 45),Z6390,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z185,Z3794,(R Z7767 u64 64),Z185⟩,⟨Z980,(R Z4806 u106 106),Z980,Z980⟩,⟨(R Z1655 u80 80),Z5426,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4066,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1139,Z4941,Z1139,Z1139⟩,⟨Z1853,Z5611,Z1853,Z1853⟩,⟨(R u120 Z2877 120),(R (R Z7071 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z531,Z4290,Z531,Z531⟩,⟨Z1353,Z5089,Z1353,Z1353⟩,⟨Z2152,Z6074,Z2152,Z2152⟩,⟨(R u127 Z3300 127),(R (R Z7406 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,Z7528,(R u65 Z71 65)⟩,⟨(R Z748 u16 16),Z4675,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1487 93),Z5259,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),Z6506,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z244,Z3830,(R Z7852 u64 64),Z244⟩,⟨Z999,Z4832,Z999,Z999⟩,⟨Z1735,Z5458,Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z6839,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4123,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1161,Z4968,Z1161,Z1161⟩,⟨Z1924,(R Z5673 u106 106),Z1924,Z1924⟩,⟨(R u62 Z2952 62),Z7092,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z555,Z4350,Z555,Z555⟩,⟨Z1382,Z5116,Z1382,Z1382⟩,⟨Z2212,(R (R Z6174 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3351,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,Z7624,(R u65 Z118 65)⟩,⟨Z894,Z4754,Z894,Z894⟩,⟨(R u29 Z1508 29),Z5321,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6586 u119 119),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z284,Z3879,Z284,Z284⟩,⟨Z1025,(R Z4869 u106 106),Z1025,Z1025⟩,⟨(R u103 Z1797 103),Z5521,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2605 113),Z6875,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4166,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1213 24),Z5002,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1967,Z5756,Z1967,Z1967⟩,⟨(R u127 Z3038 127),(R (R Z7200 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z579,Z4423,Z579,Z579⟩,⟨Z1409,(R Z5150 u106 106),Z1409,Z1409⟩,⟨Z2243,Z6258,Z2243,Z2243⟩,⟨Z3427,(R (R Z7454 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3439,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z6 1)⟩,⟨(R Z588 u16 16),Z4435,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1414,Z5160,Z1414,Z1414⟩,⟨(R u60 Z2248 60),(R (R Z6294 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u65 Z129 65),Z3694,Z7692,(R u65 Z129 65)⟩,⟨Z920,(R Z4761 u106 106),Z920,Z920⟩,⟨(R u93 Z1529 93),Z5334,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z6614 u104 104) u119 119),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z289,Z3979,Z289,Z289⟩,⟨(R Z1036 u88 88),Z4889,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1815,Z5532,Z1815,Z1815⟩,⟨(R u60 Z2648 60),(R (R Z6933 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z471,Z4194,Z471,Z471⟩,⟨Z1254,Z5012,Z1254,Z1254⟩,⟨(R Z1972 u104 104),(R Z5797 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z3049 u124 124),(R (R Z7293 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3496,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z615,Z4514,Z615,Z615⟩,⟨(R u60 Z1431 60),Z5212,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2286,(R (R Z6341 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨Z174,Z3758,Z7738,Z174⟩,⟨Z954,Z4788,Z954,Z954⟩,⟨(R u93 Z1590 93),Z5376,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z6737,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z328,(R Z4023 u106 106),Z328,Z328⟩,⟨(R u24 Z1099 24),Z4924,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1833,Z5588,Z1833,Z1833⟩,⟨(R u120 Z2764 120),Z6987,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z507 u106 106),Z4235,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1329,Z5064,Z1329,Z1329⟩,⟨(R (R Z2053 u39 39) u56 56),Z6022,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7352 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,Z7498,(R u1 Z44 1)⟩,⟨(R Z718 u80 80),(R Z4595 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1465 u124 124),Z5238,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2322 109),(R Z6418 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z190,Z3810,(R Z7797 u104 104),Z190⟩,⟨Z988,Z4815,Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z6803,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z347,Z4075,Z347,Z347⟩,⟨(R Z1144 u88 88),Z4952,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1864,(R Z5632 u106 106),Z1864,Z1864⟩,⟨(R u120 (R (R (R Z2891 u88 88) u104 104) u119 119) 120),(R (R Z7077 u16 16) u80 80),(R u120 (R (R (R Z2891 u88 88) u104 104) u119 119) 120),(R u120 (R (R (R Z2891 u88 88) u104 104) u119 119) 120)⟩⟩,⟨⟨Z541,Z4322,Z541,Z541⟩,⟨Z1358,(R Z5095 u106 106),Z1358,Z1358⟩,⟨Z2160,Z6094,Z2160,Z2160⟩,⟨Z3320,(R (R Z7412 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,Z7546,(R u1 Z91 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4738,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1494 93),Z5271,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z6542,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z263,Z3860,Z263,Z263⟩,⟨Z1004,(R Z4842 u106 106),Z1004,Z1004⟩,⟨(R Z1759 u106 106),(R Z5474 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2577 49),(R Z6847 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4136,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1196 u88 88) u119 119),Z4979,(R (R Z1196 u88 88) u119 119),(R (R Z1196 u88 88) u119 119)⟩,⟨Z1937,Z5708,Z1937,Z1937⟩,⟨(R u62 Z2965 62),(R (R Z7148 u104 104) u119 119),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z561,Z4380,Z561,Z561⟩,⟨Z1389,Z5122,Z1389,Z1389⟩,⟨Z2224,Z6198,Z2224,Z2224⟩,⟨Z3359,(R (R Z7441 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3456,(R (R (R (R Z7464 u16 16) u80 80) u104 104) u119 119),(R u1 Z10 1)⟩,⟨Z594,Z4447,Z594,Z594⟩,⟨Z1418,Z5194,Z1418,Z1418⟩,⟨Z2253,(R (R Z6309 u16 16) u80 80),Z2253,Z2253⟩⟩,⟨⟨Z148,Z3710,(R Z7707 u104 104),Z148⟩,⟨Z924,Z4769,Z924,Z924⟩,⟨(R Z1552 u126 126),Z5347,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2491 49),(R Z6638 u119 119),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z293,Z3990,Z293,Z293⟩,⟨(R Z1041 u88 88),Z4907,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1821,Z5537,Z1821,Z1821⟩,⟨(R u120 Z2666 120),(R (R Z6939 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z478,Z4203,Z478,Z478⟩,⟨(R u93 Z1286 93),(R Z5022 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1976 u104 104),Z5958,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u60 Z3060 60),(R (R Z7300 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R (R (R Z7483 u16 16) u80 80) u119 119),(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4526 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1441,Z5217,Z1441,Z1441⟩,⟨(R Z2293 u124 124),Z6358,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z178,Z3762,(R Z7745 u104 104),Z178⟩,⟨Z962,Z4794,Z962,Z962⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5403,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2516 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z332,Z4050,Z332,Z332⟩,⟨(R u24 Z1108 24),Z4928,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1837,Z5598,Z1837,Z1837⟩,⟨(R u120 Z2776 120),Z7017,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z511 u106 106),Z4262,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1336,Z5073,Z1336,Z1336⟩,⟨(R u109 Z2121 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127),(R (R Z7398 u16 16) u80 80),(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127),(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,Z7513,(R u65 Z64 65)⟩,⟨Z722,Z4603,Z722,Z722⟩,⟨(R u29 Z1473 29),Z5247,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,(R Z6434 u119 119),Z2329,Z2329⟩⟩,⟨⟨Z194,Z3817,(R Z7805 u104 104),Z194⟩,⟨Z992,Z4820,Z992,Z992⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5444,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6810 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z357,Z4086,Z357,Z357⟩,⟨Z1148,Z4956,Z1148,Z1148⟩,⟨(R Z1869 u104 104),Z5654,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2927 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z545,Z4332,Z545,Z545⟩,⟨Z1363,Z5104,Z1363,Z1363⟩,⟨Z2191,Z6118,Z2191,Z2191⟩,⟨Z3326,(R (R Z7418 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,(R Z7565 u64 64),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4742,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1501 29),Z5280,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z6557,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z269,Z3868,Z269,Z269⟩,⟨(R u24 Z1008 24),(R Z4852 u106 106),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1763 u106 106),Z5494,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2587 49),(R Z6856 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4143,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1202 24),(R Z4984 u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1946,(R Z5718 u106 106),Z1946,Z1946⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7188 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z565,Z4388,Z565,Z565⟩,⟨Z1396,Z5133,Z1396,Z1396⟩,⟨Z2235,(R Z6218 u119 119),Z2235,Z2235⟩,⟨Z3382,(R (R Z7446 u16 16) u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R (R Z7468 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z601,Z4471,Z601,Z601⟩,⟨(R u60 Z1422 60),Z5198,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2258 60),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z162,Z3719,(R Z7714 u119 119),Z162⟩,⟨Z930,Z4773,Z930,Z930⟩,⟨(R u29 Z1556 29),Z5357,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2502 49),(R Z6674 u119 119),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z297,Z3998,Z297,Z297⟩,⟨(R u93 Z1076 93),Z4911,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z5546,Z1825,Z1825⟩,⟨(R u49 Z2682 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z486,Z4213,Z486,Z486⟩,⟨(R u93 Z1299 93),Z5042,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),Z5978,(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119)⟩,⟨(R u60 Z3067 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4535,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1447,Z5225,Z1447,Z1447⟩,⟨(R u45 Z2299 45),Z6378,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z182,Z3767,Z7751,Z182⟩,⟨Z970,Z4802,Z970,Z970⟩,⟨Z1645,Z5422,Z1645,Z1645⟩,⟨(R u113 Z2521 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4058,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1127,Z4938,Z1127,Z1127⟩,⟨Z1847,Z5603,Z1847,Z1847⟩,⟨(R (R Z2810 u39 39) u56 56),Z7054,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z518,Z4278,Z518,Z518⟩,⟨Z1348,Z5078,Z1348,Z1348⟩,⟨Z2138,Z6062,Z2138,Z2138⟩,⟨(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127),(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,Z7522,(R u65 Z68 65)⟩,⟨(R Z745 u16 16),(R Z4654 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1484 93),Z5252,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z6498,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R Z7841 u64 64),(R u65 Z226 65)⟩,⟨(R u24 Z996 24),Z4828,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1723,Z5454,Z1723,Z1723⟩,⟨(R u113 Z2554 113),(R Z6831 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4102,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1154 24),Z4961,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1906 109),(R Z5665 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2942 u125 125),Z7086,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z550,(R Z4343 u106 106),Z550,Z550⟩,⟨Z1370,Z5109,Z1370,Z1370⟩,⟨Z2209,(R Z6154 u119 119),Z2209,Z2209⟩,⟨Z3337,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,Z7582,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4751,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),Z5313,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2446,(R Z6570 u104 104),Z2446,Z2446⟩⟩,⟨⟨Z277,Z3876,Z277,Z277⟩,⟨Z1019,(R Z4861 u106 106),Z1019,Z1019⟩,⟨Z1789,(R Z5514 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z6863,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4154,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1207 24),Z4992,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1950,(R Z5733 u106 106),Z1950,Z1950⟩,⟨(R u60 Z3009 60),(R (R Z7195 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z573,Z4402,Z573,Z573⟩,⟨Z1406,Z5142,Z1406,Z1406⟩,⟨(R Z2240 u111 111),Z6238,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3417,(R (R Z7451 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R (R Z7472 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z611,Z4491,Z611,Z611⟩,⟨(R u60 Z1426 60),Z5208,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2262 60),(R (R Z6330 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z166,Z3737,(R Z7727 u119 119),Z166⟩,⟨Z934,Z4784,Z934,Z934⟩,⟨(R u93 Z1580 93),Z5367,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6724,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z308,Z4008,Z308,Z308⟩,⟨(R u93 Z1088 93),Z4916,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1829,(R Z5566 u106 106),Z1829,Z1829⟩,⟨(R u62 Z2742 62),Z6956,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z497,(R Z4226 u106 106),Z497,Z497⟩,⟨Z1321,Z5060,Z1321,Z1321⟩,⟨Z2043,Z6006,Z2043,Z2043⟩,⟨(R (R u60 Z3077 60) u64 64),Z7311,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,Z7492,(R u1 Z40 1)⟩,⟨(R Z694 u16 16),(R Z4562 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1456,Z5230,Z1456,Z1456⟩,⟨(R (R u45 Z2312 45) u61 61),Z6394,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z186,Z3795,(R Z7773 u104 104),Z186⟩,⟨Z983,Z4807,Z983,Z983⟩,⟨(R (R Z1656 u80 80) u88 88),Z5431,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),(R (R (R Z6789 u16 16) u80 80) u119 119),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z343,Z4067,Z343,Z343⟩,⟨Z1140,Z4942,Z1140,Z1140⟩,⟨Z1854,Z5612,Z1854,Z1854⟩,⟨(R u120 (R (R Z2887 u104 104) u119 119) 120),(R (R Z7073 u16 16) u80 80),(R u120 (R (R Z2887 u104 104) u119 119) 120),(R u120 (R (R Z2887 u104 104) u119 119) 120)⟩⟩,⟨⟨Z535,Z4314,Z535,Z535⟩,⟨Z1354,Z5090,Z1354,Z1354⟩,⟨Z2156,Z6078,Z2156,Z2156⟩,⟨(R u120 Z3310 120),(R (R (R Z7407 u16 16) u80 80) u119 119),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z87,Z3620,Z7529,Z87⟩,⟨Z750,Z4733,Z750,Z750⟩,⟨(R u93 Z1489 93),(R Z5261 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6518 u119 119),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R u24 Z1000 24),Z4833,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1736,Z5459,Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R Z6840 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z380,Z4126,Z380,Z380⟩,⟨Z1167,Z4970,Z1167,Z1167⟩,⟨Z1925,Z5674,Z1925,Z1925⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7093,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z556,Z4351,Z556,Z556⟩,⟨Z1383,Z5117,Z1383,Z1383⟩,⟨Z2213,Z6178,Z2213,Z2213⟩,⟨Z3352,(R (R Z7437 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3677,(R (R Z7629 u64 64) u119 119),(R u65 Z125 65)⟩,⟨Z904,Z4755,Z904,Z904⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5322,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6589,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z285,Z3881,Z285,Z285⟩,⟨Z1029,Z4870,Z1029,Z1029⟩,⟨(R u103 Z1798 103),Z5522,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2615 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,⟨(R u24 Z1215 24),Z5003,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1968,(R Z5768 u106 106),Z1968,Z1968⟩,⟨Z3041,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z580,Z4426,Z580,Z580⟩,⟨Z1410,Z5151,Z1410,Z1410⟩,⟨Z2244,(R Z6262 u104 104),Z2244,Z2244⟩,⟨Z3432,(R (R Z7455 u16 16) u80 80),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3451,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z7 1)⟩,⟨(R Z590 u16 16),(R Z4442 u106 106),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1415,(R Z5173 u106 106),Z1415,Z1415⟩,⟨Z2249,(R (R Z6298 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨(R u65 Z130 65),Z3696,Z7702,(R u65 Z130 65)⟩,⟨Z921,Z4762,Z921,Z921⟩,⟨(R u93 Z1531 93),Z5335,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R Z6618 u104 104),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z290,Z3982,Z290,Z290⟩,⟨(R Z1037 u88 88),Z4904,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1818,Z5533,Z1818,Z1818⟩,⟨(R Z2651 u56 56),(R (R Z6935 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z472,Z4195,Z472,Z472⟩,⟨(R u29 Z1255 29),(R Z5014 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1973 u104 104),Z5802,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u60 Z3054 60),(R (R Z7294 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,(R (R (R Z7479 u16 16) u80 80) u119 119),(R u65 Z28 65)⟩,⟨(R Z616 u80 80),Z4515,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1432 60),Z5213,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6342 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨Z175,Z3759,(R Z7740 u64 64),Z175⟩,⟨Z958,Z4789,Z958,Z958⟩,⟨(R u93 Z1591 93),Z5377,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),Z6746,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z329,Z4027,Z329,Z329⟩,⟨Z1102,Z4925,Z1102,Z1102⟩,⟨Z1834,(R Z5591 u106 106),Z1834,Z1834⟩,⟨Z2770,Z6994,Z2770,Z2770⟩⟩,⟨⟨(R Z508 u106 106),Z4254,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1330,(R Z5066 u106 106),Z1330,Z1330⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z6026 u64 64),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7359,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,Z7499,(R u1 Z45 1)⟩,⟨(R Z719 u80 80),(R Z4596 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1468 29),(R Z5240 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6422,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z191,Z3811,(R Z7798 u104 104),Z191⟩,⟨Z989,Z4816,Z989,Z989⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5437,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6805 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z353,Z4078,Z353,Z353⟩,⟨(R Z1145 u88 88),Z4953,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1865 u104 104),(R Z5633 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R (R Z7078 u16 16) u80 80) u119 119),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z542,Z4326,Z542,Z542⟩,⟨Z1359,Z5096,Z1359,Z1359⟩,⟨Z2161,(R Z6098 u64 64),Z2161,Z2161⟩,⟨Z3321,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R Z7548 u119 119),(R u1 Z92 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4739,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1496 93),Z5272,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2364 109),Z6546,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z265,Z3861,Z265,Z265⟩,⟨Z1005,Z4843,Z1005,Z1005⟩,⟨(R Z1760 u106 106),Z5475,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2578 49),(R Z6848 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4138,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1197 u88 88) u119 119),Z4980,(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,⟨Z1940,(R Z5710 u106 106),Z1940,Z1940⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7167 u119 119),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z562,Z4382,Z562,Z562⟩,⟨Z1391,Z5127,Z1391,Z1391⟩,⟨Z2225,(R Z6202 u104 104),Z2225,Z2225⟩,⟨Z3372,(R (R Z7442 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3458,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u1 Z11 1)⟩,⟨Z595,Z4450,Z595,Z595⟩,⟨Z1419,Z5195,Z1419,Z1419⟩,⟨(R u60 Z2254 60),(R (R Z6310 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z158,Z3715,(R Z7709 u104 104),Z158⟩,⟨Z926,Z4770,Z926,Z926⟩,⟨Z1553,Z5352,Z1553,Z1553⟩,⟨(R u49 Z2493 49),(R Z6650 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z294,Z3991,Z294,Z294⟩,⟨Z1042,Z4908,Z1042,Z1042⟩,⟨Z1822,Z5542,Z1822,Z1822⟩,⟨(R u120 Z2667 120),(R (R Z6940 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z479,Z4207,Z479,Z479⟩,⟨(R u93 Z1287 93),Z5024,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2016 103),Z5962,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z3061 60),(R (R (R Z7303 u16 16) u80 80) u119 119),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R (R (R Z7484 u16 16) u80 80) u119 119),(R u65 Z32 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4527 u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1442,Z5222,Z1442,Z1442⟩,⟨(R (R Z2294 u106 106) u124 124),Z6362,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨Z179,Z3763,(R (R Z7747 u64 64) u104 104),Z179⟩,⟨Z967,Z4799,Z967,Z967⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5418,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2517 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4051,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1111 24),(R Z4930 u106 106),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1838,Z5599,Z1838,Z1838⟩,⟨(R Z2785 u126 126),Z7028,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z512,Z4266,Z512,Z512⟩,⟨Z1342,Z5074,Z1342,Z1342⟩,⟨(R u109 Z2122 109),Z6046,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 (R (R Z3259 u119 119) u125 125) 127),(R (R Z7400 u16 16) u80 80),(R u127 (R (R Z3259 u119 119) u125 125) 127),(R u127 (R (R Z3259 u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,Z7515,(R u65 Z65 65)⟩,⟨Z724,Z4604,Z724,Z724⟩,⟨(R u29 Z1475 29),Z5248,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2330 45),Z6438,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3818,(R Z7806 u104 104),(R u1 Z195 1)⟩,⟨Z993,Z4821,Z993,Z993⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5445,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6815,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4094 u106 106),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1149 24),Z4957,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1870 u104 104),Z5657,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2928 113),Z7082,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z546,Z4334,Z546,Z546⟩,⟨Z1365,Z5105,Z1365,Z1365⟩,⟨Z2197,Z6130,Z2197,Z2197⟩,⟨Z3328,(R (R (R Z7419 u16 16) u80 80) u119 119),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3647,Z7578,(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4744 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1502 29),(R Z5292 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z6558,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z270,Z3873,Z270,Z270⟩,⟨Z1009,Z4853,Z1009,Z1009⟩,⟨Z1765,Z5509,Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R Z6857 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4146,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 Z1203 24),Z4985,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1947,Z5719,Z1947,Z1947⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7189 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z567,(R Z4393 u106 106),Z567,Z567⟩,⟨Z1401,Z5138,Z1401,Z1401⟩,⟨(R Z2236 u111 111),Z6226,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3384,(R (R Z7447 u16 16) u80 80),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R (R Z7469 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z605,Z4472,Z605,Z605⟩,⟨(R u60 Z1423 60),(R Z5201 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2259 60),(R (R Z6321 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z163,Z3724,Z7715,Z163⟩,⟨Z931,(R Z4777 u106 106),Z931,Z931⟩,⟨(R u29 Z1564 29),Z5358,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),(R Z6690 u119 119),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z298,Z3999,Z298,Z298⟩,⟨(R u93 Z1077 93),Z4912,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,(R Z5552 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2714 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z488,Z4215,Z488,Z488⟩,⟨Z1307,Z5057,Z1307,Z1307⟩,⟨(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),Z5986,(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119)⟩,⟨(R u60 Z3068 60),Z7307,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4536,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1450,Z5226,Z1450,Z1450⟩,⟨(R u45 Z2301 45),Z6382,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z183,Z3773,Z7752,Z183⟩,⟨Z971,Z4803,Z971,Z971⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5424 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2522,(R (R Z6786 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z340,Z4062,Z340,Z340⟩,⟨Z1128,Z4939,Z1128,Z1128⟩,⟨Z1848,Z5608,Z1848,Z1848⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R Z7068 u16 16) u80 80),(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z519,Z4280,Z519,Z519⟩,⟨Z1349,Z5083,Z1349,Z1349⟩,⟨Z2150,Z6066,Z2150,Z2150⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R Z7404 u16 16) u80 80),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,Z7524,(R u65 Z69 65)⟩,⟨(R Z746 u16 16),(R Z4655 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1485 93),Z5253,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R Z6502 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3824,(R Z7842 u64 64),(R u65 Z232 65)⟩,⟨Z997,Z4829,Z997,Z997⟩,⟨Z1733,Z5455,Z1733,Z1733⟩,⟨(R u113 Z2555 113),Z6832,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z366,Z4103,Z366,Z366⟩,⟨(R u24 Z1155 24),Z4966,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5666,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2946,Z7088,Z2946,Z2946⟩⟩,⟨⟨Z551,Z4346,Z551,Z551⟩,⟨Z1380,Z5110,Z1380,Z1380⟩,⟨Z2210,Z6158,Z2210,Z2210⟩,⟨Z3339,(R (R Z7434 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,Z7585,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4752,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1506 29),Z5316,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2456 u64 64),Z6578,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z281,Z3877,Z281,Z281⟩,⟨Z1023,Z4862,Z1023,Z1023⟩,⟨(R Z1791 u39 39),Z5515,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),Z6866,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4162 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1209 24),Z4993,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1956,Z5738,Z1956,Z1956⟩,⟨(R Z3025 u63 63),(R (R (R Z7198 u16 16) u80 80) u119 119),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z574,Z4403,Z574,Z574⟩,⟨Z1407,Z5143,Z1407,Z1407⟩,⟨(R Z2241 u111 111),Z6242,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3418,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨(R Z612 u80 80),Z4494,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1428 60),Z5209,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2273,(R (R (R Z6334 u16 16) u80 80) u119 119),Z2273,Z2273⟩⟩,⟨⟨Z167,Z3739,(R Z7731 u64 64),Z167⟩,⟨Z936,Z4785,Z936,Z936⟩,⟨(R u93 Z1581 93),Z5368,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),Z6729,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4014,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1091,Z4921,Z1091,Z1091⟩,⟨Z1830,(R Z5567 u106 106),Z1830,Z1830⟩,⟨(R u62 Z2754 62),Z6982,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z499,(R Z4227 u106 106),Z499,Z499⟩,⟨Z1322,Z5061,Z1322,Z1322⟩,⟨Z2045,Z6010,Z2045,Z2045⟩,⟨(R (R u60 Z3078 60) u64 64),Z7313,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,Z7494,(R u1 Z41 1)⟩,⟨(R Z695 u16 16),(R Z4563 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1461 u124 124),Z5235,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2314 109),(R Z6398 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z187,Z3797,(R (R Z7775 u64 64) u104 104),Z187⟩,⟨Z984,Z4808,Z984,Z984⟩,⟨(R (R Z1657 u80 80) u88 88),Z5432,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4070,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1141,(R Z4945 u106 106),Z1141,Z1141⟩,⟨Z1858,(R Z5618 u106 106),Z1858,Z1858⟩,⟨(R u120 (R (R Z2888 u88 88) u119 119) 120),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u120 (R (R Z2888 u88 88) u119 119) 120),(R u120 (R (R Z2888 u88 88) u119 119) 120)⟩⟩,⟨⟨Z536,Z4316,Z536,Z536⟩,⟨Z1355,Z5091,Z1355,Z1355⟩,⟨Z2157,Z6082,Z2157,Z2157⟩,⟨Z3317,(R (R Z7408 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z7532,Z88⟩,⟨Z767,Z4734,Z767,Z767⟩,⟨(R u93 Z1490 93),Z5262,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),(R Z6530 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z256,Z3855,Z256,Z256⟩,⟨(R u24 Z1001 24),Z4838,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1737,Z5464,Z1737,Z1737⟩,⟨Z2574,Z6841,Z2574,Z2574⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4130,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1186,(R Z4972 u106 106),Z1186,Z1186⟩,⟨Z1930,Z5675,Z1930,Z1930⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7099 u104 104),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z557,Z4370,Z557,Z557⟩,⟨Z1384,Z5118,Z1384,Z1384⟩,⟨Z2214,Z6182,Z2214,Z2214⟩,⟨Z3353,(R (R Z7438 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,(R Z7631 u64 64),(R u65 Z126 65)⟩,⟨Z906,Z4757,Z906,Z906⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5329,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6602 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z286,Z3974,Z286,Z286⟩,⟨Z1030,Z4871,Z1030,Z1030⟩,⟨Z1800,Z5523,Z1800,Z1800⟩,⟨(R u113 Z2616 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,Z4170,Z459,Z459⟩,⟨(R u24 Z1218 24),(R Z5005 u106 106),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1969,(R Z5769 u106 106),Z1969,Z1969⟩,⟨(R u127 Z3042 127),Z7245,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z581,Z4427,Z581,Z581⟩,⟨Z1411,Z5152,Z1411,Z1411⟩,⟨(R u60 Z2245 60),Z6270,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3433,(R (R (R Z7457 u16 16) u80 80) u119 119),Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39453 ok39453)
