import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s35375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 1062952877763674276) (lf 139646433083459) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 963869282075672628) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016382146554406048989228) (lf 138005085356148) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 109960357789828) (lf 3375485) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857885867424759972) (lf 7379517376979811090472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 1116992771199860790) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507057856721) (lf 828752500516749320) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838659603) (lf 107214061289518) (lf 5838659603) (lf 5838659603)) (node (lf 1548469) (lf 810742497369554988) (lf 1548469) (lf 1548469)) (node (lf 1827031) (lf 112156629123148) (lf 1827031) (lf 1827031)) (node (lf 136905775440055) (lf 7969669061156398088212) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 96218610196615) (lf 5235015715) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745223) (lf 819750793988456494) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 1130538755527983112) (lf 16577798375) (lf 16577798375)) (node (lf 1148555359906676926) (lf 135253889826896) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597587) (lf 3211609) (lf 1597587) (lf 1597587)) (node (lf 855780147877691534) (lf 131954482479200) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929432590) (lf 98962489589812) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127393965) (lf 1130533262130511942) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5167489029) (lf 878300894658461736) (lf 5167489029) (lf 5167489029)) (node (lf 135802102669479) (lf 7896107275837910876200) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 112155421147200) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306159669) (lf 7674728314962298044424) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1261056275651919880) (lf 878301994975412276) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 17114325167) (lf 94563235004460) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 9298276018015710412876) (lf 1892581) (lf 1892581)) (node (lf 66528440393833) (lf 1062950678135930916) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57727112241189) (lf 136347495456832) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125765) (lf 1116988373153087534) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807751488355205487820872) (lf 16845471756) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3342691) (lf 13221601413) (lf 13221601413)) (node (lf 532521) (lf 1135043458626453624) (lf 532521) (lf 532521)) (node (lf 7584096337) (lf 9298276004821570879540) (lf 7584096337) (lf 7584096337)) (node (lf 61029808201775) (lf 1130534362850115672) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 95667109314694) (lf 1144021519011135528) (lf 95667109314694) (lf 95667109314694)) (node (lf 136351858475188) (lf 1116985074618318888) (lf 136351858475188) (lf 136351858475188)) (node (lf 12691900407449987498056) (lf 1135024762163740736) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 139104933028021) (lf 134149546344456) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 122058542596238) (lf 1116991671687995444) (lf 122058542596238) (lf 122058542596238)) (node (lf 11953940559313576148996) (lf 963864884029276204) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 1144050653250650190) (lf 7315726437) (lf 7315726437)) (node (lf 136904835801273) (lf 1044949475108126800) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 128104447385737) (lf 109964249792584) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013001) (lf 963865983540903982) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835899561) (lf 1130533258775068692) (lf 136904835899561) (lf 136904835899561)) (lf 3391789))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 64324987297813) (lf 783718698434543656) (lf 64324987297813) (lf 64324987297813)) (node (lf 14161584277) (lf 918834384776822838) (lf 14161584277) (lf 14161584277)) (node (lf 1144045712696983726) (lf 16846323828) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161207443) (lf 1116987273641484332) (lf 14161207443) (lf 14161207443)) (node (lf 1548459) (lf 6715398563727063498796) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 109957605867592) (lf 2056415) (lf 2056415)) (node (lf 66528440279127) (lf 81373390077966) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 125906229469349) (lf 1080963977066709046) (lf 125906229469349) (lf 125906229469349)) (node (lf 118210990497927) (lf 9298239971626505338924) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 9298276037806919712880) (lf 15906676901) (lf 15906676901)) (node (lf 14020088513050675216444) (lf 8560262135479863541828) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1417261) (lf 1080976068271767619) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 9298239972726016966702) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 1130512369261789222) (lf 16040943819) (lf 16040943819)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 1138821) (lf 1138821)) (node (lf 1062952877763625100) (lf 117660831187030) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062963875027697860) (lf 1135006070465888308) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104127639757) (lf 1130512371275055172) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 109962438189188) (lf 3473789) (lf 109962438189188) (lf 109962438189188)) (node (lf 9002857885867424645268) (lf 9150404808059149271080) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 9298239977124063477814) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507124990160) (lf 828753600028393480) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12282159251) (lf 1080959575597105187) (lf 12282159251) (lf 12282159251)) (node (lf 2072765) (lf 9371756731943835041836) (lf 2072765) (lf 2072765)) (node (lf 1585320401457348696) (lf 1144026463994495052) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 135805995245751) (lf 114359142055956) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100617059360903) (lf 117653516058659) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 7896026214343152943150) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 1130485979237498892) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 135254426697816) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664227982) (lf 138546787385411) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843434573) (lf 1144013269854961716) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368015970476) (lf 16845946950) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11610988677) (lf 900812295390167080) (lf 11610988677) (lf 11610988677)) (node (lf 135801968320663) (lf 9298059825442386935848) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1117004865827602496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306044981) (lf 7674737322161552801800) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 221203) (lf 107214463828020) (lf 221203) (lf 221203)) (node (lf 565315) (lf 1116987273641459756) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1080981565829988430) (lf 1876131) (lf 1876131)) (node (lf 1693419988264583272) (lf 127554355527716) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2751766537) (lf 138546787147840) (lf 2751766537) (lf 2751766537)) (node (lf 128107132035271) (lf 900815588220796974) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487591464) (lf 1130511268139532302) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3490073))) (node (node (node (lf 7231862348606289805445) (lf 3260777) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11216124835161132335144) (lf 1144052856904466556) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 16107839688) (lf 918834384642506806) (lf 16107839688) (lf 16107839688)) (node (lf 140203907735787) (lf 1130533264412213352) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 122889) (lf 819749701120606252) (lf 122889) (lf 122889)) (node (lf 516157) (lf 9150548923247225389096) (lf 516157) (lf 516157)) (node (lf 16711885001) (lf 138546787385408) (lf 16711885001) (lf 16711885001)) (node (lf 16980549861) (lf 78074720927756) (lf 16980549861) (lf 16980549861))) (node (node (lf 1368227) (lf 1144013269854871604) (lf 1368227) (lf 1368227)) (node (lf 15369576645) (lf 1135001672419491884) (lf 15369576645) (lf 15369576645)) (node (lf 7852630117) (lf 1135024762163822678) (lf 7852630117) (lf 7852630117)) (node (lf 9187586568371679461560) (lf 14497022040) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1044928033423917192) (lf 1117002666804314179) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7969930299079227113608) (lf 1135002771931119662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789159081) (lf 1130512368188047382) (lf 132506789159081) (lf 132506789159081)) (lf 3391797))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 11363716799950764670996) (lf 7895990182247599030312) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16443449493) (lf 9298077847537477845046) (lf 16443449493) (lf 16443449493)) (node (lf 7584211053) (lf 7674476113383164837896) (lf 7584211053) (lf 7584211053))) (node (node (lf 3556941843) (lf 1135014320024813612) (lf 3556941843) (lf 3556941843)) (node (lf 2056383) (lf 7895990184446622285868) (lf 2056383) (lf 2056383)) (node (lf 137453853360330) (lf 963880277863219272) (lf 137453853360330) (lf 137453853360330)) (node (lf 69826975260727) (lf 972878684111962126) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125905692565637) (lf 1116999922186387510) (lf 125905692565637) (lf 125905692565637)) (node (lf 963880284776317062) (lf 9372080991117006307372) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041038983332) (lf 1130484879457419272) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 139105000128700) (lf 8560226107782356140102) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 7315234853) (lf 1135019264605519939) (lf 7315234853) (lf 7315234853)) (node (lf 59928551661581) (lf 9372080992216517935150) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930667) (lf 1130533259983028262) (lf 68727060930667) (lf 68727060930667)) (lf 3506497)))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1138823) (lf 1138823)) (node (lf 7449468967) (lf 1117010363385823299) (lf 7449468967) (lf 7449468967)) (node (lf 1062963875027648652) (lf 8855337974269622157364) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057823949) (lf 1130533261996294212) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544503578662) (lf 963862685005905960) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415315) (lf 918844280247222336) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577896691) (lf 891813890416492552) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642887) (lf 1116999921649516590) (lf 14429642887) (lf 14429642887)) (node (lf 8523358271) (lf 7896026213243641315372) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 9298122895628379537484) (lf 843877) (lf 843877)) (node (lf 135805189939383) (lf 7969930271034297679894) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6715398561535624495238) (lf 6442975267) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259970569) (lf 9297978763947629002798) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1130512367516958732) (lf 15503777959) (lf 15503777959)) (lf 3416479))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 4362461225) (lf 139651063988320) (lf 4362461225) (lf 4362461225)) (node (lf 62128917192783) (lf 9371909858729212428340) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 1130534362313244752) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918828891447050372) (lf 92369916264488) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076626847213796245654) (lf 918826689403387944) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288983) (lf 6443089984) (lf 6510288983) (lf 6510288983)) (node (lf 139104933028083) (lf 7969930263337716285448) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1548429) (lf 98961281540148) (lf 1548429) (lf 1548429)) (node (lf 1614019) (lf 900814489917128748) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 131948912312398) (lf 1892515) (lf 1892515)) (node (lf 136905775554793) (lf 114360350015526) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101716168335525) (lf 139646432993344) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147913) (lf 9298059828740921819182) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 1130531059349127182) (lf 132506789404841) (lf 132506789404841)) (lf 3227941))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 12282405043) (lf 774711500119310376) (lf 12282405043) (lf 12282405043)) (node (lf 1761491) (lf 1080963973643763766) (lf 1761491) (lf 1761491)) (node (lf 140203907735727) (lf 16846225512) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435924489) (lf 107213926957100) (lf 5435924489) (lf 5435924489)) (node (lf 516147) (lf 1134999473396383784) (lf 516147) (lf 516147)) (node (lf 761931) (lf 1144046255204073536) (lf 761931) (lf 761931)) (node (lf 9298276040563618513076) (lf 972878683977744396) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29140078370853) (lf 100060054945846) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 9150548925446248644652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 9372026971011221946454) (lf 7852564517) (lf 7852564517)) (node (lf 1040507) (lf 16376070260) (lf 1040507) (lf 1040507))) (node (node (lf 3154468875) (lf 1144024267454660680) (lf 3154468875) (lf 3154468875)) (node (lf 8560262142083443753096) (lf 9150548926545760272430) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8855486620552901755048) (lf 1130537656955863062) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408183))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 9297942731852075089960) (lf 134702322573461) (lf 134702322573461)) (node (lf 134154915823764) (lf 1116992771199713334) (lf 134154915823764) (lf 134154915823764)) (node (lf 62129722695761) (lf 7969633025762309292040) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220755) (lf 810743593928343587) (lf 1220755) (lf 1220755)) (node (lf 1126004373065187498) (lf 9297942734051098345516) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1826911) (lf 1117002666804510792) (lf 1826911) (lf 1826911)) (node (lf 113039213249465437307715638) (lf 7969930266636251168782) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 8412526037914533249156) (lf 1144021519950659638) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 7527082325669036064814) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 1130511267736879112) (lf 7047274567) (lf 7047274567)) (node (lf 14093884496544902529118) (lf 8560262142076933308496) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 95119232770189) (lf 117653516173379) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 7896026217641687826484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930637) (lf 16845684774) (lf 68727060930637) (lf 68727060930637)) (lf 3195205)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 131403384971407) (lf 1135024766928781398) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197523471) (lf 8855355988668131672116) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057627309) (lf 16845930564) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 909820592747806859) (lf 3506559) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135802102669491) (lf 1134999473396121640) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 1080973869248479296) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880243) (lf 1071957875511640072) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972877333) (lf 1135014320159031342) (lf 5972877333) (lf 5972877333)) (node (lf 12819292335) (lf 9297978762848117375020) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 1144026463994642508) (lf 843843) (lf 843843)) (node (lf 9150697582724241866934) (lf 135249997512726) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8486322024707295297670) (lf 131952334995520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 95662746632238) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738633) (lf 1130533258238197772) (lf 66527500738633) (lf 66527500738633)) (lf 3522827))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (node (lf 368681) (lf 1135039060579942512) (lf 368681) (lf 368681)) (node (lf 62128917192781) (lf 1144013269855109172) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324271) (lf 13959651408) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5301723143) (lf 1080971124227833896) (lf 5301723143) (lf 5301723143)) (node (lf 136901614297269) (lf 9371864816135868874792) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769417) (lf 139646433083456) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104664576181) (lf 118756383326216) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1826967) (lf 98966986031156) (lf 1826967) (lf 1826967)) (node (lf 1613893) (lf 8855355984270085161004) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1117024657037197390) (lf 1990851) (lf 1990851)) (node (lf 136905775325369) (lf 1071964475802632260) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 128105521160359) (lf 109964249645128) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 8855355985369596788782) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803301) (lf 1130538755930636302) (lf 136905372803301) (lf 136905372803301)) (lf 3162407))) (node (node (node (lf 4765048839) (lf 3244399) (lf 4765048839) (lf 4765048839)) (node (lf 16308953267) (lf 9150359772062875484200) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 7896107283534492270646) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 1130537662861443182) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 82814444134824463330082835) (lf 94564442988588) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417819) (lf 9372026945722454507560) (lf 417819) (lf 417819)) (node (lf 680011) (lf 918844280381472840) (lf 680011) (lf 680011)) (node (lf 66528440377399) (lf 7969930265536739541004) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 99517413531813) (lf 963870381587324982) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768226848834) (lf 1116987273641721900) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241477) (lf 1144046255204073568) (lf 15638241477) (lf 15638241477)) (node (lf 2056427) (lf 108864805060676) (lf 2056427) (lf 2056427))) (node (node (lf 11745452171) (lf 963882481382768716) (lf 11745452171) (lf 11745452171)) (node (lf 5302214667) (lf 1116988373153349678) (lf 5302214667) (lf 5302214667)) (node (lf 7449976939) (lf 1130531060825522212) (lf 7449976939) (lf 7449976939)) (lf 3522871))) (node (node (node (lf 598025) (lf 3506553) (lf 598025) (lf 598025)) (node (lf 134702591025301) (lf 810740298346299432) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 8855401025763917086774) (lf 65426915254343) (lf 65426915254343)) (node (lf 13577312605488510992464) (lf 81372987424776) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1482901) (lf 95662008434734) (lf 1482901) (lf 1482901)) (node (lf 4094074925) (lf 7379508371979579588652) (lf 4094074925) (lf 4094074925)) (node (lf 6376054863) (lf 9298276015816687157320) (lf 6376054863) (lf 6376054863)) (node (lf 140204444672231) (lf 127552879132686) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 88859811084653856798556166) (lf 112155286831139) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 8855247898978539700270) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 1130531058946473992) (lf 7986798663) (lf 7986798663)) (node (lf 115457101795695841518534718) (lf 127557308317776) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 130304812884133) (lf 131954482479182) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 9371765743541136310324) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792429613) (lf 138003206307928) (lf 68726792429613) (lf 68726792429613)) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3457353) (lf 286725) (lf 286725)) (node (lf 1062944631225090188) (lf 139651063988302) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 98962489475124) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091627) (lf 138005219573878) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 900812293645844612) (lf 3391869) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857885867424759956) (lf 7896026211044618059816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 1135007169977778230) (lf 65426781003799) (lf 65426781003799)) (node (lf 1085498367919587536) (lf 7305649318299359805448) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3691175943) (lf 963865983540813870) (lf 3691175943) (lf 3691175943)) (node (lf 16980091061) (lf 8855247897879028072492) (lf 16980091061) (lf 16980091061)) (node (lf 2089183) (lf 1080976068271784012) (lf 2089183) (lf 2089183)) (node (lf 136905775308983) (lf 936849887495585812) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 127005338443943) (lf 10939383872) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964745) (lf 7379517380278345973806) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 16845438984) (lf 15638257863) (lf 15638257863)) (node (lf 9408965512754617893054) (lf 127557845188696) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260774) (lf 136347495694403) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644899552838074382) (lf 1080962874132250676) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167116) (lf 1130534361642156102) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5167751181) (lf 92363272028195) (lf 5167751181) (lf 5167751181)) (node (lf 135802102669463) (lf 900812290893873192) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 963882476215304256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329415221) (lf 7969876220142187741192) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 153937533648916) (lf 98960341893155) (lf 153937533648916) (lf 153937533648916)) (node (lf 2089151) (lf 963864884029161516) (lf 2089151) (lf 2089151)) (node (lf 1925349) (lf 9372062994310682837068) (lf 1925349) (lf 1925349)) (node (lf 66528440393817) (lf 12349374500) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 2751782921) (lf 136352529055808) (lf 2751782921) (lf 2751782921)) (node (lf 128106595147973) (lf 1135002771931004974) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820840) (lf 1130485979371716622) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375385))) (node (node (node (lf 11074183301) (lf 3178857) (lf 11074183301) (lf 11074183301)) (node (lf 7583834153) (lf 1144050653250650179) (lf 7583834153) (lf 7583834153)) (node (lf 132505178579145) (lf 9372062981116543303732) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826438094895) (lf 1130537661385048152) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1006739465) (lf 783720904101576748) (lf 1006739465) (lf 1006739465)) (node (lf 1116994424628740264) (lf 1144006672785195048) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 14564384969) (lf 1144031961552699456) (lf 14564384969) (lf 14564384969)) (node (lf 16712114405) (lf 135249057988616) (lf 16712114405) (lf 16712114405))) (node (node (lf 303139) (lf 1116999922052169780) (lf 303139) (lf 303139)) (node (lf 11953940561512599404548) (lf 94564443078700) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852597349) (lf 1144052852273938510) (lf 7852597349) (lf 7852597349)) (node (lf 1121531563521933528) (lf 1107999869891428432) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 128105521160329) (lf 1080973869248479267) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035209) (lf 95663954706478) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 1130534358286712852) (lf 128108474212521) (lf 128108474212521)) (lf 3211569))) (node (node (node (lf 10134610055) (lf 3178869) (lf 10134610055) (lf 10134610055)) (node (lf 11363464594523139899412) (lf 7379481348182792060968) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16443400341) (lf 918834385984782390) (lf 16443400341) (lf 16443400341)) (node (lf 1974385) (lf 16846340214) (lf 1974385) (lf 1974385))) (node (node (lf 14161436819) (lf 1116999921515298860) (lf 14161436819) (lf 14161436819)) (node (lf 2056381) (lf 783720897457799212) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 1080973869248528456) (lf 1728715) (lf 1728715)) (node (lf 66528440279095) (lf 7305586271203111387150) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 125905424130181) (lf 1080963973643788342) (lf 125905424130181) (lf 125905424130181)) (node (lf 127007083520135) (lf 9372026947921477763116) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443547845) (lf 9372081028500401651824) (lf 16443547845) (lf 16443547845)) (node (lf 14020088513050138345532) (lf 118760409858116) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7315234859) (lf 1080976073842098252) (lf 7315234859) (lf 7315234859)) (node (lf 1679437) (lf 9372026949020989390894) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 1130517866820010022) (lf 15772246187) (lf 15772246187)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 1080981569252753494) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 1144013269854847028) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139104127639725) (lf 972885277557686299) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 80396297311661228071944203) (lf 3506557) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1499191) (lf 900812289283194920) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 9372026953419035902006) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507124957392) (lf 7969741112153366380552) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14429642899) (lf 1080959579020197934) (lf 14429642899) (lf 14429642899)) (node (lf 1564735) (lf 819749694476828716) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 963882476886474828) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204310323415) (lf 7969732112650693017622) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 127005875364007) (lf 117658683621440) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 819750796135940142) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1130494775330652172) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 135255768875116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 138551552344160) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465229) (lf 963869282746941492) (lf 5436465229) (lf 5436465229)) (node (lf 9298226494919463764140) (lf 1130522267685158992) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13758472325) (lf 900827139132686376) (lf 13758472325) (lf 13758472325)) (node (lf 7010591510958326464662) (lf 9371846801737359360040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1135019264605519936) (lf 1777753) (lf 1777753)) (node (lf 68727329300533) (lf 7969885227341442498568) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 221195) (lf 900818886352986164) (lf 221195) (lf 221195)) (node (lf 581699) (lf 1135001672419377196) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1117010363385823310) (lf 1925351) (lf 1925351)) (node (lf 1693419988264583256) (lf 134151425392676) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7046766629) (lf 138551552344128) (lf 7046766629) (lf 7046766629)) (node (lf 114912455614601) (lf 900815589428756526) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205353373736) (lf 1130512367651176462) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3522841))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 6420241649148895789096) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 100060793143350) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 1130534363923857512) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435940873) (lf 94562295316515) (lf 5435940873) (lf 5435940873)) (node (lf 499763) (lf 9371909852132142661672) (lf 499763) (lf 499763)) (node (lf 136354006221000) (lf 139646433230912) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664461493) (lf 7674521151578461880332) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1400995) (lf 1144021519816441908) (lf 1400995) (lf 1400995)) (node (lf 13490495621) (lf 1144008871808450604) (lf 13490495621) (lf 13490495621)) (node (lf 7315693637) (lf 1144031961552781398) (lf 7315693637) (lf 7315693637)) (node (lf 1121531562716496056) (lf 1071984267011932264) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1044936279962468488) (lf 1117002671837872200) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560226109437932765320) (lf 1144009971320078382) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835670185) (lf 1130522263792844822) (lf 136904835670185) (lf 136904835670185)) (lf 3424565))) (node (node (node (lf 13355901063) (lf 3309941) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740197) (lf 783718700582027304) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443285653) (lf 9371864823832450269238) (lf 16443285653) (lf 16443285653)) (node (lf 62129856913489) (lf 76974940848136) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3556941829) (lf 1144008871808172067) (lf 3556941829) (lf 3556941829)) (node (lf 1466539) (lf 783720899605282860) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 8855401035659521736776) (lf 6510321741) (lf 6510321741)) (node (lf 69826975162455) (lf 12349194254) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 6641602578041397330052) (lf 1135007169977540662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035937878814244998) (lf 6715425586424339398702) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 1130485978969063432) (lf 1892455) (lf 1892455)) (node (lf 139105000063164) (lf 114362497499206) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 7315234829) (lf 1135019269370642508) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947140) (lf 819754092523339828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478797) (lf 1130534359494672422) (lf 68726792478797) (lf 68726792478797)) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 1204359) (lf 1204359)) (node (lf 7449468943) (lf 1117010368419266646) (lf 7449468943) (lf 7449468943)) (node (lf 61028331806791) (lf 9298059832039456702516) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057823917) (lf 1130534361507938372) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544503578646) (lf 92365419708456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415303) (lf 109956397858880) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662547) (lf 936849886690279432) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 1135002771930857507) (lf 14429905047) (lf 14429905047)) (node (lf 4228309039) (lf 819749696624312364) (lf 4228309039) (lf 4228309039)) (node (lf 827459) (lf 9371909871923351961676) (lf 827459) (lf 827459)) (node (lf 9372063017957968363734) (lf 114359276273686) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8486322024707362447522) (lf 10939531328) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333810761) (lf 9371765740242601426990) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870068535266164902) (lf 1130517865075179532) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 385065) (lf 1117024657037197347) (lf 385065) (lf 385065)) (node (lf 6510223439) (lf 1080962874132398132) (lf 6510223439) (lf 6510223439)) (node (lf 69826572574767) (lf 1130537660848177232) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171471) (lf 92365419733032) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 8855355982071061905448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 131948912164928) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712114419) (lf 8560226073697495678984) (lf 16712114419) (lf 16712114419))) (node (node (lf 12617678988) (lf 107214463942708) (lf 12617678988) (lf 12617678988)) (node (lf 1630403) (lf 8855337969871575646252) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 136347495694414) (lf 1990891) (lf 1990891)) (node (lf 136905775554745) (lf 118758396592166) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 92919941079177) (lf 139651063988288) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311039013061) (lf 9371846805035894243374) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835915977) (lf 1130533258372415502) (lf 136904835915977) (lf 136904835915977)) (lf 3260709))) (node (node (node (lf 4764852231) (lf 3309933) (lf 4764852231) (lf 4764852231)) (node (lf 12148170899) (lf 7895981175048344272936) (lf 12148170899) (lf 12148170899)) (node (lf 1990867) (lf 1116992771199598646) (lf 1990867) (lf 1990867)) (node (lf 140203773485231) (lf 1130534364192292972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 663565) (lf 94568939372588) (lf 663565) (lf 663565)) (node (lf 516139) (lf 1144006672785342504) (lf 516139) (lf 516139)) (node (lf 761883) (lf 1135043453861691456) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 1062950676525318156) (lf 2023543) (lf 2023543))) (node (node (lf 88253503491431971867082756) (lf 107214598045750) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 9298122878036193493036) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 9372081014206750490710) (lf 6778560549) (lf 6778560549)) (node (lf 2072827) (lf 16510287990) (lf 2072827) (lf 2072827))) (node (node (lf 11745468587) (lf 1144024269602144328) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 9298122879135705120814) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 1130538756467507222) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424567))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (node (lf 103916265447589) (lf 9371729708147047514152) (lf 103916265447589) (lf 103916265447589)) (node (lf 134154513055892) (lf 1135007169977630774) (lf 134154513055892) (lf 134154513055892)) (node (lf 7584194665) (lf 8781289765007005958152) (lf 7584194665) (lf 7584194665))) (node (node (lf 12147925139) (lf 878300895061114926) (lf 12147925139) (lf 12147925139)) (node (lf 4362575925) (lf 9371729710346070769708) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1144024264971386952) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672243) (lf 9002947934765865107470) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8412526040113556504708) (lf 109962102112320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 810743595673223214) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 1130512367248523272) (lf 7047274535) (lf 7047274535)) (node (lf 14093884496544902529086) (lf 9002983999846767853648) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 130303739125925) (lf 6443089987) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 819754094670823476) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 138001864130628) (lf 68727060930605) (lf 68727060930605)) (lf 3227973)))) (node (node (node (node (lf 1335435) (lf 3473751) (lf 1335435) (lf 1335435)) (node (lf 105015105872015) (lf 1144031961552699459) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465414) (lf 9150503893848021368884) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590605) (lf 1130517868967493702) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 105015777091751) (lf 1144006672785080360) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 1117002666804314176) (lf 135804653068487) (lf 135804653068487)) (node (lf 9224480056519836713138) (lf 1107986672530669576) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972877321) (lf 1144009973803499566) (lf 5972877321) (lf 5972877321)) (node (lf 1564855) (lf 9371765739143089799212) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 9150666036628746534988) (lf 942187) (lf 942187)) (node (lf 9372063017957162926262) (lf 828753601907441700) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1384489) (lf 131948912074816) (lf 1384489) (lf 1384489)) (node (lf 99135164195684672269221896) (lf 963865983540789294) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 57731139051561) (lf 1130534357749841932) (lf 57731139051561) (lf 57731139051561)) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3195235) (lf 13221568645) (lf 13221568645)) (node (lf 532525) (lf 1144046255204073539) (lf 532525) (lf 532525)) (node (lf 6510223437) (lf 9150666023434607001652) (lf 6510223437) (lf 6510223437)) (node (lf 61030076637231) (lf 16846028880) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5301985295) (lf 1116985074618228776) (lf 5301985295) (lf 5301985295)) (node (lf 136901614297257) (lf 963862685006020648) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510288969) (lf 117654187327552) (lf 6510288969) (lf 6510288969)) (node (lf 16443662517) (lf 127552476479496) (lf 16443662517) (lf 16443662517))) (node (node (lf 1564815) (lf 98962489499700) (lf 1564815) (lf 1564815)) (node (lf 11953940561512800755778) (lf 9150503889449974857772) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990819) (lf 1135039055815114830) (lf 1990819) (lf 1990819)) (node (lf 136905641238745) (lf 13154844740) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 128104447402121) (lf 963880282359513160) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 9150503890549486485550) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789388489) (lf 16845488142) (lf 132506789388489) (lf 132506789388489)) (lf 3211559))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 16308920467) (lf 9297933724652820332584) (lf 16308920467) (lf 16308920467)) (node (lf 14564352197) (lf 900819987475267638) (lf 14564352197) (lf 14564352197)) (node (lf 1080995317913796782) (lf 1130538762373087342) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10134659219) (lf 107213927219244) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558540946620442) (lf 9372062974519473537064) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 8855355999663247949896) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69827109511271) (lf 114358605185036) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 95119098552453) (lf 100066497658934) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217785703672605851654) (lf 1135001672419639340) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 1135043453861691488) (lf 15638241445) (lf 15638241445)) (node (lf 2072701) (lf 7969930296323065118788) (lf 2072701) (lf 2072701))) (node (node (lf 15772016811) (lf 963882476215304259) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 1135002771931267118) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 16845668388) (lf 16040960235) (lf 16040960235)) (lf 3359035))) (node (node (node (lf 110512261111943) (lf 3539321) (lf 110512261111943) (lf 110512261111943)) (node (lf 103915996881045) (lf 8855247895680004816936) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 9150548930943806783542) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 828744803935240200) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147925125) (lf 107214061174830) (lf 12147925125) (lf 12147925125)) (node (lf 8389107765) (lf 7527082324569524437036) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 9372062992111659581512) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672215) (lf 129751902421006) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 88859811120682653817520134) (lf 112161125400640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 9150395804158429397038) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 1130533257969762312) (lf 7986798631) (lf 7986798631)) (node (lf 1148555360443678942) (lf 129756331606096) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 130303739076749) (lf 136347495546947) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 900818886352961588) (lf 130305886871749) (lf 130305886871749)) (node (lf 59930162339885) (lf 138004280049768) (lf 59930162339885) (lf 59930162339885)) (lf 3162439))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 117658683703382) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323533) (lf 1080962874132135988) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 1507355) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 900812293645844612) (lf 3416479) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002839869819446395028) (lf 819747497601056808) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 1144014369366736950) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990184) (lf 8560027915313891016712) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5838659591) (lf 95663954616366) (lf 5838659591) (lf 5838659591)) (node (lf 1548461) (lf 9150395803058917769260) (lf 1548461) (lf 1548461)) (node (lf 12986944728738600517712) (lf 1117004865827618892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310421719) (lf 12349243412) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100616656707719) (lf 5235040320) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259986953) (lf 7527091332868290822190) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1130481581190922252) (lf 15638257831) (lf 15638257831)) (node (lf 3162371) (lf 129756868477016) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 1071952929991475342) (lf 136352529055840) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 1116991671688085556) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 1130537660177088582) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988683) (lf 92369916002344) (lf 11610988683) (lf 11610988683)) (node (lf 100617327796375) (lf 8855337967672552390696) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 112156629106752) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727597867109) (lf 8560172030501967134728) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 153937533648904) (lf 98966985769012) (lf 153937533648904) (lf 153937533648904)) (node (lf 175926223028284) (lf 94564442964012) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 9372081008709192351820) (lf 1990885) (lf 1990885)) (node (lf 66528440295513) (lf 114360215797796) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7046766631) (lf 138546787123235) (lf 7046766631) (lf 7046766631)) (node (lf 110514274869385) (lf 1144009971319963694) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 1130494775464869902) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408153))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 925737) (lf 1144050657881211000) (lf 925737) (lf 925737)) (node (lf 14027423944) (lf 9372080995515052818484) (lf 14027423944) (lf 14027423944)) (node (lf 110621361578709332567834670) (lf 1130538760896692312) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 122893) (lf 810742501865848876) (lf 122893) (lf 122893)) (node (lf 136351858475176) (lf 963862685677174824) (lf 136351858475176) (lf 136351858475176)) (node (lf 16711885015) (lf 131948912312384) (lf 16711885015) (lf 16711885015)) (node (lf 136905641205941) (lf 828740406157099020) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 319523) (lf 1135006070465912884) (lf 319523) (lf 319523)) (node (lf 13758963909) (lf 1080958476085739564) (lf 13758963909) (lf 13758963909)) (node (lf 7047258181) (lf 1080981565830070358) (lf 7047258181) (lf 7047258181)) (node (lf 1121531563521933496) (lf 13960151120) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 828755251310133384) (lf 1080973874818842696) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906121) (lf 1080959575597367342) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803273) (lf 16845537300) (lf 136905372803273) (lf 136905372803273)) (lf 3326257))) (node (node (node (lf 11208351879) (lf 3195253) (lf 11208351879) (lf 11208351879)) (node (lf 11363716799950764785700) (lf 7527055300772736909352) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16443449541) (lf 8855355989767643299894) (lf 16443449541) (lf 16443449541)) (node (lf 62129856946281) (lf 5239505895649074839560) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 945853788350218387) (lf 1135001675037114412) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564851) (lf 7527055302971760164908) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 1135017065582280776) (lf 2056403) (lf 2056403)) (node (lf 66528440148023) (lf 91268994875406) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99517413499013) (lf 1080971125167358006) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 9298276000423524368428) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547813) (lf 1130480481410842632) (lf 16443547813) (lf 16443547813)) (node (lf 114852565098911132447113276) (lf 134153572876356) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 59926403964965) (lf 1117004865827602499) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 9298276001523035996206) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 1130522264866586662) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 7449468971) (lf 1080981565829988419) (lf 7449468971) (lf 7449468971)) (node (lf 1062963875027697804) (lf 900818886755680308) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 130307900154029) (lf 1130522266879852612) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 65424633159703) (lf 918826688061112360) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 9298276005921082507318) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132506990739664) (lf 91268592222216) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 118209782145171) (lf 1080971124630487086) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592311) (lf 7527091331768779194412) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 8855401037858544992332) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140204310323383) (lf 936849887629803542) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 127005338427527) (lf 117653516083264) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745221) (lf 8855256906177794457646) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 138001058463756) (lf 16577781959) (lf 16577781959)) (lf 3326211))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 4362461229) (lf 139648916504672) (lf 4362461229) (lf 4362461229)) (node (lf 53331750412361) (lf 8855401024664405458996) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007367613317292) (lf 1130531063778312272) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112711552835717) (lf 918826688060915747) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925158) (lf 918826688195428392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 1144026463994478656) (lf 53332287348809) (lf 53332287348809)) (node (lf 13724936103172250681444) (lf 8560181037701221892104) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1220749) (lf 900827139937992756) (lf 1220749) (lf 1220749)) (node (lf 614467) (lf 1144008871808335916) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1135024762163740750) (lf 1990887) (lf 1990887)) (node (lf 1693419988264484952) (lf 1044936279760633894) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 57727112224777) (lf 139646432968739) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906183) (lf 8855337970971087274030) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803303) (lf 1130517865209397262) (lf 136905372803303) (lf 136905372803303)) (lf 3178789))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 3691421747) (lf 6641602578033813061672) (lf 3691421747) (lf 3691421747)) (node (lf 7718232147) (lf 963870381587300406) (lf 7718232147) (lf 7718232147)) (node (lf 140203907735783) (lf 1130537662458789992) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 663567) (lf 94568939257900) (lf 663567) (lf 663567)) (node (lf 499739) (lf 1080956277062631464) (lf 499739) (lf 499739)) (node (lf 778333) (lf 1117024657037197376) (lf 778333) (lf 778333)) (node (lf 16980549813) (lf 828752500785184780) (lf 16980549813) (lf 16980549813))) (node (node (lf 1466531) (lf 100059853537315) (lf 1466531) (lf 1466531)) (node (lf 15369609413) (lf 963864884700430380) (lf 15369609413) (lf 15369609413)) (node (lf 7315693605) (lf 9150666042126304673878) (lf 7315693605) (lf 7315693605)) (node (lf 1121530463204868280) (lf 15839199340) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1044936279962452104) (lf 1135017065582231619) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262138234951729288) (lf 963865984212058158) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579048063176) (lf 1130533258909286422) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522869))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025331) (lf 8855220874082240544808) (lf 134702591025331) (lf 134702591025331)) (node (lf 134154915823812) (lf 100062001217590) (lf 134154915823812) (lf 134154915823812)) (node (lf 7584211049) (lf 828740405888663560) (lf 7584211049) (lf 7584211049))) (node (node (lf 1243022085866012676) (lf 1144008874291871788) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 2056371) (lf 8855220876281263800364) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 9150548940839411433544) (lf 8389402717) (lf 8389402717)) (node (lf 69826975162423) (lf 7305793436785970806798) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 8412526040113757855906) (lf 1135014320695902262) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466154191170060422) (lf 810743594733699118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 1130494775062216712) (lf 7449944167) (lf 7449944167)) (node (lf 1139548161054703804) (lf 8560262136579375169606) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 59926403915789) (lf 1144026463994478659) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 7527091336166825705524) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478765) (lf 1130537658029604902) (lf 68726792478765) (lf 68726792478765)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1335431) (lf 1335431)) (node (lf 61026049777679) (lf 1135024764781297750) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523106831) (lf 918833285265195060) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091597) (lf 1130537660042870852) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 11437512780695877238806) (lf 1080956277062369320) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441649815) (lf 963880277192015936) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662515) (lf 972878683709308936) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870385950048390) (lf 1135002774548742190) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341879) (lf 8855256905078282829868) (lf 8523341879) (lf 8523341879)) (node (lf 876647) (lf 1080976068271931468) (lf 876647) (lf 876647)) (node (lf 9372063017957968363702) (lf 9002983967960930648086) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8486285992611741450374) (lf 6442999872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852041) (lf 900815587818078254) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 1130522263121756172) (lf 1908841) (lf 1908841)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 532527) (lf 1117024657037197379) (lf 532527) (lf 532527)) (node (lf 7583965263) (lf 1116991671688233012) (lf 7583965263) (lf 7583965263)) (node (lf 62129856700463) (lf 1130538760359821392) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3154239499) (lf 107213658783784) (lf 3154239499) (lf 3154239499)) (node (lf 9076653868811560468630) (lf 9150503887250951602216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401673) (lf 136347495546944) (lf 5973401673) (lf 5973401673)) (node (lf 136905641320629) (lf 114358336749576) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237135) (lf 963869282075697204) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 918828887218683948) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 138546787385422) (lf 1925315) (lf 1925315)) (node (lf 136905775456473) (lf 127554489745446) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 128104447402149) (lf 918844280247222339) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 918829986730311726) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915945) (lf 1130534357884059662) (lf 136904835915945) (lf 136904835915945)) (lf 3309861))) (node (node (node (lf 2617434119) (lf 3162479) (lf 2617434119) (lf 2617434119)) (node (lf 16308936883) (lf 774711501327269928) (lf 16308936883) (lf 16308936883)) (node (lf 1728659) (lf 1135007169977516086) (lf 1728659) (lf 1728659)) (node (lf 140203773452463) (lf 1130537662727225452) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 663561) (lf 963864889196724268) (lf 663561) (lf 663561)) (node (lf 516123) (lf 9150666016837537234984) (lf 516123) (lf 516123)) (node (lf 778315) (lf 1144050653250650176) (lf 778315) (lf 778315)) (node (lf 69827109511283) (lf 12349177868) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 88255274378863047984037892) (lf 900827140072210486) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 9371909854331165917228) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709733) (lf 1117024657037197408) (lf 15906709733) (lf 15906709733)) (node (lf 2089211) (lf 7674737355146901635140) (lf 2089211) (lf 2089211))) (node (node (lf 11611234443) (lf 112155421147203) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 9371909855430677545006) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579047833768) (lf 16845553686) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473719))) (node (node (node (lf 73733) (lf 3424633) (lf 73733) (lf 73733)) (node (lf 101716973625493) (lf 810740296198815784) (lf 101716973625493) (lf 101716973625493)) (node (lf 134154915709076) (lf 1144014369366589494) (lf 134154915709076) (lf 134154915709076)) (node (lf 7584194641) (lf 78074452492296) (lf 7584194641) (lf 7584194641))) (node (node (lf 12147925125) (lf 95661806960675) (lf 12147925125) (lf 12147925125)) (node (lf 4362575917) (lf 6715425585324827770924) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 9150666034429723279432) (lf 6510338127) (lf 6510338127)) (node (lf 136905775538391) (lf 114358739402766) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1368103) (lf 109955995164736) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 7896017207143898185774) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 1130517864806744072) (lf 7449927751) (lf 7449927751)) (node (lf 14093884496544902398014) (lf 9076770976141740277840) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 130303739125901) (lf 13087014990) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 8855256909476329340980) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 138001998348358) (lf 62129722466349) (lf 62129722466349)) (lf 3260741)))) (node (node (node (node (lf 1597579) (lf 3490135) (lf 1597579) (lf 1597579)) (node (lf 131404458746023) (lf 1144031966183538774) (lf 131404458746023) (lf 131404458746023)) (node (lf 100948774286038799349235726) (lf 9298077846437966217268) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590573) (lf 1130522267014070342) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5167489035) (lf 131954482479139) (lf 5167489035) (lf 5167489035)) (node (lf 135802505339063) (lf 7527172394363048755240) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 1135017065582231616) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 12349145096) (lf 2007157) (lf 2007157))) (node (node (lf 5972860937) (lf 1144009971319988270) (lf 5972860937) (lf 5972860937)) (node (lf 17114325175) (lf 900814488306450476) (lf 17114325175) (lf 17114325175)) (node (lf 942147) (lf 9298239989218691383372) (lf 942147) (lf 942147)) (node (lf 9372058511608756486326) (lf 91270471270436) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2751782949) (lf 131954482479168) (lf 2751782949) (lf 2751782949)) (node (lf 99135754527527676485877768) (lf 95663954591790) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 1130537656284774412) (lf 66528037642313) (lf 66528037642313)) (lf 3522833))) (node (node (node (lf 10000375941) (lf 3228003) (lf 10000375941) (lf 10000375941)) (node (lf 7583834157) (lf 1144046259834699888) (lf 7583834157) (lf 7583834157)) (node (lf 7583965261) (lf 9298239976024551850036) (lf 7583965261) (lf 7583965261)) (node (lf 69826438291535) (lf 1130531064315183192) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11745222795) (lf 1116999921246863400) (lf 11745222795) (lf 11745222795)) (node (lf 136901614280873) (lf 92365419823144) (lf 136901614280873) (lf 136901614280873)) (node (lf 8120967257) (lf 1080981565829988416) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028069) (lf 129751499767816) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1826959) (lf 107214464090164) (lf 1826959) (lf 1826959)) (node (lf 11953832472922519257092) (lf 9298077842039919706156) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8929278100447367282850) (lf 1144046255204073550) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 136905641238713) (lf 13289062470) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101716168319113) (lf 963880284506996808) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 9298077843139431333934) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388457) (lf 138001058529300) (lf 132506789388457) (lf 132506789388457)) (lf 3309863))) (node (node (node (lf 10134560903) (lf 3309935) (lf 10134560903) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 9371720700947792756776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443449555) (lf 9298059833138968330294) (lf 16443449555) (lf 16443449555)) (node (lf 1144046262788374702) (lf 16846274670) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12013707411) (lf 1080958479508570156) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 9372080988917983051816) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 9371864833728054919240) (lf 1827027) (lf 1827027)) (node (lf 69827109511255) (lf 135249326424076) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 125905692598437) (lf 100062001127478) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 1144008871808598060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 1144050653250650208) (lf 16443613413) (lf 16443613413)) (node (lf 14020088513050675347548) (lf 8560226106682844512324) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15771984011) (lf 112156629106755) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 1144009971320225838) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 138001058676774) (lf 15906726091) (lf 15906726091)) (lf 3391803))) (node (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (node (lf 134702322458773) (lf 9297969753449839362088) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 9371909859828724056118) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107217) (lf 7674521149379438624776) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 900815593925050414) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 810742496161595436) (lf 8389107757) (lf 8389107757)) (node (lf 8523604047) (lf 9372081006510169096264) (lf 8523604047) (lf 8523604047)) (node (lf 140204444672183) (lf 135249460641806) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 88859811120685952352403462) (lf 112155286855744) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 9297969756748374245422) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 1130534357481406472) (lf 6912794663) (lf 6912794663)) (node (lf 1148555360443678910) (lf 130855843250256) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 130304812884109) (lf 138546787237955) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 918833285130879028) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 138004548485228) (lf 68726792233005) (lf 68726792233005)) (lf 3211591))))) (node (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 117654187327555) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 1116991671687970868) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 2056376) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 109962438189190) (lf 3441021) (lf 109962438189190) (lf 109962438189190)) (node (lf 9002857884217955877012) (lf 8855256902879259574312) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 9150666024534118629430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587536) (lf 90169080578056) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5838921751) (lf 107214061436974) (lf 5838921751) (lf 5838921751)) (node (lf 16980091053) (lf 9297969755648862617644) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 1135019264605536332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310421687) (lf 7969930269934786052116) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 127005875314855) (lf 13086867520) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852101) (lf 819750794927980590) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 1130484879725854732) (lf 16577847527) (lf 16577847527)) (node (lf 3187075) (lf 130856380121176) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260750) (lf 138549404860512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412365) (lf 1135006070466002996) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855504637150434525356) (lf 1130538759688732742) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472331) (lf 107213658521640) (lf 13758472331) (lf 13758472331)) (node (lf 135801968418967) (lf 9150485872852442087464) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 1080976068271767616) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727597867061) (lf 107761266884616) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 153937533632520) (lf 98960543318068) (lf 153937533632520) (lf 153937533632520)) (node (lf 1597507) (lf 1080958476085624876) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 117654187327566) (lf 1876163) (lf 1876163)) (node (lf 66528306077785) (lf 118758262374436) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 57727112241161) (lf 138549404860480) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013063) (lf 7527172397661583638574) (lf 119311039013063) (lf 119311039013063)) (node (lf 108807751456828358694338600) (lf 138001058480142) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424537))) (node (node (node (lf 13221798021) (lf 3228009) (lf 13221798021) (lf 13221798021)) (node (lf 925761) (lf 1144052852273938499) (lf 925761) (lf 925761)) (node (lf 16107839692) (lf 900819985864589366) (lf 16107839692) (lf 16107839692)) (node (lf 110620845065368920025317422) (lf 16846094424) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435940877) (lf 878300894926897196) (lf 5435940877) (lf 5435940877)) (node (lf 136351858458792) (lf 8855401018067335692328) (lf 136351858458792) (lf 136351858458792)) (node (lf 136903762043081) (lf 136347495694400) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114357) (lf 7674485122781442850828) (lf 16712114357) (lf 16712114357))) (node (node (lf 1351843) (lf 1135014320561684532) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 1116987273641574444) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 1117010363385905238) (lf 7047258149) (lf 7047258149)) (node (lf 1121531563521802424) (lf 1071975470918910040) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1044936279962468516) (lf 1117002669690388552) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262142083443769540) (lf 1116988373153202222) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803241) (lf 1130511268676403222) (lf 136905372803241) (lf 136905372803241)) (lf 3375413))) (node (node (node (lf 13355835527) (lf 3228021) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950764785684) (lf 783718699374067752) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14564237461) (lf 9150503894947532996662) (lf 14564237461) (lf 14564237461)) (node (lf 62129856946257) (lf 828739306377019400) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 1135001672419401772) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 783720898397323308) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 1144024264971239496) (lf 2056395) (lf 2056395)) (node (lf 69826975260759) (lf 936849887092932622) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125906229502117) (lf 1116992771199623222) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 9372062976718496792620) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 1130481580922486792) (lf 15369543845) (lf 15369543845)) (node (lf 139105000128748) (lf 7969930297422576746566) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 3020201997) (lf 1117004870861127756) (lf 3020201997) (lf 3020201997)) (node (lf 44535388872717) (lf 9372062977818008420398) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1130531060959739942) (lf 1941613) (lf 1941613)) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 3154436111) (lf 1080981571400237142) (lf 3154436111) (lf 3154436111)) (node (lf 1062962225558880396) (lf 900818887963639860) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091621) (lf 1130531062973005892) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 11437260579116744491030) (lf 92364211748904) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038389123694614) (lf 9372080996614564446262) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913395) (lf 882806691161735176) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282159239) (lf 1116988373153112110) (lf 12282159239) (lf 12282159239)) (node (lf 4362592303) (lf 819749695416352812) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401323098192) (lf 9150548943038434689100) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140204310192311) (lf 12349259798) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 127005875298439) (lf 117660831105088) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933166948361) (lf 9150404811357684154414) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 1130511268005314572) (lf 16577781927) (lf 16577781927)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 385069) (lf 139646433230915) (lf 385069) (lf 385069)) (node (lf 5436465225) (lf 9298122882434240004148) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 1130533262801600592) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 918841537642201128) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651925142) (lf 7896125290236420390952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 117653516173376) (lf 66526963769431) (lf 66526963769431)) (node (lf 13724918087124272316468) (lf 108860778528776) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1548437) (lf 918833285130903604) (lf 1548437) (lf 1548437)) (node (lf 680003) (lf 7527172396562072010796) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1144031961552699470) (lf 1892547) (lf 1892547)) (node (lf 1693419988130267224) (lf 12349390886) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 7046766601) (lf 139648916504640) (lf 7046766601) (lf 7046766601)) (node (lf 119310502125705) (lf 9150485876150976970798) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789404873) (lf 1130522263255973902) (lf 132506789404873) (lf 132506789404873)) (lf 3195173))) (node (node (node (lf 4764803079) (lf 3195245) (lf 4764803079) (lf 4764803079)) (node (lf 3557187603) (lf 774711499179786280) (lf 3557187603) (lf 3557187603)) (node (lf 5839151123) (lf 100062001102902) (lf 5839151123) (lf 5839151123)) (node (lf 132507192058031) (lf 1130538761970434152) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 106505) (lf 94562496806956) (lf 106505) (lf 106505)) (node (lf 1007677) (lf 1116985074618466344) (lf 1007677) (lf 1007677)) (node (lf 761939) (lf 1135039055815114816) (lf 761939) (lf 761939)) (node (lf 16443547829) (lf 936849886958714892) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351717) (lf 100066497396790) (lf 1351717) (lf 1351717)) (node (lf 13758931077) (lf 8855401020266358947884) (lf 13758931077) (lf 13758931077)) (node (lf 7852564549) (lf 9298239994716249522262) (lf 7852564549) (lf 7852564549)) (node (lf 1024123) (lf 15973417070) (lf 1024123) (lf 1024123))) (node (node (lf 1400875) (lf 1135017070347386952) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 8855401021365870575662) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063144) (lf 1130534358420930582) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3277175) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517816152213) (lf 9150368779262130241576) (lf 99517816152213) (lf 99517816152213)) (node (lf 118761350267028) (lf 1080963973643878454) (lf 118761350267028) (lf 118761350267028)) (node (lf 7584211025) (lf 7674485120582419595272) (lf 7584211025) (lf 7584211025))) (node (node (lf 12147925139) (lf 1144021519279570988) (lf 12147925139) (lf 12147925139)) (node (lf 2056363) (lf 9150368781461153497132) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 9371909869724328706120) (lf 8389369933) (lf 8389369933)) (node (lf 69826975031351) (lf 107761669537806) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412490009117514285188) (lf 1144014369366499382) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 7379508373079091216430) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 138001058430984) (lf 7986815079) (lf 7986815079)) (node (lf 2089087) (lf 118760544075846) (lf 2089087) (lf 2089087))) (node (node (lf 90673421238057828838834188) (lf 1144026468625399884) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827885064449117683724) (lf 819754093462863924) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 59930564993069) (lf 1130538757541249062) (lf 59930564993069) (lf 59930564993069)) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 131403384971431) (lf 1135024762163740739) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806735) (lf 918833286473154612) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091565) (lf 1130538759554515012) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624500363) (lf 3473791) (lf 13624500363) (lf 13624500363)) (node (lf 11437512784544503480342) (lf 1116985074618204200) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804250415255) (lf 109957605818432) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880275) (lf 1044936277747367944) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675913) (lf 1135002771931029550) (lf 1543675913) (lf 1543675913)) (node (lf 8523341871) (lf 9150404810258172526636) (lf 8523341871) (lf 8523341871)) (node (lf 942183) (lf 1117004865827766348) (lf 942183) (lf 942183)) (node (lf 9372063017957968232630) (lf 118757322850326) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8486322021408760414342) (lf 13087014976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 918829986595995694) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 1130531059214909452) (lf 62129454227529) (lf 62129454227529)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 925743) (lf 1117024662070427760) (lf 925743) (lf 925743)) (node (lf 5436448841) (lf 1135006070466150452) (lf 5436448841) (lf 5436448841)) (node (lf 69826438324303) (lf 13959299099) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5301723147) (lf 1080956277062172707) (lf 5301723147) (lf 5301723147)) (node (lf 101717107974313) (lf 9298077839840896450600) (lf 101717107974313) (lf 101717107974313)) (node (lf 8120901719) (lf 138546787237952) (lf 8120901719) (lf 8120901719)) (node (lf 16980549875) (lf 8560262102494514708488) (lf 16980549875) (lf 16980549875))) (node (node (lf 1564823) (lf 963877534721294388) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 918828888426643500) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 139646433230926) (lf 1925283) (lf 1925283)) (node (lf 136905775456441) (lf 891820490707484740) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101716168335497) (lf 109956397858883) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455598217) (lf 918829987938271278) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 1130537656418992142) (lf 128108608430249) (lf 128108608430249)) (lf 3326245))) (node (node (node (lf 4764917767) (lf 3211631) (lf 4764917767) (lf 4764917767)) (node (lf 12282388627) (lf 8855211866882985787432) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1144014369366474806) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374758) (lf 16846258284) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1225023080049508360) (lf 94568939520044) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1007679) (lf 9298239969427482083368) (lf 1007679) (lf 1007679)) (node (lf 778267) (lf 1144052852273938496) (lf 778267) (lf 778267)) (node (lf 66528440377431) (lf 7305793435686459179020) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 88255274414891845003001860) (lf 100060793167926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834057990151) (lf 1080958476085887020) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 1135039055815114848) (lf 16443580645) (lf 16443580645)) (node (lf 2056435) (lf 8560181070686570725444) (lf 2056435) (lf 2056435))) (node (node (lf 15772000427) (lf 112163272900684) (lf 15772000427) (lf 15772000427)) (node (lf 7181279307) (lf 1080959575597514798) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052578913616040) (lf 1130494776941264932) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506487))) (node (node (node (lf 335881) (lf 3449251) (lf 335881) (lf 335881)) (node (lf 134702591025317) (lf 7896017203845363302440) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 963870382258569270) (lf 1761367) (lf 1761367)) (node (lf 7584161873) (lf 7674512142180183867400) (lf 7584161873) (lf 7584161873))) (node (node (lf 1220741) (lf 95668450885678) (lf 1220741) (lf 1220741)) (node (lf 8389140541) (lf 810742495222071340) (lf 8389140541) (lf 8389140541)) (node (lf 8523620447) (lf 9372026963314640552008) (lf 8523620447) (lf 8523620447)) (node (lf 136905775538359) (lf 118756785979406) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 88859811120685952419553314) (lf 109964249595968) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259987013) (lf 810743596881182766) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 1130522262853320712) (lf 7449927719) (lf 7449927719)) (node (lf 14093884496544365527102) (lf 118761215164496) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 103915460010125) (lf 131948912164931) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 9297978767246163886132) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792429645) (lf 138002669437008) (lf 68726792429645) (lf 68726792429645)) (lf 3293509)))) (node (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 131948912312387) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 9371864822732938641460) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307497500845) (lf 1130531063107223622) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3020005381) (lf 774711505823563816) (lf 3020005381) (lf 3020005381)) (node (lf 101717107859607) (lf 900812289685913640) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 1144024264971190336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727597867123) (lf 7305793433487435923464) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 153933104447496) (lf 1144021519413788718) (lf 153933104447496) (lf 153933104447496)) (node (lf 1564847) (lf 918828887084367916) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 9372026965513663807564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2039929) (lf 1044936279626416164) (lf 2039929) (lf 2039929))) (node (node (lf 22542605918217) (lf 136350381572160) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 1080959575597252654) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 1130538755796418572) (lf 62129453998121) (lf 62129453998121)) (lf 3391763))) (node (node (node (lf 11074117765) (lf 3309923) (lf 11074117765) (lf 11074117765)) (node (lf 925741) (lf 1135043453861691459) (lf 925741) (lf 925741)) (node (lf 6510223433) (lf 9372026952319524274228) (lf 6510223433) (lf 6510223433)) (node (lf 69826438291503) (lf 1130533263338471512) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745222791) (lf 1135014319756378152) (lf 11745222791) (lf 11745222791)) (node (lf 101717040857256) (lf 1080956277062484008) (lf 101717040857256) (lf 101717040857256)) (node (lf 8120901705) (lf 1117010363385823296) (lf 8120901705) (lf 8120901705)) (node (lf 16980582645) (lf 130851011411976) (lf 16980582645) (lf 16980582645))) (node (node (lf 14966513807) (lf 1080962874132160564) (lf 14966513807) (lf 14966513807)) (node (lf 97926681079912863791333380) (lf 9371864818334892130348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1135043453861691470) (lf 1876069) (lf 1876069)) (node (lf 136905641107641) (lf 972891881070067792) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 128105521160357) (lf 109957605818435) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668971721) (lf 9371864819434403758126) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 1130531059751780372) (lf 136904835899593) (lf 136904835899593)) (lf 3326247))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 6715398561528040243240) (lf 1482805) (lf 1482805)) (node (lf 16443400389) (lf 9371846809433940754486) (lf 16443400389) (lf 16443400389)) (node (lf 1144046262788341934) (lf 1130538762775740532) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013723795) (lf 1116987273641295907) (lf 12013723795) (lf 12013723795)) (node (lf 1548467) (lf 6641611587432091074604) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 963880277192065096) (lf 1827019) (lf 1827019)) (node (lf 69827109511223) (lf 7674512145478718750734) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 99517145063557) (lf 107214598307894) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023060679) (lf 9150666019036560490540) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 1144052852273938528) (lf 15906676933) (lf 15906676933)) (node (lf 14020088513050675347516) (lf 114362363281476) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8633859947400709554314) (lf 112163273048140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 9150666020136072118318) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 1130511269750145062) (lf 15906726059) (lf 15906726059)) (lf 3350935))) (node (node (node (lf 92368171745412) (lf 3219847) (lf 92368171745412) (lf 92368171745412)) (node (lf 6936804533563976614036) (lf 819747495453573160) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003847) (lf 1080963973644025910) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507192074449) (lf 9076473698983914684424) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691175955) (lf 918829992434565166) (lf 3691175955) (lf 3691175955)) (node (lf 12685058221) (lf 7896017206044386557996) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 963882476215320652) (lf 17114587351) (lf 17114587351)) (node (lf 136905775440087) (lf 7674521155976508391444) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 100617059377319) (lf 112163272884288) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 9371756733043346669614) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 1130537656016338952) (lf 16040927463) (lf 16040927463)) (node (lf 1148555360443547838) (lf 134154378182736) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 846771849111306380) (lf 138551552344142) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 98961281515572) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630630988) (lf 138004682702958) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p35375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24060504d828a0844336904ca09341242d250ef80760eec159501789fe405a876d0490b4d3fc60a482a91fe142c60a490b086830ca42a28340a1230cac84850eb86520d02874c14502f542860a290cd042a42820ccc06902920aa40cc50e78a861c9c83b50e582924392848c47b06b93f6e0a29090904f05241508fda9033121c26d881910ee209a872c29f1fb5438e04884e8a1c315142b6866d0b4942c62c790b0a1bf17742744fe383ea0bc224dc06d1fc5126624d8498a1bb1efc28f87df10810eb603583aca03b0ccc035849d06d921fe27b901c909f21fc427486d8a9e1aba42cc86d10b1436e0f5854b07d241fa86cc3710101435e01b8084a1ab076411050d3807602023edc8910fb60b6a868c6910e25433e2aa85db0cf6189a866c57508320d6a865c037010143260a48fdaa18f00dc03f50c585d60882861c03500fd430601a8080a16b0ef485a50bb8662010485d50bf85460b1283fc5d90c010eb62c18333075a41fa85ec32b051a4224851909da13a1ffa85dc40706a1126624c84e8a173082c06050b78de614f241dc04f213d1fde43f883b0a3d065e0a481968f171e2c3fb50b58ab2174a859c5db0c4d42c61508196a15f0ca40148340a15b176c32d50ab88ee42a61458114a14f076c17850a58052423a851c1450afa05ea80ac585202942863ff909d02f1427e195857908f20d7284ec8290f7942563ff90950b41426e26f8408a13314cc3305097a126169a84ac8291095424e8208842a12308440bc508f8652153c1a044a78e2a194c29e44a5894a13742534ff380da3fca846c4510945422e34885630a7941f6146907ca11315e4242835c8567017404242b185620b9415950878aae1cec2e95085806a1c6a841c5570e7a174a83ec14520f942063bf8660a0ff12541b6507d8ae601540bd507b8d221ccc38c436786660d9a1b5c1c3078a021a144c06706d503ee0af80fb050b0a2416f82849fb701b47ed5079960e302417e8af6960f0bdc17982f5160d403e37e900e8c5b051c01f816a8c5318b42918628a0ef15c42d350758ace05ca230c46109d141ce34886d0a0e31a44837c5630da10a7608480df050e0b0214cc29d05320bc2836c319055541ae21a8441087a34020aac143005607b40aa506981f20a0a38dc08d01611c5e38b852d0e35419e0a481998b1e0662832c0c103aa023410350638be23dea830c501093d417e149905d912a1f4e43b87d2a0b71c5438982a909411a6e229869a90cb21fc43250598296075401150578416196a82ac0150a79414e2be835b86560d6a828c32b00b20d723d9c7b310d3216c434504f8292162c29e504d8b4a412e0bc90498cbe210a823c39706fa35ca822c43319c5220e29e87570d2e13a23c8c8830f2220b42844875910e1cac3c9c79310e90cfe194833ea0871eb4820c87d0ff540fe0a181548ebf1d3c3af503d80ba020281dc1c7039a060404050398e9e0bec3af46938eae1a4a81bc3290a8a0e2419f46938d2613a281ac545071a169a819c6cd0ed140c61ea84eb07d940be28183230f0140b61a2840aa0571d5427f870f0efd40a636486b70a79409e3a886dd0ee1409617e85fd0ec50fce41988350fd10fbe1f784d107e5408e3a986bf0ed9408621886311ef91dae3a987690ed61a442ae853c8113051c01c856504ee06f40b840878112001c043501f8bc20f821b7c06b06dd4076285877720373e644155019905e1e9e43b87a686df0ccc24e858d06dd405e1908782a02b052414f81b9032d404e336856d0b5140462a38154a01f0c743be500d84b20bc2805c6c70e91402612882aca00f21f442147838eaa1e0a1b4c33306d121ae22884e890ab21f442a478b8f1621aa802c7af1089400e2b3804706a1400641487f68f5f21fc3d74369892a0e9c1b44fff87523ff62c18ff68f6f0374178478f8f1e1eda7fdc4e905c604ca7fcc33306d13fde199836a9fe70ccc7f94f9f8ac2189a3aec74f0eb920567cf88149feb1d540cc858b0b1e1e0a7f9c59106d53fc62c781969fdf05240cc480f901e22444154fed81ee03c40114feb8a661b427f4c1d3044d3f9e199836e9fcb3f642854fe3866616441b74fe1829216440cc4fdf88a211ca428c891101d1f3643688508f2f1e5c3e64fdd8ea61daa3f8c87f0fe13f6e2c88196902f224440b47958f2a20523e0c8850f813f667cd882c9faf3f4c247481d906a20727eac79310313f4e40e88350fad3f463fb88290f691df63aa877c9f9f1fc443f88449f9b1a9c17d87609f97176c3124fc98f9621dc443488f911e22443e34fc783a6088a2ebc1d30c3e057410045d58baa14842eb4fc58a5a14cc32b4fc38a42148c32b4fc18136179c7da4fbf8b0e1c5242fc79510bd3ef63a884fd0c621dc27ddc2cb05253ee6175822a9f6f052c0a682f09f6b074c1024b33848e08ec5994fb38ea60c1c310876c9f473e8c1924fb182b20bfc0ff4faf8fc61f2644287c89f5b0cd419b84e89f5709ac7d34fa984a23e9e0e982ff05e13e9607381229f473e6c3f14fa1889613a241cc24d0525197e43e87b88cbb1974295865e8fd71e5c3f547878f0e20e428f4f9f90c2225a7cec45108e13e6e44288829f3322444474f9783a63e5617f82009f27147c421887d10713e4644788910fc13e3e2188f8d89ea142a287c3db0811143628784cd0a19) (ReplayFast.packedGroup 6 0x47ae1288282a3d306141554fd39fa60a4a8f3c7df07d54176149905d0ee9479612691c185f647043b041938b16064a8f1c851083d47867cc8776a3bf095c8eec45501c9476e3188776a3b31b743ba51d7a17611ba8eac1590501474e22884a0a3a30f5420f51cf80ca008a8e6c88b101a14128e5c4af0a19472640a841aa38f13f41ea91bea38b190c3bb51c38dbe1bbc6a651c19f92099a8dfc777102a107a8dec28723770bac10051b9883e20543bc51b78e5646d63c98894a367117427451b18dde1dd28d7c107052546b618a91ab8dbe1dd28d4c81d1131469e2c690fa8fbf1f7c44551a58aca05b28d1c3e109d14686444880b07e1467e2ae86d10a66188a0b5c04302d546760bf82208057154c015519b8ab6466601c816e9feb0ec47fa51978afa05e28cac0dd04b9464e38f8510a1cf01948735191843e03028c7c3230efd463603390f6a31719fc2e851898ace0ecc437502580ca40928c3c03f02dd45e60219178a30b154c89a41b5836a05c28c1c69504b946060ca8fa9032d45fe034829f032d45f6021856504fa05c28bdc091203d45462a3856d0cda454401550e5836243928b5c39f10dd0ed62ac83b510df01044375143836a450a7edc55922d515de2bb8fdaa2f306fc2ad917784ea05c28bac06b1ff90ea62c183a8a2e70f6c2f2517184a20aba8b7c063217145b63a083bf0ba90ea61d48288a2d70e8c1a851698b2206520fbc27303ed43c68788080a2cf19dc1be85a4a2cb11dc2655163867e3f3c2d2402b8056079c81f5161878a00e40e082b2a2bf15940b8500580660ddc0ab900520ed45761288319055d456e2908ff6a2b300e404251578a4205ba8aac2ff1f69454e2ad816ea2a31ebc42285a4a29f1fe43c78156a29b01642be8fdaa29701741de808083ef07dc0b5514988f60dec1ae5147807202028a2c553207e3f4487551438b0a156c0cb819502e23ea40b751418ace05c289fc3c1010d44f602f90c2a277159c0b7513980c23ff289bc03900fd44d601990eaa26715cc0d38178a153197c85c9075003242a2898c57d00b208442099026a17315f402c865f217205e2873c21f0b163fba812c21f204940de8739036a25f0c6c157509180ae4242896c5090f0a20b2895c2590a9944a60ed853ca24f3f3c2885125908a168284ad09506b5448e7e785a0a063161c81851218fe20cea88fc06100fd447618e82f0a23715043389094a233157c31151178a8219c42d050f58a8a43d288ac0f301c940de0169036a227083c0bc511185ba0ad2887c5810e6e174a886c031211d3c7e0dd805f01053c6e2c0873121a116ae12b80e48b533c7c0d28f1a8a2316ac28885a8a217210c2d0510980c23fe27fac0611fe9441e2818140a20b0f7404c510385d60ad2880c7890f7943b639d8472a1cf3f3c84550dba116151401890bd908a1fc487550a18ae20d6a84ec051041e15cc0bc508b8a8a1692844c7210b45416e829904da13a41d281bc3e7206d412e3a686910e95409e8139052a0670d4423950319f8a1c4a813c8010f7e05e2812c58b032940462c8836c9feb160c1b6429d81b60a72253c587094d3f362c7905a912315cc82648858ae6412a43ec575214121de0a48ff490df0cc487642a980d20aa2430c38121cd216e33490da90830cc4845483f80b242f241ec32b211120d60a1901090671d3c81248298ea640ca412c4fb204d208e21390308ecb1d3c3b241538286054a0abc14302ad0cee194833a867b0ca419e434386520d0a0bec14502f90d76195835c82f305140bc4177828a05da3b9c7510ee51de63a887788eeb1d443ba47718ea21dc23f6c74f1f991d863a787608ec71d3c3b147778ea21dda1a0c38d0681022e3f6808a8fb31fb43ec47ab8fda1eaa3cec7ed0f39203641a88328fbf20d440647a9906a1ea23c6c7df0f191f163ef87c48f1320a43c447ff90521ffa405c8611015200e43088028f3721843cd47cb90ee1f2a3c2c8850f090b6e44282da81b3221406c4807910a201a26dc89109b51f3e44887ce8fbb216c437400590fa001228fc8410a3d1e7e41f851e8f3320f428f44db9046136a3c2c82509b50b6e3ee82da81b31e7c06c408b8f32022a002c78500091e263c480048f1b1e3400250cd80a64332851c05d218541d602c90a290770e0c41d428986660a2234dc14720e915363ab869a82ab15340aa505380b2414a80fc335203d0da6035836883bf052c0ef477b8eaa1dea3bfc7550efd1e063aa8780832b05240ca41938292064a1f0c33507c105ce0a3817282e3051c0b8416d828e05b20b7c14702dd06460a481908bcb1d642f247698ea61da23b3c7530ecd0db6199836c84bb053412e416b828e05aa3b6c7530ed90d4619883509fe301a47f8501d8b1a407280ac069202940ae18e902aa05f1d548174fe180da3f82801c331200543b62018350a12f0bac17382ac86b315c4195909706b108260db90e482f715cc0a290ed02f5080e10182e1041143fe1d28ff6a1fb19942d050fb80c23fda1a0c031068141360d2904ca1f3018487bc5891fed43d62b790ed20f9401e2ed86228f7315c43dc900720ed42ee2af90baa157017403f4fa986323ea2154c0db05511fee02f81b721611efe3ef87be8f73051419587b90ff605ec855835c85530aa408a504b834a05148098211209543ce02d8080a1e3)) (q (ReplayFast.packedGroup 6 0x194419082f703a63f1c53c87e31f3606d49828c16836b074c7e38939127a13bc3b0869d060a3ed410080a9239e04b40da84550d0e11cc1d9847094f30c94186824117e605fc53c5063888e418a98dc0a323fb10ac8fe531983ae45ca98bc12d081d4ba626492e8a62b4c1c9848c030ca20c842f382f7048208ec53c8b010c323f1c60b817f09de2fcc989c76326230c347d1530f8fd60c92986c23b16014c2e2e48686a61308d45bb53079806091c6195305860a02bc1025303860a02bc7da53018dfa463a97fc62f205d4bf632886849f2f3e5c61c52fb86360bc297cc159256609fa7cbcd5f19960bdc5188a2d1f2e4be46ac92fb0fc6090411a823b15a62f745ae86070c264b241858324a5f7179c66582f71f361d8c2778d190c3208ec5ae52f9848e332a7cbcf9719954bde17f815925660a1a97ad2470e2d4bce17f80f925e302bc09952118be24842977c4c901f24ba2976c1d923394bae94d86849f2f090411a823b15a62f745ae81591f2d4ba61a28474a5cf091c6ac52e589921d3293cc30124f14b8e07c8284a5c314f437b818b05594b7e0b0853c8e0301dc09246f78dee1c0429e512f84a244ba96ec15903994b6e17f816725b3074c100529b8c96193c29e487f8ea221fa891c39922454a0e2b99282a4b30bdc92c5221866a4882802c5532009459e2b89166a06f0e2481b52798d8e49e28f6c31723d943f62b690fca533150c94d45518aa24a62920c4272481498e2ac9262a3ab0bfc8ea5151835645428a4c057229145160199144a227014488940d982520362045c12b011546c618a91b0a56b0c0c95a528580c24a128cbc059232d48161c790a4a13b0bf490241b58ab606d20fbc03f03ed20f60d2909c8c8f015c41e4419883219a42ba82130bb2191a952c5612549037613880dca277011c89d519b8382466a808c06d20211a6e023869aa5af0c8432a81831f8d4b5680190bb03fd4b4e07b8132a4f3094407c9278a0db05fc83651b189f646c2968c6f70e0249722f7c5f50bdd4b3e27b8508a59b03e43638470a597074c18281ff040202a405280230302071c0e2867b00b60892964d2c30a7a1d5c12a8fa6a58f074c3aa83210ca23e9c962c253239d4b0e0c1864f1f8d4b06328902ea57f365427452bd8962143295dc5092573406c3ba519d863246728c7c503231d4ade26784cd06221b748f98774a56b1b043b652b385d60b7c0ac8200a39f088c113808d239d46ee17f82bd02b246ec8ea52b18c320812957c6211fb94ab619086510ef942de23f87848df31be485b52ab8646140c817877f0c9a42da954c27f254f03bc82c51078646441a952c03f03f605ca1fdc3fb09d142f62ae9272852f00a485e4295852e0b4414a52a38bb2191206ec0dd230544ce0269132a2471514852872722454a161d59284a5431fc48c250fd8a8243f289cc3bd22714a7e25f84bd096e33a294ec5890cad4a6e2b787210b4d4a661308156a09341240bc52978e4e169a7e8c5531fa14a562a980332529409e02c90269fa300cc7e8487d80b221f294ad08f04c2453a82bc57d00b2197c82b8178a52700cc2a9903ea0ab005c82a4fd1867e3f4481f50278afa409a948c623015a1892947c3e3251b151419f528b873e4a227f2cfe50ec54a26200900290db00fc944478b8f1621b2944c56103f605ba85ac58121694a1e2c3865aa2db1a048b65285806a020a941c541034e1692940c73f099545a60369168a4ff15542e8527d8066154c93e802aa4d7157c01d83b724d549f67e8833ea4f71ac43b44feb9fd6189293cc2b9050509f6021827ca167157c859527780b22242859c401216549d6027835ca4e7176c82752718ade1c942d3526f82ca07fa936c55f076649ae2008350a4d31afc3b452678f1e147a932c5550d020efc2e6526387721d042e9485390a6400419f485d8ffe2172930cff707470e941d181c890530c0c414525f8c9e3fda92ec6050c2214f292dc55f0aba11b292cc4ed24af3e8c3b152558a021c0c08984a2a4a70c249168fdd0d623e4a928c5c50dfe0d7c32781830b25493e186828f064a1f4c3f2524d8eb21784274524b82160444011450f8886185422884c3068a48ec236850f2051492622884a8a48f1144261846ea48b061c0e4427d84fa48a2921c1d9044d490627591fc9f27183c301853c8d731ae4365853c8bf713dc8d5901b0a1117be2fd85ef1f2548fe27984f7198548f63ca881aa3570c548d5479d8f3a20da91dc5af06be0f1a91cc0ab026548de27184df094548d62248410a4673d7475983791ed142ce33e90b2a4631afc916522f82fe08927c9cf930b4948b61848768a45745ec2744fc989de468490242699f9209a2914c56502e5489e19082298df613fc3bf422584520b9c112483389d6473441952258c2a1022911c17f05614876328921ca443008c29b83e0a43f425c111521d86421e0290dc4ed0fd9486622c80e4a42f01940c8521589ce0bc2909c56102dd48462778762a41f1a648ca416d8ac205b2906c6fd0efd482e3198772a41305fc11152078aca15843b651ab89ee46aa902c5fd09de1d92901c3091fb948062778832a3ff0b4413351fd87aa0fc28fdc6c10ed147e60c4906ca3ef184c303853ca3b313ec8ec51f586221dd28edc4fd23b547ce8d4848aa3e3203443c51ef86a6127a8f6c6330eed) (ReplayFast.packedGroup 6 0x3d4077852f004641649e052f7a7ae0c4417b8fa327ae0c4453582f727b20c943f08f99046a2e2c5ec91ad099a03e497b53d794d6056417f825f036a4f5c15e85c72726073402f808127b702a401b8fb105d609fa9ebca6b27ae4f6615b82ff02b2094407c827ea7af097c0da934114d60bdc19287e30fca3e6c3d3823517562f6403c84bf024e039c97992f709de2eda97bc7630ec2179c34e92f6a7ab1ba4376910b8f0e442a9e9c45125994f4674381a11d754f0e128939d1f521d5c9e153cf8632074c17f8159056e05fc1008fc70cf6071a9e6c30d06491ece3d986ae90ef140c1918876a7970bdc3b053c98e1e1e0a9e3c6c124594ece0c185b1276608929e2c6172569482e36f920aa78709447d483190eb24b829e0c0a51f6145ce3029172a77f060c11153bd81863a729ddc6550ca64d6a9dcc6c502c20a129dbc61904054aae817864925554ed62158d30a76742140e553b18da61e0a9d7cfad0ed54eb60af827ea6db0c8432a82230b1e4c5243bc87726da4c529d5c6151fb94ea631786d32629471627e91c4a74f13343ba53a5a61e226a962c2e505d64b129d1c5c70d094e860a6935ea55b074c1908651255a4d3c2c78fc6a73f1d640eb82f0a73b0bfc0b386c505014e6e31786868107016c041537585fe05649ba53998da6463a9cbc42f06aa10729cac6850d161864222537584fe0a14959869d26e94e4e2e38159038d4e467cd8762a71f094c7d35365817e4d928eec25301de47729c6d2010fbf1f7c98d538b81ea48e29c2c1c700be0732851d0a302814dce0599106a63b02a401141b59f2e06d414e931d26e64e149a153898d3a1d829c3c345248d1e2e34787210f154e169c2902f0c9a0c8c3aa82ff05e2075c7db8503231e4e2434886cf270d4e268ea8a6aa70f3eb429e5385a05e0bac326864904aa0c8c3aa82ff1f6e140c7d6853d23ee059c100522b815e48aa9c1c06903294e06221902ca6ff0304883537d81de03d4011537b8d3a1caa9bcc34508214dde89d8474a0d30c0483453758bce1d7a9b9d31d25823e5a98dc4ef0bfa4c6a98ed31d26dd4dc617f82eb04de07fa43bc19910ee0194883536f846a091c5eb536da1ce21dc0348140a6d7041c091536985d60b84894536785d60b841405365817a008a98ecf97036a0a7498e8b568f171e2c886536385020a0c021816ea6c3103c1d9840ca63b4c7481750178df6405a9afc25300454c7698e83210eaa4d7c30f9360a6bf194c32a935ea6c3074c17f80af1f4e081c1378132a6bf0c843aa935b048e28829aec6530caa0c843aa935b85fe3e9c7db82550a794c7632981d305fe4c74311855d02ce0a14991c12d03fd0a760da8f9704d60a7499192c126b116ee2dd868ca6b32c941178b9ca6af21b414353558f4e049253cc70d14f14d4e0c080bf04494d46225848a94ab090411d8a54a69f088c4208226a69b0f6c1ee81dea69701041e851299f6e44a417853239f2e06d4135829d26464d0e11a823b15d54d061879340a6473e5c0da92c104d53eae03290b0908301940cb429d90823eac8178993132e184c30392ab05393eae420902f1326265c7d59107217f1d54191932103aa1934324918f26460a8c85f8159040604b405492f7249641ea7d5cfab173a4d2c34685c926854d2e7d583230eaa4c840ea80c100ca016c33f9347269305640e45347973a4d0e1198a92a647463c3aa832326420bac17f92ab0e66059c143812d040521064209322a6830c345c54841a05e4d0c14ec64d0ca219f433d82ff0eaa0c8c8c78fb72682441c15190bf06de06640ac81c900f621041e3849720f60a7408a48418546181c198884123ee0a743828114a6830c8c8c7864d0ca219ec309934121ce0b140ac81c900f60304049808d1f614d1612a82f0a687193433e867b05fe1d54191918f1f6e1bcc39c91f7266f0cc419983c6a65b14942908718a6473eac9919337265a16ec2e485af0a060c8c3c190bf02820b149a0c2ff0eaa094438382f103aa075c82a80c0a65b3eac3438443265a3eac535533f82ce080a99ecfad20b14cde7d5864d0c921d542818323231e4cdc2dd85c9264242fc0ea81410182415438382c4a66f1a342218fab14d64cb615b823505ee2e2c5db830d09de0c943f18f9b0ec21a74994c0f925ed3eae17f87550642074c7d58200a6470af42e292fd14d54c2600c811494d7090411a8a6a84d74ca4662826b047e2c92135d32906e24c2499b826b265a183499153398d2e14f2996ccc504d6329421e8b9d198a32c422386351efa176c943918e84d73314658843506421d547d3825504d63ea40f08993132e091499693392677101422353399e4a45148c7902f1ebe157c2535309a6524c246628ca5087a33148318ca4a66f331415e9335848a2a4a999c3d1078e01847f3419180be0642998c05b220d4ca69948b570bce4cbe17b8755046a091c5668bd7056e0c8463f932d061a0c943f18f9b0ec613bc995532d83a60bfc7d581fea65702bc68a5329a63a2d5a993c34508114c9604981de96af091c11d8b56a647463c943902ea6430bfc100931f84d60bc298ec2ff046a091c5668bd702b24b6298ac5030ef54c3607c8132a6130bfc057813304ea080a983c6550a792b361208247159906d67cb8c3718064c540da4a798e0e14f20dacc03186e3e5c9839309261a))) (q (q (ReplayFast.packedGroup 6 0x3a049b24ef7836a332c627831504d605d414e81d327c6331454282270c5e3bdc66386df0ee6224c44a8f9b0fa64ffc16582909def0a740e981b51996313c18a8cc5150a089c13593350b16264c4cb81d305fe05640c082010bb64c749ce8efc950b0a740da8cb10c6210d4937459f9c0e3ea2135c29d03a608847e38fef036a264c4cb93e305fe02fc9ba90bf1962331421a8ef70eaa4db41358a85271e4c847fb8c970892059c2aa855f26ca07fc01a81c92466167c5494ef7932e264c7e3937503a608843178ccb0cae49bc2c38ef7062a4d94627825302120ad27f7c29d03a608847e381b51326265c17f80bf017a3fbc3aa8a85271e059c9b2820103fe00f42ae94009fdf06d44cb8993053a3f1c9ba8cc503a6088465884350c5e332c7e1926f062a313c12882ad0b0e3fba937ccb109fa02cc4c9899705fe46fc1ea8ca525e203d40779364a3030f0c04350bf8eb2176c990506783a60bfc0ac92c9040131de64086dd18ed3a060b28e809fdf3ea43ab87590a793bf69ad904e9083074c3aa936d1f5246044208069220d3bde295852105fe4a42771c3771d513b7603b8e8d034a3aea74dc2ff24dd3a2612882aa9cf73a6c73d828d1d110a760da8ee3053a2e744cb9347057a0adc0db81b9198e313c43b8ccb0dbe08dc6628ef71dba01940a08cb10a0202ec9ed4edd82920bfc7f79067263a162c7318ec30d0a0bc406781f51db93bde0cc81351dfa0324761469780f212fc092429d836a2e7411981b5173a3b8c5498159057a0adc627829d1dee332c3aa8503231e40bc9988587039208dc66286490b7a19ec82a82030d2e48aa77bc313198e056436f8237198a4bdc663805d00b601ec0a08c971962140425f80bb09963bda14ec1b515263b8c0ac8b9d1326265c9f182ff04be4c74953829d19961d5481782f103aa502c0e48237198a4dfc33d90bea8170bfca0552a795260adc6278313057a331c0ac86df046e331495392f7839216542e48c97097e1cb43c98079112a3a341088772a54f331454982b7189e0af466386df132e264c98e831302b20bfc0e192f7254e4bc41438ca50d3a13bca05940da81a4714658540d912622547cd87930eba1cac2f384ab096e1a3465d83b708a211ba953c037254d4bde17892f71be2398c2c382111cb9502e040803526194cc602e9330a63b0bac129931ca81310f41f84e798236046473c54079cea083c74653ef819e3682997c0c91b754aa67cc91b09dc706d417f899713264cbc9a381591dc609440c2827f01ea4aa2771c1b5173a313c997934702b221dc7718ccb039a16147f7806500d205042808cb1197602ec3778237198a171c9edc7171df94cbe0da932f189e09441558993132e4fba997c1b5173a4cbc0ac81c51dc74f6c0da8993132e4aa402d807b00c201740a08c970a0232c465d80bb06aa041c77152a982b20bfc954532f836a4d1a954d32f1f620bac95454058b6214f2a01c5810f05500617f8285050605949af53db82b20bfc9ed4e739ce632c29e8c07727a23a329ffd21125e632929fec2f109ce02629fdc5810e294ec631793b0a7f30c5c8ec53f780ee360a9fac6431a614fce13782f0a7e3039427282f09ce7190c05d8e72a7df043c08482ff27da416401182f1014a139c09a8098a7db0bfc0b280f504fd4fae12886fd05594fa62c484a4a65f02a499753e780f2325a9f2c05d02294f8e0da8cc8a7c300d40ff526fa4de01fa9efc6d30ef14a460b28201252207fa9ecc05b02814f5e0058114a7a7062c11153c3844e08842c593bb80be065a937d0c324dd4dd6963864b0c9e4a6c9adc75726b54cbe17f812d014a4d7c13f531d9f62029498e52f784020bc43ab91f6a5934b1c30392c8a5b71d5c29e52c5839a071c02f9066a3d3026c986503ba73e14f437b818705593e8e08791e891630a4c3e787a2836b22c40da82471aad2a1619093ba836b4b6c0e982f705fe06d41888fa3064a1f843f18f991f364bdc0ac82bd056e08044af85e715093e8e0da831105ee3e8c97b41b5a5b6074c45882ff036a4bdc0ac82010bce091c9978d58836b097c0da92db03a622c417f92f702b208047d880af015240ec2aa86230a6a14dc29585db0b9a4b1436391d4a5ef22c456652db91624dba513c24b050d257e17f92f1015e09d40ff48b185fe4bdc0e988b1144e28ac963895f02b20804303831f25914b5618f8fa6a58f184c96d495f9162090456848b1a5ee074c12f82f7116205647d880a912be0af42e3903b036a0c447d1cfa301f24dd24afd2f703a60bfc45881590402179c7d880af279e0bdc4af8311064a1f843f18f991f362a163b184cd09de1dd463186df1a2d257e97b88b1279e074c7d880a9015e0bfc0ac820104be06d496a895f061a0bdc7d18a8492bf257c4ad92c719092a1617f82010bce1d7c07c869d08e611d422884ca91634bdc12093d7062222c445a82f7064a1f847cc93d927be2a1415c93c2950b074c54291b1158a0c7c9a785ad27a64e562639394a7bf0c4445888b503a60bfc56791d901f24c3456280a501524b14228831f249603948e753d784824bdc0e98ad30eaa3ea49eb53dd815207fa9ecc62f0eee13f455e53d7863e19449b6934ea5ef4bdc11a8bdaa7831c0c08982aea5ef0bdc535815927ae0c4497b82bd0b8e4e4c0e6805f1f4605249ec93751fde) (ReplayFast.packedGroup 6 0xfc8af5429866e0cc42364d5d807e00f413f4c779aba31dc6424d5da85235743728d4aa8531b7c3778d46a84f3b3c74980c31dcd509618891daa60f194c98353d7a8324f5c058542388563b9aa10cef11db2030c758541f8506010c140541d8b0e08929dac45309d141ae83593b51a29506600880070161505e38b8f52a77b3b549de8eeaa8230c0c366876c832720a40c95385881e138c239535589ba0502761c6dd1d854bd6267848aa4df076405391049f2f12d465d43b183ca1d7a138c3b11e79064e0c982711f2e0adca0b4f97832650449c281931f2e4b04a094f97a4de506412f8f9703264bd411d941ca5eb0354a098b25189e4f9c66386df01f232c49c68ca508860d1497a8f80a4df50649c2819328264b04a08819306024e14a0e823b132e264c6278ccb19624d549c6930d194a4db4053924b24dd50765928b1316ba2d645a182f728370c4427e83251f2246b2a0cc19304e20af4a0b526f863e14040a080bf017a4db4937802301de4862a0bca5527674ecc59254158a6614ac38c4a93868a11ba138ca9304e147e608791f8952709449c28193152608ec52a88db11ae5052549c251164a265c4c9823915265056836934f1f4604d408492ed004509c6138819328272d5c592823f19891f7e3ef8cb0a81f15743124271832650449c292c104e149be12982ed029a4db47d69364a13b1cac3ec887a84e34e14937814d032609c484e862f0c96193ca0a823b132e4a9c9d9c23915254276138926f04a60bac0a6940f270a064c11393b3270a064c11d909ca767094c0a688db26ca03d4142815f282542761138b25132e32c49b2936d0fbf4e346524271a70a49bc12a814d281e064c36382710c5e505411d89970d9e4a6a138c2710d3a4e141758253049605341808193044e088c9d987df02ea236c58982f7249e4d94782930d022e00d474e47df84a60534592899719624d949b68ca50fbe4272937c19324de50465ad823b199149be93792c1270949bea078301270a064c937862f0c9e505483486cf0d765042937d40f06024e140c99417050604b493785390a4e14bca0888daa82f4cd4a07938503264ecc46d9416a76708ec1808c4f1996331c36f8e071ea608e438b86910e2a2a4c986850108a216c49d984e907fe1a12a0bd40d06022c4c5ae8b591c0e1b7c99082f11ea64d4c9a781d90e2e008c92591dca82b2c945898b5d16860c3417b84fd28174e943bb526f86020a040a3828301de03d49c2819326ca490c1128023030201a4937913b0282137c20794130472502aa09ca5516495046a08823b132d5046853853d0476264aa07c31f270950360a581490445502e55e938d15614c86180930d01f24c82a01c07b0395500613f931d02dd4ffe2b08624a7c7060c11252e18dde1de235ac2510d8a1ad497050a78eb2429a9f0c45109860d1423653db821e042401153c1a75a01a411053458eae4d129d7c03d007e0a129d6c2270442162c0cb53959f6e1292458c8b102494d5665d93632362041c9aa8894894b480c25285db205d4e2e7ee860909494e160c992c8a3d30c048f4537f806a04ca9bad33101014db6180938aa18f431c8618132a6c7331c25b8cbaa35f1b948d7535b88a211cc23884c3217546a68d48486a69f0c0407a93aca68f1b34834534386364f0299ec10723e54cd63639068a5231b1c9485321a63a461c13f520d863a483298ec27f0aca0a0a97dc42b086e338297bc69d0e99381670287da9f470c6c7d152df84a24bea964d34326b14a9e07c9069050a095496f529181f23e72937c2810ac24d8a90bc6150ed9482e2b08fcaa2e701dc0934f9d898a3e723b9c6d30ee542fe02d807ea0cf14040a04fef8dfa0aba7f1c3130fb53eae27c8851102e3e9e20f84d909153bf6280811302813bde2c687149d3719248b94e8189ca11ba068c0d11cd939fe0529385004539e62818fac9ce715fca014acd8c2e480a542cacd152609146624a6b8272043c084933c92bf1e9c093484789fa46fa420c7cd108d1ca62808a088b3f016c02f8220894b1d4c8c7902f0a06161c9d7429d94d64d1a136c75305fe48b4901827904da3f8c099429b85fe05949ee426b8a5e14d432b41b585fe05949f04193905209ac18f826b064609ac17382e527c606d466584a502ea0a7414d8c4f0326056415e81b7198e1b7c17f82010bce07fc4af812d194a0a1c277869d0eba220444387cf0f26167c14a419399962e745498193242e064403b8e728b3f1a7413c8e790e5512960da8ccb173a09ac18582e705ca4f8c17f831b189e0a749a38159057a3ec41008cc7025a257c2f386df050e329434e84ef0eba22044438f990f26482c3958729198a12fc2ca8c97281a072214ec1b504d60b9c17282ff268e05647d8812d04fd09ae0da829d04d621042cf826b036a0a740e984a5056e062474d8a9327ee3ea2252c59f04d606d44c98997053a074c252858b217e4dd432b44a5836a332c0da829d03a6089c1358065189e0c542cf8993132e2a14662906721924d3c7d58585058a264c4cb90671526074c1138e9b00ee04d473f8cbb272a129273fc6ef020e39fa2cfc1b5053a09ac2cf88418eaa264c4cb88411f4e060498e459f853a167c0da826b1326265c14e81d31dee419c9ba934f044e06342c28a931326265c0e98e9b00ee35bc74b938f0356)) (q (ReplayFast.packedGroup 6 0x40a222ec17f2406180c18493ab245a1d4c18c868b245e088c22280bd05d604d41f0813d056a13a43b5845508ba118c22f858d26ca4dfc1e6470984d210d438486051996064c6018cc719921a9c18c817f1dfa16f42e481c3192e4f9c76084bf0da252ac75c86912502044c15a4efd82fe32c427e81931806331c35382fb0632264c4cb903b05a246d42f390391102221c4448f9910a21f2c3c9879b04ca4d8c0898efd016646fc317864f0ee24fd43698ca5056a096492e51bf82fe053c0e4807128161a2c592842503ce035a8dac17f20760b4465884fd198e1a9c17d83190d0a1a34317864f236a110c65284ef271a1fb45928887060a4b643e59444a36b331c64b84bf236a1b4c36e8cbb0a02044c77e8289249146d639591b50ee140ee65884fd198e1a9c17d83192076179c81c8881110e3e643c987770eea4d8c31786d30226433e8818222a07713f4342868d0c5e10943bb8893112a225c7cd87930f2a1d849b184d11dfa02cc20f47098c0a0c640bf8993132e064c3848309245a480c9d586170c06514c2d890cf0ed6487a384c605198e064c6018cc90d4e05fc7a8945528a118165358709173a517466581931806331c66486a7173a0c6c30285bd0b9206e40e193e71d82501c36894ab026a1a4415a46058326300c66386a705f618145ce47098e1229ae901861725911c265ce945d1996064c5ce831b14d616f42e48c971806331c66486a727ce12fc7a88e9d1e921b44a5581bb09961c241564a6b9806331c66486a705f6181665880bb0c8613f48e288931f361d7c3b085e709a21a3421291be886b0aec13485c71326265c0c9843502fe0c640e581c7007218140e9940b02ba088432580bd292918162e382bb02fe072c0e380390632264c4cb922902e61d342b0868d078240f42da82eb04ae4d94110443584d210d496483050576171c4c989970c0a181c30986f70e8a1d2c535825923ee061c26481cb038e0ac401c903c94d70c6c15d8993132e1acc81d46058636171c342868d0c0a0aec2e382eb04b2081410080a9014a0574a4c818528061112302c31b05764e7c330852d28f910d615d85c71326265c0c98a6b25a2186430286110e8a10d429e825929a529ae18d82bb1326265c96480af260a02b410182eb05de075c535815d0dee0abaa69c99713264b4418d82bb055a061c359925ca90312fc09353bf8c324c1293dc0710249467e32193f4a00f0bec3b24cc5807e04ca2ebc4c9088916d615d906c84d309a491681931996504c2da8c4f0bae331c36f9481063e074c9df888f85823d4a2ebd2030c16264c4cb922d0aba0c243a9927b0a7a520418f81d30306088411182f101ba460c09980e3027a48aa2dac2692826264c4cb83090ea60c6ca4081d305e2467412b80bd017e4d947f680a9026510d615d85b5030e072c0e3803902e509a60c98c03198a3324a09948103a6175c66386a7196210d41348ca5088e17c47bd919f1efd09a618282fb015e4bc498281ff01ce179c0a782690ebd175e66482fb198a332c6588631086a175c65284470be23df47bd8fc3200d175e0e983051326265c05792f10bae4c140ff80e70c1a053ca698c4f286a093444754d385761bdca285363a6c6331a957c307255d49ee183927aa9a318bca0554cf82ba07faa66c30705e1532e15d82aca9934dbca40d4811739531e0ae8202a96f103ca5b840ca98b05740e354058b7a5012a61c6c3288153060ff85db297f158431154bd812a0f82a5dc01900260302a5cc06720c951fe37d947ea96f0d1422454b5a0e211c2a59c4e907fa11ca84ec4b70dca42748d754b1829e179c10154af81ce11caa56c4b726d552ae34a86d0a9533edc1788201292e1a640ae853ca94f056c9b254a581ce098aa51c24d04c9086e0e9821b0306526c8fb540b82fe0c647e352e18622502a82fc31525c21bbc083905ea49f093492754a19dea527e0648eb4a5b70c7c85392db05e152760e5874b09920202a4dc75704b60bc2a4ac2bb2929526615d802304ae40eaa4bc53900420972a4ac6f727b6488a447c88f04c5524e18a84fd286a1dd436f8d54a92313ec27e8d26a91f0bcca3d52e189f64b829b1d3631976523636e872aa9171724342548985f64842a43c5cb1ff952164208600a907051c0a481c6a9034dbc11b8cc4a7eb0f54215841e815b056c056820297af4fd45eb863117854fd631993f4a89f041ca27547f898a4232a3ec521207551ee1888324a8f31f847cc91d8a8ef0cac8804d599ab246c46a25475861a0c4464253bf8d221c547df93bea8e70fec2365471888651be2e4868ca8a7071ca2981caa8db18bc115546b8c5e088aa34c6910e294f2618e93c8a8cf160c29e54658d3a5112a31c6bf0ecd518600380c0a8bf0c6c77e545d861e0c5c665510180b244048cb545ba33a0bac836545988e2515e22a845304b9515634886d10b7a15940e35453807248a2a28c17f212e488c09a919ca89f0c54377905f2361513631786d30ee13fae2ae8feaa897062411042a5854a0882a24c55b02e1511e359854ca88b053c132537988864de2a21ca9309c640b2a20c34d0ad150fe36186b3260d50f60a78202a877093444988950f921f4c3c982670526046439554398bce0802a1bc5210da150d618a91daa8671b4c8fa5431808e4502a17c6c30a7950b610282012857) (q (ReplayFast.packedGroup 6 0xbc2071c2bd2771027e5428193013e463c817858706461d54a0983051f6e038c38482c12992074c32982f129520a9c34c9497220e129c873815d0aaa071a384c09f0eaa0c8ca0983051f6e53240e9919d05e2095c51082470e122f5e0ad93dc944328840b6936481c7027c3aa832328260c147db81930a0640bc8c793010de653240e982f10dda525c07193072456533a3a5c3230eaa0c249ca42a7854e1d2a5abc00928c129ae0b880130a4a0972458cfad267213a235ec61d0d7a1db2441d365250d1dce3aa8fb727151d2e06f86ec8e13265c4c993648ddb1a6412e462d89fa02ec8cf4269a1721eb2106c30525e1027e04f8a8482db0c1405492d282d7140484640ffa34a05b4316869b02d64e1204fc26925ce066c04f820d03261c2437680ff0ee6091c6198c7f05e651ec3f08f990e951dce0e992af0622502c8ce80b3048e18bc68a8d3120d6471a3b2c2f304cd1d2ea498d308e13027c10686ed048e0c1418881931866355c6aa82f328f61a9c3f087e31f323e6c3f6875f099a13bc2f3877726563ed45eb46ed96ae027a106c09f25ce48c404f820d01fe091c0c98c3318fe0bcc9e6824d0fc21f8c7cc87c91f3635640c98c331aae0bcc5ab830503a61bb468a84ef0ec61d842f3869d1f6a04b47ce46ed860a02bc97881ff0d27039c0a782628c0b04d4251446385e60bd4580443584ae16d2106c0ff0576027c1238311032630cc17983250fc23e64a09940b0c5e1dcca2840ffa6de027a056c2f70ec5027e0c98269199610d404f80ff015a0c24916820d24050f66020871a841b064c30b93ab194a180c6278cc70dbe264c4cb82c1041a514c2e485b10d024bec3b58f42841b264c4cb8183205103fe53580ad989e332c66386df1806332435382c11ea63d44a348691286d027e9188269086a08342e381931806313c1268ccb062a264c4cb8cc905f602b4231862f0c9e417c6588cbb098a027c3028ca5085603fc59291f704360f62302c993132e181492e83d98d661d0a04fc19318060934317905f19761314658864f05f6171c18a8993132e1a34212809f194a03fc592830503a64b640ae929b0dea1d0c34a92da81ff0f5427e85fd2636028c4028fc91f321a743bc86d30e85027e346842508864f9c04f93031649027e0c98c03049a18bc82f8cbb1962082c4c98997132a264418f8501013e1b4c3a1870908ae220c251806b24bd027e27e83150ef2225444b87d30f361e54149829101fa03fc0a080b3083e035c21083d9013e4402231ccc90b8e313c4c989970d0a179c6588463060a18643a58ca509de1a4c262821b24a21d0c35991f68d27074c65881931806093418a8cbb0dde041c14987d1100e47f404d831f03fe06c47e344638b8e1a2c21286850bce064c6018cc905f6093418a8b2508c632ec2628693194a0f5498d80a3100a3f243e7869d0e861b4c2288f9d01ee0a4492d846d02e605d493581c88d27171c34586851326265c1fb86050e860c7c280869324ba060c228822305de13a2302c6f50c09118e0c98c03049a0c54377810705261f44403931b194a110c64b93e708c502b60c982691806332421a85c7189e09344ca899119962e743b2862f20be32ec26280ad2592078430c8ca50dda32c2056c2690326300c21a8c4f049a332c3b2862f20be32ec2628b9d0b8e264c4cb899513224b240f08cb10dda02b465246ed89fa02ec17d824d062a13bc8cf88110f2a1f247cd88970ef21b4c37686e90e861a741328267200e03ac2f585f724ce40fa056d305015a07540eb924b0cc21bfc9f448838dea115c24f4765973a171c0c98c03049a264c4cb86850bce4b2430c8ca509de32c405d864309fa467c82f881119763e6c262821b200e1d3634e87428e97186465284ef060a179c0c98c0305f609344c98997192e4f9c2318cbb098a086c3a1869d0eca221c3e5826701ce11448eb813284371bd437f91f6841b171c4c989970326083410d922d2406494c30b818328a5086e0c98c03041a171c627824d1996264c4cb821b0c5e417c65d84c520961d34384c6c32535086e10685c71326265c3428709060a0c7c7f48fc70436529c96547099996313c2e38cc90326300c342868b0e1232942f38b250146329421282fb196211141ea8fc90d3a4b92384c193180609344c989970886325c9f38463197613143a5904b0c0b1bfc92e4463862a1bbc08384b5116108365358ccb0b8e064c6018c4f049a0834317905f19764b2423185db0cc2161c262874a88c7313c6018ccb049a18bc82f8cbb173a171c18a868d08c632946588445017613f48cf84c70f2a1d2c44b93de88c7171c3468ccb18060934317905f197614044c98997260a02b422182e703aa075c33093e72496161c2c58141293a016c73d420d989e064c6018cc9173a171c12686850d16179c96483050c323294277820d196202ec32184fd233e417c4088cbb1f36131c97b9006841b13bc6278c03173a093464b93e70c0a083423146059e96417c74c8cbb24d63ce41c684c51e8d118e2f382fb049a0c543a8821108c61d1434e87651c0a2202231c24d0da64b14148814f254a1f4409987c92949117e22c80e505da13a222ec58d110510d613484350c0a1c2490183092756180c9168993132e117c917845d017a16c41f08f93027a1a4a22fd2030c0648b44c989970c9e) (ReplayFast.packedGroup 6 0x159c29e4fff8eb21d546ee8df30ae643848458dff0cc64a727f8ce5321c238427e5c211204d3d6670f8e0f06f235e27a8c5450a8638527a7c1a51e5f01643fa4f1f80a2069410787f490d310e42f88fe484df09bc8ca485d8ae6169a3fac57320910a9617582a48fe70fcc9e64735862213b4a3047318c6621fa2e8c6190d11146e17e85f31fc9145e014854b21d514560d990c284e309dca1541bb837609c47574419851641d2138cf59071e3dba0ddc1bb1d720de47b141bb86ea0e0c75340838e6e1cd47a482710a2a0dc40dd851708323a7489c8f3d06f63d141da8ed501060314775441986e2106228bcf49000e00ec74e839507063d147ff8f3c837714541b882710e6e1cd47a481bb008a00ec7828e9d07063cf480e81171e1d06ee1b881bb1d3a10661c18f3d203a10620ddc19b06e244e40e081bb1e7a3c8c797837b0afa3d1493583b51e9a3b540aa87ad0cbe444c8798eea8a2b1cdc13885151d3a44e479e87351e920ef401d8f1f1e5e01642be85171e1e424440087bf010e02040cd805b02f2083c775451784e21cdc28a8e9d0076452a28ac2710e6e033c76a83b501aa3d1224ec0cf1da909c639b87351e9209c474e80c91dd6046c09a8f0e8833046c78743c38afa4142138c73704e23b541e180d31e8909c639b83c31e8a52543988f511e76153c7e885810e3e00d420c8f4d0a2a3c8c019908f0fde1fd432f886904e2066c2e585c70376451479781e1093a3d3c89885771e7a015480e8f0e893b197c2ed8fcb20ae1d6c79e86ad231a145c8898eea84e33d4428a8f230066423c3fc878f0a9e1744138851b02ad09c67a885151e4600cc84787ef0cbe16040a8913d1e5e09c47a791310aee3cf402a8ff5093a3c3a138c5db0cf649fc82b82708ba3451428dc19d227a3cba28ac1c110d9106639b83c31e8a52543988f511e76153c38f867507ca0cec3f987f50f9a21a420c86010a361abc12f85151e460704a2445158e621cdc39a8f491ea23cec2a7949507863d141f2833b0fe61f3433a84190c0214543f790410b0245140cd819d1e5e3fc49dd8f0f0e064524a6b441983c207a48cd8f228787525439b87311ea23cec2a78fd10b020f0ca5385d10d0219fc7a68f4f10a6106476a485387d200b4429885a883300d494280831e7a3bac866885d0831529ea4a87310e6e3cec0cd81c10b8e3c8c8a281e103d2079c7a68ed5080a48b431454958e6e3cec39a8f490b020dc4a5345bf8e6a1cdc7a485bf0ab21cdca4a4fd1a95216fa554c2611e0516fe2aa85bf1fa22aa4a318c9c95533f442e085550b7e5324a318aa8a993090ca644fd18e6e156c2aa85592992535479d8f4d1e4617c42f98fd0a9ab532439a87310e6e16fc2aa855904865352a6bcff51e7953567a685f10be6324458e949929a702bc20754cf80be435aa64c5bf0b721704a548aa5048232629d2d3a523e93f2627b8fc923e952a639a87370ab216fc79d85811e92529e1ba838f1d3a43ec79e549d88923ddaa4cc4e308d9525e21f843b19b54ae627b92b8a92b3a741c78f3aa4b701e475c50dfa4b6188c3ac90dea9270934a27549189ee0bdc188947da8ba142aa30c2f7259e51769878836a8ab21d49e554538c2a518aa28c4bd0a195116a178324a67b4cf48d8542f9dfa1fa2a09c50d280f0fcca3d461b8c361b243b6540385e60c92257c4f3095e14229f5c31724cd129618484a4a7d30ae49f55393857a4e4a977c6c725dd1af618386bca7cf13dca4851c5862e47122a8c02f0aa11ee602c87b8a153018c85451cfa81a473a7f2c4ed1fc94f7e18a8b80a7bb1c0c24f51e189ee478428453b986220c3c1868b929d473a8c1c48eb6a75f12f42588b50a72b0bf43b0538b88ca0a0a734c0c9018a03347344e6581aa034c732536f8b2214f27a5c47108de1b3c020835083bb07742f24e719e964dbc06a8e70a6ff3a3c1bb8e90a6df3d2c778536389c611c27e4cfc911314ae695c850aa3c34784415535f845e2cb299cc4f723e94cae11a823b15e54c7e17282dd05014b960a392e4a61b13241e75309862221fa97dc4ed09d62ada97bc3012619475e03c812484ab09548eb4f5b87223d6a97acd6f035e37ea978cadb09722aaa973c71509514b960a58200a5b7158431552d3a75e1c6a6cacd95019e35da968c6df0dde32fa965cfd90ec14aee73380d31d25227e44f823b11494a0618186b90ed9499e27b92baa4bf0c049d082830502051c9be51b5828e46d2914c351001a14f2461c23b046a230a88ac2532229487e29485370c5546662b09198a3e31b3c14051d78d7615328dfc4bd096212ec67651bda4b618aa8dac149038946967b38f71070a3ac28cfc2ff23792cbe1f48b2ea32f0bdc192511d80c24562139c273263d44063aa82512239439e09a80e4a12f0bac1708286a0d708bc5cd4f4794963d1a825c4ed09d632aa81dc3011f6e4d7c1784fc9901a142a7a5c0c9019a3ac27a3cf47046608bc5274f4795c608e45304f43834a465a79cc30d171d3bf6406850c949708ec11a824114953a6625e872c9cf712ec03c843f0735381627984869ab31cac8f8850c9aaf2b8c17e8ba29aab00449844d318d6650ba3b9c3230ee5345697a87ec894f129c0a047d3a0521da2148c7d3052130ce34e8768950b04b42394a218aca1b42384c2bb02fe425c8ce44a7854e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8434786af10ca21140d285a29bdf057c89d856705de0b8c945886f04092e4e199875905de139c3ab84e105d21d541768147065238bc2a283911bde36bc22e853d0ad61624824804b00d6019c03083651ad60ad41158d671ada36046be828d042a05145c48b87172605f431b86e721b94126717839106e2360c0af91589bdf38bc1c6839106e215942b085210a8a0ca417482ed0512456c025806b00da01846b58d6d1aee35ec6bf8d670ae6536c6be85d9042a404c6c08a21055637ba809c1450d1e0a3428f87bf02f9397e0af80849c5f3944712c1470ab6519a6f7c7570eaa1634a304daf8eb21d5c199936e9b5b13b4a484d958eb21d4c9ff862303f60f8c6b2802d251925de26389769b2717ac00187f69b13119c9c5415f82be06c470347bd8eae1d542c7871282bf057c6f8440787221ef46f28d8f1bda28846f78407253128863ab87550e7206fa3dec33307221d6427384e1028e1ef46f7845d0ac215946f48ded0ce6481439391268f7b0e442a29271080f21143f8883a87430ddc88641bd8eae1d4c6ca415f837a057c6c141bf8b1a124c389415fa9ae057c3dd87f11b5e381ca6b815f0f7a197c42183a1070a28843ff83c308ee066c06794e1037e21846ce84071b5906fea6b819b09ce13842728d89037e364c71f92a5257d06fe38f902706a6535c70381bf03361d5415b8159080e1c5c2a187210b26459c7c590b31c69364e8248d9322ce150c6ce8dada54a39526c9ce2f254a364a6c4d4d71c0e066c83b85110a8619dc7218407209238ca510cd8f08d6389472343a182be197c42187bb0fe2535c2b98e0703361d5c3a983a11b1236bc19c8dad04ee2884235871f1c4a38aca4a83972025389608e8dc49b5b409c2b383310eb2139c27081471b5a150c6d48e251c860e5c33b845d0a221c9472f4d899b1236be70c883b8a8a20ea6c4c4250eae1d4c6c485411b5209dc510871f1b5e14441b88399251238fa6c4c5730eae1d4c6c4827714421c7c6d785a29b1315cc6c4928b2512389470e8371252d36266c48371073e53847104d898ace0bbc17184e510de11c410294dc8743057c32f884329ae15cc703819b05c6051c6c78d890662159c81383a11b5a41248c4827502650e862a085431c4a395406783a1217636726d6cdad072e19dc2d24dad8eb2139c2708e1b1c6611742c48e351c621c846c8c66d0b4536267038d8f02be1eec3f894d71ea2386441dc391215d057e02694d71c0e06fc0cd883b06e20e5c1cc8391070a36246c7913d02be058415e81591b2238242bb90b89b2301346c8883d907a15dc6d64d9186620134899820b028e49b48c485772292536c0678d90a2931d6427384e11cb2388c342845d22921c8472d513d907a15dc6d690491c1242e6a6d8e12a09336d434d4dad9c62386c8c68dac9b6b011c17782e329b136be331913d253a38a26d4c5410a863954719928b1c49363e3ab875304ee1cfc5104d898aee525241dd4d71c0e066c41d8d891c3200a46c24d89a9ae20ec6c48daf009a066ca6b883b019e210c2bb883d2266082c7098da91b1e02346da907d1b8e018c88990b91c1136d670987590eaa412470b4dafa9ae20ec6c488450fe23d448574d899ea2066c2b985a5046e44ca6c2c5450eae1d4c13b8a210e3e43ac7e7885c907701340cd85771076361406a8e309b0b20eca6b90270336381c3ab87530b0e033c6da8d8529c24a642038daf254a364c6c48d9c9b5f1d5c3a98e2f1caa362633b91931441101e2b387590ea609dc0ac8e551b3a101c3154d85a9ae066c7038573009a43a441e883b204e161c6d79133041636d483e80cf0eaa210c82083c30dca1bbc32e8d85057a05645b3822d19a9361670381bf1b1204d48b78d849b1336248b7d2a50d1936d606a8e349b5f409c2c480d51c35365613b8a209077066c026857729ae20f481385732692210c0678db50b12161c41d8dab1c4e41f467dc1351b9120ee813819b29ae15cc41e804d0aee4d2442180cf1b6a161c82090e92266082c70381bd05de0b8c3aa83c30cba19f441d8d95076646246cf82050dca1bbc34d82bd19f5365641e8e451b2a36bc83e808d22de372a41dc573212220ec89c8dd29b6b41042b38db51b3646248b5808d1c82388c85c909100c6373a9a4c19b009a15dc8138567008e0cc4a6b8e07037e06f43ac84e70eae13843a9814729c2537c2c3845d1ca6388c93684011c8218ac43093491cb21ccc51054dfa9c201342bb902729c61624a6f54e3a04e164c9458e52a9c319cc94154dfa04e44cc10587550b261974331867d2506395aa6ec2750d35536e3ac82ef05d21d542c4918d04421982a6cd18924da0812a6bce07037e3942a6ac7570eaa1c4c38a847705164132a64c6dd1cc5413682683c2a8cf1d643ab833328cd52a63ac84e709c2385c704833308b9529e390905108ca38026f0cde31bbe37849458de8a53b1d643aa929ca92b38747068e410b12409aa30c4930e3951262a086650b4550ae71e83851aed4eee5c78b890dba2e4a93fce29233738641bc8d82a297452c6bb8e1d06f238328a5d14b1ae20e0c704514b86ea0e3c6b95149a27a4522701c7251c0545265af8bdf045a333289ec66d1cb9444e3ac8755222544e609a8db8a227162433050518e4a37e20dec1bd1c0d41262c38660a04f1d643ab81470662) (ReplayFast.packedGroup 6 0x1fbc3f88ab5155e2ac432f88450dba20ec4e184190ae240dc2188aac93871d643ab8753028e156c29e85810b5e188c7c5483b837e33d44e184198eaa393c3de87170832379a1e2c8b702be37148be84e508da000c14181bf078a20ec4e283e506761fc44228e5119eb15c4338908a938b057c8be83c5107606fc703889d0ac239248b3884510861fc482090eb0676000421590a0907715142a78e4c878b270c41d815f09c20ba41e2916127b2435a41dc15f107621b406a8d7a9387156c0df815f0eb21d5c3aa814707ca2a744578ab90992130c29e8ab5155e1604a6448b7800638ea427c86d1b4120ee06a8d648743057c1f283e71b8221b46c342758b8a4cda001c0030956057c6c88274852f06bc6bd4275800612ac272846c828b00e40af807e8007381c00181451cc5069e27294ae832f1d5c3aa858f05421c520a2ce471b1e13942398739109e06fc0af889d04ea148416182a1227e05146bc8de7034653520a2cd831be2069ca6a4003909e0d4c70381450006270c1e64003828a381c00186630af2213c19581bf02be363c1e08e19032e35e46bf85450e42168442288430fe241041d086471ad235ac41d889c832f000c70c884f1ca215e40df8545052e065a0a2ce070006391c0a28e18832f198c0df81970b4105160a2884f0cc627140af88b71b1e15e419584e510762274239483b8a8a06fc0af85210ac245fc3568d7f1caa37b48578fcf25051ab62a2868f0e42168442287f110ca20ec875833b0d5a364c6bd49c59ca206fc2bc815f0a8a065c2d0884510861fc482086471076021c6b549c389ca022423640539b6638440298545212922de01c83c10565000e001884f037e1d643aa8e511cba38642a288b71cae19cc32e86570416162c7a78df0832f065c51948b78a8a06fc0af87590ea61d5443685610c4636841f1802d067e1fbc32f80c51b76409432e8df104163d0a001c1450cda000c29081451c8e065c2bc884f037e057c5198f510b42211470387f1113a398470c83a11b8922760219176828b213c7284003913a000c0a281979b1e381a0a2c15f028e1d5c3ac853d001e05c482a884f1ca205140df866d138a0f046c14145909e28cc0af81450cda22e451b81a70572065c6f8414582be213c03892f50cda22e2001c84f0ac2000c72b86651ca1000e42785651466158429f8579037e000c72485a11086410432390cd1b9a04d46d94003909e22742b28a330a7e15e419581bf02be17640018e0f1c2a1684347884510861fdc8208145138622dc3238ddf0782371c8bf92f48007213c44e8565146606fc00184c5098633d2519ce5110ab1c8473040038aca14fc44e884f037e057c72885d90af20cac3aa85a11086410442a8647219a000c3c3868f1ba236dc0318a330dce33dc9518ad90782082c6bf8195034e37b2519cceb24ea0f046bf40038af2168442287f100064a341f18446913b15e4369884f06a60cac0df815f09c2139471e8e0d093e151444e85610aca38fc72186650bb21a3c39085a1108a210c3fb9041028a28cc3238de50e9245fc6e5489d8a8a06fc0af875909ce1d5c27087530eaa13940a3853d113a38fc4368623257e0f8c016866d067e28f450787f10dba449244ec6650bb2227451e8a0f0dba1b9c885484f909e0efc6d4c4e508da057c6c8d17d1d012e4e72c917d1b8522ae6e0917d1ca9218e70c90a51cc1213e4278b9302be156c43181bf0eb20bbc3ab82e9028e01dc455853d0b0a088c56a8df09ae7068c6f84b9382be156c4318e5c95ab0844531484f82be46046c141bf86e2213c0df90031725218e2bf918a8507057c273840b10da10220dfc84f037e49fc141886302be45e48be884f037e0dc481384670b0235cc2018ad50e8e17526b9cda91ae6386c1ca8e1c8507218c2ad837102be0a0c2ea85d30afe2b544368d91076a1a226d4cda91aea0dec6bb4da986fe0e0c7154d91909e2e4e0df927e95ab057c2738ad52276102c340840e8507218c42781bf02be1394141943121da452a141c2e305da139436384710e820a0a56ac2ef05c64ac2431c863109e06fc7ac8d791c3e0e0c1bf942b0b3316647164863837e213c4318ad51ae60e041bb8d770b3235c256ac1bf109e218c1c88385073238242cc8e1c90c7411c6ba83851c35213e1b8859b82be021a2ccc15f1b6a44ea2cbc14528ed06fe1b881bf0b2e057c88e41bf9c5e2e4c1b88397073216640df81af0b3506fe38f81bf109e1c84a5381bd1cc1213e2708333028e1d64273856708ba398a0dfc71f0eae1d54706883d037e385a41ec71f0e4237cc0de8e148b370ccc1a9815f0eb2139c27081471c3244ec2b39431204e400c0f08daf08ba097c2b5858907c6166c41e8e311c82396c2328e590d1e1abc431865f20fa0da46e7483da04e15ac6c8804d20060f8c0af913b03c22114421884f0cbe20f4300c5d90cca180241ec353107a138419981470eb2139c2b3845d25163e2c71f907d06d237322cdcde11bd617643329485289116665c983531c32057ca188da904ee11946fc4597972638941b8815f1af235c489d9431200637bc2cd85410a86165c2cc8d7b1afe18643638ad49bdf051c5c98d710ace36bc6b690270b1235f427083330eb2139c22e8d8106e238946bc90491bde35d2824d0270ad6057ca18825f072619ac6bb84651afe)) (q (ReplayFast.packedGroup 6 0x471d80250a820a5c72e87590eaa162433086570416198c0b481af037e101c02687f4852f000471d8297074e068c6ff42978666000471d80250eb21d5c0a3833d0ad614f42b28673067e1fc414b8df8867f165403892f5037e21142888df90e4e380219ec59500e24bd40128541037e0cf43f888450ce6169219ec333037e1d643ab8147052e39042c4853d0aca218a14bd20502be37cc6fc8e01068245f46de405382be45f402941bd8e3e06f442a40019c7600c40008271807201841d58e5e800338ec018856d004a19942a081bf000235c40d785a51086197c1388ddf02d237ca138c211226505a60af84e109ca1644864806d21ca0a847fb8fe7074e128a000ce3b006215b401286650a82179c0df815f10a6381c14b8d6504e235fc00087f1108a43842d081690e3e1c840cb8d8080030ca42b681bf02be423c35680011b0222444138d6c852f06fc0d790e1108a1fc428b41a7841608448b48d6c8063000c7144025800638a40af8e25004a39244368d97019e00c46bc402586661d643ab8147004a162429e85611cad068e7f994da804b051c01281691b5e15847f983ab052d05a60af81a5035e35b4018c3ab223900960d1816902be0094729886d2332366c0678d7c804b06fc0af90e1108a1fc40128031005200b46bd92851b3100c62a281bf21d500960df815f242600c4012928e8347000c0df815f05de0ba40a38e111c2615846d794a91bbe088c41e8211110a298c02683ab1ae105a619981bf02be1d6427384e1028e05a47f890e110da15846cd8daf08ba00b46f58fff1cb6361494c8e5882d3210c32f88450fe20ccc0df815f0eb2139c270814702d2394c43685611b3636bc22e802d1bd6396c83e8dcf06d239041a0908f172505a642287f10a8a06fc0af856d0cda05a455283a70756068c2b0804b1b2a0f8c014833e8347057c71f8d7b0682448c4554169908a1fc42a28333037e057c177875705c6051c0b4858d23ee081494290af1af505a6421865f03460ccc0af82ef0eae0b8c27082e909ca051c8b48591219201b46d791f702d23fcc7f38205239e0e9c08684a283470bbc1748223037e057c6f882112266298c1d58d8280a7363c74040318eb21d4c96d4003916e0cf4001828302be1d643ab81470062014c2ad857f20aa14f4007915303460bbc1718205019a36ec8128d732186360a0d1c7590ea619ec31140539c32057c0d183e507ce014c724886d1b2d014e70c81a307ce057c42780311c32068c0d3857107ca0f14331833d037e0a5c1d081a5082a37f46f480530ff602247c587211ca90f160018283009617a472441a38062000c1418353037e057c0d1804b0c56392428a867519b60f141e5462b834600c42f4c1a70a2b1d6417782e90eaa195c32e858b04410e862b881bf02be36cc20c858b035e359c6d387fb011245fc6dc8db71b461c8488d8646834f0cf40af9025034e06bc1e28d6c834f069419e41a380061a3400182830ac200c419e815f074237c40d18df1067a06946bc833d02be06946fd8089113a069c6df44199b6206946d243a18eae409493989d7082a36ea018c0311cb90d6e02d81448063000c70c828308261064018866f009639243358d0300060a0c70c83530832104c01881bf0cde012c724866b19c60f2c1f38d990bd2017c28a404b8eb21d4ca5f403180060a0c70c83530832104c0df815f0eb21d5c3a984e5028e1ba443685610c5600c48fb89b913ae0f2c1f38d8d113a022423940319c32057c436856106b60cf40df803107ce06bc0d28d8d1aca362c44e80890072163c1d08d9d02e2367c12f878a80633864209815f10da000c141835b0a8a0d4c0df8cd9079600c419f87f100950d6e0698d96806315840af886d006200b46c3889d1b19012e2098575037e057c3fe835b009644da374c00305063864341841988261d643ab81470ab6106429e89d707ca0f9c41d44198ab6104c3ac87530b0a1064311866f0bd30bbc17482230bd119be1f286671a0517a66f4866f04222f1220cc5850ab606fc3ac82ef0eae0ba40a386630b5e17a41f283e7083237a41118211175117a66818cd913ae16bc29e43c580b644da19ece1900060a0c19581bf02be1d643ab87530eaa051c19e8031078a152c374855b116e0f9454e8ab7115e22b455c833f0a7a1fbc2b585b30afe16042d78ab51566199c2f48e5b0daa1e1a374c33d01ce1394374856508e51ba61e2854b067a00c40018283065606fc0af87590eae1d4c3aa81471386271471683e5156e22bc4568ab9067e2acc2f4853d0fde199c2b5865f1c961e1c82785871bce393c3749074938b270c1e280030506057c45b83e50ce22aca4e1c3c50bce000c34643c5800638ec19e80e7078a3a0241dce570833057c42743c5867a039c0018283037e057c27284730aca0f1441d841913862a742648ab49387057c0df883b0832271421389c2938b2a8c2648ace93872b042648a9e9077130c54e8aa3084e2a7a20cc71f02be1d5420c883b13862b142138aba93871d5436e8ad3084e2b0a41dcab90dba2aba20cc1bf02be1064436883b01a6367a41dc7570eaa3c6c3de87131bce161c8988e4a88331d547248f1b1f150f163ac87530ae2436c33186231cad0cf60018283037e057c3aa84e51b8a45f423688b7078a00b41f38a9d115e2ae419e84c90986) (q (ReplayFast.packedGroup 6 0x10e4504433d801e005c00e808101ce149c29c8331066e145c264847303261b4200ec0e70a2e0074073833306620cdc26484c508e62704504873b00f20cf4756401d81ce149c29c8331066e289400e807903262704261847314121b4420c8439932e06fe0d383bf037d00765128335066e069c00e8d7909d2265c2808503141228c41dfc3110871007600e88b501ce149c29c8331066e097c23986d10832140426585c9013d0076073852f0a4e003c29c8331066e00740cd8077034e097c28b84730a821b4418481330a9e174c2e783bf074e2b34058454f8a4e003c0cd825f02e201dc742815111b62b3404f45418e761cfc74b451786620cdc2374515861204ca288c251063a3fba23dd37f070a0e4479b445d86620cdc366847288730bcca3c947a88331d4c7d644179ebe0fa476d441585ee4f32209d407259d101e21989fe804300847d643278622499a010c021285105f61b884128043101c198833708e603e4010817d0986104c496417d8eaa252c4a1852f0a721c4ca648936804300046ed8143066238642a783331c521d5429a852f064e008400b85391c0e10541b884c3226a1c4c3f790011cc6197c82085790d1e191c3cf8dd5022a0a7c1458df100b205f4829820b0c76198472e44158ea6104c4e786a71395101e1988e190a9e00046ed83331c521d5400b800f066e1c7c23984c9098a101c209913513a626f449687f1108a381ca49874112aa394415d9077035a02146c14413866638a41988017001e02048cd44078e3e00046ed82e305da097c1408741057a435c7288d83035a40121f3c335066e398427443e58f36035a1e2c43313f10ef618e93e8877710ec28543b9a79a0c941888970875f03f408b81410166035a1d5d01b0a090e9e19a833124490e864f7920111dd09c60f49292837709c40dd435b9dfa222a1a0c4ff09d10cfe35f9428867b0d544fa41bb86620ccc0dd429786660cdc9ee428387223b8a138c371002e003c04041bf8a0628c20dec43313ad06be2e5807e834f064c49e4191897a12c4509416982d2275c21c89f882d3109c21889e282bf1a742394145896226f2044c73d0da101b601a934a80a7148429586268097151c2d2402585fa17cc276876280070f9c93e40018006012c6fb802502be0004a18856709ca01b2025c05302be0004a18804b04ee45f46de808902be00041db8086811304746b74053804a391a025c15f000200947038567113a1394238402582be0004a1882e305da36240018e3b0002012c3ac83310eae159c8278e5d0002409c025858f1cc606fc0af8001286209dc023926d0766400c1f18053227607840de8e611cae150c01240538002409c025858500061662025c0030002409c0af913b1b6a012c716857f07721d0480185d10ba9012e025800302be000489d8db51c6a50c413b8e330d1e378c12f81bf0a860694390805310b9012e0af8001286209dc00090270b0e16042c6800302be44ec0df8db51c3638cc6f18e2d1c62150c93b40038002057c0a280030776021a001c0890002409c001804b0b1e05a400090270096163c2c3858d000606fc6ee8df5226237fa025c00301121654000902702be50c40df84e109ca402c0258191034e2b24553835f093d069e8288e031c890646025815f000250c404485950006402c81381bf09c213946fc8e0302d2164424f8ced1a560d142158d0e8097000c0448001204e06bc138804b035e000c04480010ace051c0d3404b9c8e11dc0c8804a834f069c6d7816884e3162c0b441af8112000c7238e0302be0004a188595201606fc5538345156a2b042138ace80070514000856702be13940014191828a00041d29108809718bc0448595028a012c000902702be50c42c981af04e221b41418e270e4a11f46e481350c5e0bbc17482271b560644109829f20162f1a141c47b08f2374c6cf80c5227109c671084791f1506be20984171c4e36ac23e8cfa834f388c72d84791c8105a60d28ddc81130514000815f0ace13940b483bb034e000e0448002834f05140008169077a37ea0b4c59b028b03540af804b1af621b40698d6480db09dc0014053908a2194357404b81aa360c0af80012276179c17782e3040a1384174835b2145000e44e84708003000c06a80008063199c83f4003800600c47128e28806300c400084250506057c0a3806d00a605146bd8d7110da158402581a71aca36bc331856d02d235b20a2c1451b51069e1998001084a0a0c0af87590eae051c4368561009636bc29e86630ad616246cd8deb02d3069481b414580c200e40af814480a701b41998001084a0a0c0df815f0eb20bbc3ab82e909ca051c7248e0f1af221b42b08d971b5e14f41f38de70b12392c1118211174e0ebc6fd805308d901b60af806d0072447a0a2c3af010901b60a285e7066600042128283037e057c3ac8757028e35e46be8d710a8219c42c483e50a7a15946bf816900da445c890884480db35e42b9856f1ada360403690b125ea1a3455941698e421c9c6c08d77144235ba0a2c001028a35c41f283291af215b4333862f0bce109414181bf02be0bbc17481a70d0e2ee4559816904464bd403390b100a636043568d7e82d32acc31782ef05d2089c8b48bb9042610620a2c0610289009687e88410c0100060188e2f1c3238ec00080031c5209c46c140018062) (ReplayFast.packedGroup 6 0x105421d942e82d322dc0b4823b24621cd44744169916e0c441238235048205a42d088370fd60f248cb8918879320dc3f583110792465c45f43c98052502c27b882b1f3247d436988370fd60c441e4919712d90f261888333002e003c19b91b1082a0c9450c8a3905e6171c2808947093e0af496e84c7010109d63f5841482d30c4413a816910563e640148acd083222e4a0589652362140450741698a1a109456683c902d11686967850d10ca168213ac4f7159a2434220850d10563e6413a8776916f22f445b8a40917b00a427692cf106e08d4120823b0fd6244445e88e3082a502c4b448b7862211744a182f3064a1fa440692cf0a1a13ac212844113ce0e9c51b48b5897a268a457c4410a19117607c845c915b37542428e629157179c901489d8622465a442c7030ce921b64ce89b30c62261a432c4250791218ea0885e72481215627b91ec90a71104398c3170e610eee27b83ba909f0eac8d54847949246ac4b64335866a0cc419b84ed05fa4e543b1869d0bce4c5c239484189da4e522d4c5a903560674796483d89ee13cc50e474da39a0092390c4f70e411cee1ea8729862e190c05d88468c6707a472b4021a72a1a7401045d78f221d8a1f3c2ef0e750e861be83971d3d09d63198631120100a6014801c804300841f3426b9f5a0b8c177815f800207fa014c02902be13ac2d0827512fd057e014862f02be09ac27b930910fe142c4bf8841105620f4a2f885101664fd44c3427584d6057c01485670c5e13dc18887771132203428684ab097a0cfc2eb426b805206f20b8c4c704e9057e2b389b30ace00a44f7815f084e280a0afc72904d6159c01489ef09d6057c317850b105620b4428880714060f5420f81710d1a179c0e0c0c5248105c6317826b0ace00a44f7817114060f5439484eb0a1620ac428841f02be20b47cd867b0742074ca4f8305048208040e088c08e53159c390415f8ace1d340af872189ea280a0afc26b0ace00a43a689b302be19f439484250c5e213c41688371f361fac1d082ff0e420c3c186891f12e2074c39d8fa88e4326cc90191970e410e861d092031491213e212850a90830c4418a8952907b1d44317882b105a3e6442887770ee20b54188897f131e261c1ea90b708351d3627b8751005209ac33e8729084a18bc984887f0a1625fc16a8315105620b44a98f9910a21dc44c383d5083e106c3c280b308fe517c4c7452f8a02044c254415f8a5e00a421285670c5e057c2eb4729a40616822ebc9e71346175c522415f84d619f42128029097a14344168f9b0e52480c0af472992fe24a427587ed240626aa335cf29034a3c72297c26b0cfa14bca31815f84d619f421280290ace18bc293800f0b421c8417b930913de19ac19283b9061e247c50184f507aa142c415882d10a23e6c20f83a101660c140e9919d02bd19ae3f187e91f3620349e5850d0d3a12aca1445d789d64c22297c52f0bae12ac4d580290b4209ac33f84250ace18bc4d984f710fe142c164882b105a3e647cd87710ec21b4c3a645d7925200a429785a104d619fc21285670c5e26ac4d982fb09ee1414415882d1f323e6c3b887610da61a742eb87428a6b0c5443f452f84d619f4a3141718ace14d4297866082bf05c4100402990820f8c13585670cc614d42978333066a0cc4335815f0812102c7af8f6b1ef21ca42b88545109e3c94436819b22c600a475a81b30cc23cc41058f4e82bf09ac2ad8841066a0cc433e840f04d619f4901856710a6057c477823b1365057e41e84ed06620cdc27b850b105a3e6c3b0812d02bd214e474823b1355209e03c8ea7104e3aba427c545006606ac8b14841866a0cc42128409084a09ac1d385e70c32210420384ed107a1d8a420c56711023e6442084331405210631784f70eee0c442cc483d85ee0bf4468483b888e3dea413c3771d751e9627a85068f17415c3d682708e770004100472986660cc47af8f6b06ee3de2393c2c924211c864d5930914911ba600082ef05c60802135c56704d50f2619a8331015e102a0d7c1af07911ab617993cc8ceb0aec91143c588820f12338c441292d19be1c28ea08cd70cd4198867f0cf61022333c507101620c219ec3210679195e07c84728c570c3c19245f3884e142a2f4c32304511756317841e8ba71e5441885068ba304f411345cf8b9202022d0c4ed09d627aa2cdc0bb27e916662198986837b10ec0de458f88d204ca2b3c7551cf110e630a9202803b265c00e809f2406185c21c41a7860e185c3b6401d803a069a23dc1270f4e1f94192401d813e265c23d85a11456159c17b8331066e007409683250fc63e6c0af93ca803b11ec2c78a250b32179c2cd869d285212ac26489c1132e28ac04f856705ee007403c812727221e922d0c30f0622241c9608a308b37027c23d8a2b0ace265c17b801d200e221c44687cb0fd647fc5159197132d166623d8305132e3ed411a89068ab70cd4198855a8acf0cd419885668b1f265c515809f003a0cd4198854f0acf13bc4ef855b8c32534a2a7c6a705ee1fb42a0d1c1111a0b44987447b932e10e611d88da867b194411341bf8c2e4b6200ec0e70a4e14e419883370326145c2398997003a28943688419037e1ca200ec01d0666005c007833109921cfc4e0808108f500760738017001e00740408517067a13242618419144a)))) (q (q (ReplayFast.packedGroup 6 0x6dc02f8aa1010a0ddc01d8e1880a300040d58dda809b00046ed804d00a239440d081ba80a301340b8819b1c0e13942c1908308e613949318470809b381c0268e4700a2068c7288583075a119c9318dd51b8a070c08b8d82834701440268e47037a398c70380011bb616542a3856f035e371410a87af108a068c71d8465146619dc2d141a39c0e013472380510002376c2a381af1b8a08543d788450f621f340de8e6303463974198840303da3682198c56f0002376c2a385950eb21d4c2328a330b46512433191191cad07b60008ddb0a8e0f8c2008e5703da180214bc21504d7119c6e242158002376c01787570ea6055c2a8825f1cc21cfc83741af80a201342338e4680a3013472381bd1cc638640d780511b0608541358e51052e0da46ea4297822e37140008ddb0aa611a473091351f9e4a62138c7f1226909ae1d4932e842b01446c180d51c7501460d78051042a3942001c0011bb6000c8608da0842b01840008ddb21f2430472e91511b4106be70c81bd1cc600046ed81af1ca20e446c180612182368487d85911be200ac3d680c50cbe36ec83e81351ba906be0008ddb1c32154c019804d1c8e381c2c183ad0e8237540288d83071638ec9328e5704e21ed480081171b8a0d0c1f4812d1b4101462c1804d1c8e381c27280610386435c8438472809b06f473184e105d20bb427284ab009a38640288dd5094611f48088df1056a0a3462c838d071e39447fa8d8280a301340de8e6300a245d472840518002376c70c856f0e4a0e3481a92a1108901360de80510b22160c72881af009a0e646c18209807640f2026c1bd00a216442c181af1be201341048d82835f398c72887251be212ac27082e905da13946ea84a3056a11f41468c7b023206bc3a14051895606f473180011bb61384272826b1ca2151c02892711086197c10a8dd5094641f48088df0842b06f4731826b1ca200046ed854700a249c442287af0412360c0138835009a37c40a48daf0abe18ca026c0011bb6398c728854724e221143d7802702ae097c421865f0ade12ac703804d023a43a46e2828b08d61d0c160420980d6434a028c1bd1cc609ac72887250ade12ac70384e109ca0e641c98d831c76018487b926b05120db472e8e571b76128ca248209108637c432f821500a205e2135c7590eae156482a8ff6837b16340de90fb1b0506f680e8dd51c0e288408d8e4683773fcc6f841af88d637120d4c7570eaa4fea0c8c00f02921d643ab838106ea394470c85850ab214f20bec0011bb60dec1c083751c76394470c83b524d636840aa8e568107161c3ab87551f7e1c7423b835d0702020c7284171833600046ed81a9033a360ca678df082d3386472b80011bb60bbc27382e31b42081c20781ed165d05162198f8c808f04cc23784710082158c1fe835080530bac170827e8043011c89d91552281007636e91f4801f007401084ab001e50a200bc31109ee51f2007c0210956003c07c8516801f005c01084ab067e005c34e800e802f0084293853903221b442808418801f159c014802109560ccc19b84b1001e251c5248a1905e613dc18883250fc23e648fa86d320c1003e2b38029004212ac27682f72796222c446880d0fd6105400784f109ee20f414b8970801f00a401084ab03760ccc00b800f0662142c2128169028a06bc1e34169884a159c0dd947b13a605c41e24029804212ac45a84b10ace263c4d99291067e50a427b892913561a7417d84ed0ec2222c40685990a1500860b4802106660cdc2b389b3005226ac27687210bf620bc4a9879302fa1a7439586d30dba14bc4c7417d82d2008401489ab09da159c390882d1f361fb44948331066e195a014c1690052159c4d984f702fa142428684eb084a0e9c4bf417d82d2106418480290ace26cc010882b105a20bc7cc88070f2614048d5898f12a61b749fc872b11f6261c34e826b242e1db4468897f0bce01fe05192408053159c0b4899d088214344168f9b10563e640108029002e003c4d984f723da46ac47d895302fa26ac27680250fda2344494940b1f5201fc9fb88a682fb20bc3c98419245a140434e948d131d05a60b485a102d20c2420c84f102fa20dc3f581bd0ace22e20dec0290ace08d4120823b123e2304477940b037e0ee40ac82f3129505f6284850d09d610941e28567074e27ba0b4c0210e6a0c4427b876f066605a4203850d10563e648fa91d9108e1b4c50c81130a0249220b4c02108ba05f42868425086605a20bec311005220ac41b8f990fd646ac192823b046a090417988c711e62484a0588a082d324cc1799413078a0e9c0de402182d216640b489a30ace48c44d584ed0e4220b47cd882b1f3226cc0be898f2362254c0108fad130e471447d826b11a2480419a897e84d70c6c01481d30ba100860b489a310ca26742b39231135613b4390882d1f36201c270826b09c213b401088d084d73eb4182855b12fe09ac1f3809b0bce49044c348658ace48c44d584ed0e4220ac7cc89b309ee146c8f688d111f621940bec17d0a023eb20bece4702fa25da432c663136600a400b800f131e46c44a9940b00fe229c03b886d1d7d05a60b488b72462219245cc247147922de0b485a090cb159c52245a18ace168452447218e4214222d0c029048e08d4120823b147a247c46088ef2816156c4b889ef0793) (ReplayFast.packedGroup 6 0x18c6f882a30afa12840288168809700ac0018e51009a38a470384e109ca398c2bc804b00ae127c2548df100a2036c044d0ef1b060dfc71d83b527dd01460268e2900b200ac0018e511c0e00046ed87550386360c8cd802706fe15642338e3b10de37146d081e700a21eb432f81790aee082c72e867f0cb901460008ddb0eae1d4c2a881531cc2097c044404b9cc6012c01580031ca201347148e0700a237540418e4702f6070c6c1919b022e09aa0bdce07009a38a40018e510056012c73180510106391c17482ed15921b7c54182b50b0a05a693180da8107375473182e905da0e0c0c88d831be20ad40e1828d15050146025802b000639440268e291c0e40546f8805115921b7c83a87bb0f5e020c723838302fa360a041c02b000639440268e291c0e020c06dc36b2335020e00080831bb501460018e51009a38a470380011bb60bbc17182ed0386360c8cd838306fe15647238e3b08ca119c4378e611b8a0a1c6d081ff04c2079c57f404b8056000c728804d1c52381c0008ddb08ee012c6f880631cc611e437780511c8e41d40e187bb23361ebc041c46508ce39842a88dc480c71d5c3aa85810e2501460268e2900560d5436e8ac0809711dc80a87bd115900ae0018e51009a38a47038755005611dc042804b1be206e43de8aab29922a9a025c00f1c0e013471480031ca200ac04287590eae1d540258e5d0afe0144031853d01062742042c7370e82398c23c8e46810711dc3ab87550e2653244e340638afe00046ed87590ab215542de8e190f16395a028c00f000639440258e5d0afe00ac23b804d1c5200046ed87590eae1d544548aab0a7a14fc2ac8e1904e21eec83a828b0dde1c74731404b809618bc0ba82ef05d2088c56a404b801e18bc0ba80031ca20134714875905de1d5c1748755044608447e588fd176618c4a028bac8057000c728804d1c52381c015804b1cba15d402888010f7e015c8a68df080af138427290150952128439c819680a30f0c1ae8df100ae40546ea404b801e00ac0018e51009a38a470380011bb61d643ab84e109ca15fc02588a9210614f4730853f0ab2386494a8dc504e21ff41e18df1202a533c25485bf032d012e2bf87590eaa06e40e18df11b0615f402c83c310021efc0bc820b01aa196433f8e3a8057000c728804d1c52381c55081b9038637c46c1857d00b20f0c40087bf02f215dc72e80d5046e38ec33f8cea80070134714832b1c0e00046ed814309c21d5427285470006391c1c0802b1cba012c731849f08f21c946778ced00a22a841ac82bb0c6218dc9ea8c588097381c0008ddb009606840d68df10ff6360a025c02b1cba013471480031c8e381c02581971be20134714802b1cba000c72383810002376c2a3927680970e042b880011bb6151c38f87330b4e398442288430f5e41042a89091219a37146ea8dbb01b60a8c03187b9022a37c423b87fb24ea360a015c04d1c52000c72383810ae2381c0008ddb0eae13843aa84e5005637c42c5804b1f9a0a843fd87330e3a360c7308477035a49d484988608097003c3ac804d1c52000c723802b1be2162c0a483810b2a13842728e63093e11e43928ced1a621d0a015c3810002376c2a381a100b200ac73192712126427a015c0590002376c0d083810ae2151c2c394d50e3e21740bd8843051641040414003809a38a40008ddb0a8e165470387570eaa01440018739032e37c40158d8300960ddc1be8e191c7649ac72b8673010a3efc14590750f761ebc14b40858002376c72b81e905de0b8c1008df105d23974111868504222bb2025ce0700061ce40cb8df100a200046ed8547009a38a4a6a858724ee3972015ce0700061ce40cb8df100a2013471485710002376c013838529aa14842c38e5d0056459493a402b8002376c3ac87530ffa1ffc3d7884b106a012c0f086630cca189472b400380a2013471485710002376c73180031b06009c1c2802b1baa191c3fe87ff0f5e212c41a823f009500ae0268e290006360c1c280011bb6009c73180510ae2151c2ca832b02861d4c3aa802b1be2068c83b804b146605a4331828b010a41d48268e570f761efc36e86d70f5e147c67e85ed1069068e1c2804f0ae2210c32f9041226649d48508477017642a46dd4169809a38a41c280011bb6009c2b885470eaa05a40d786e5034649d4821903e835f413436e8c5e834707842ca8a330e3e0e140008ddb004e15c42a3832b02861d4c37286d924ea1ff43ff87af0fee212c0ab85ed0096097c72b86631fd505a63a9875519fa1b7c62e40858002376c3ac8753281e078423291451c3100ae0268e291c0e0a7c00783850ae200046ed85470b2a1d5c0159077009628cc33686731cba42f472b402b870a00046ed80cf1b42009c2b8884510861ebc820883524ea07840f4847701aa395c6aa93d7080a38ea001ce6300a2381c0428003036e021a001c04d1c5237c402c805d1c0e01440008ddb0a8e1d6417782e30346224472e81af1c32000c71d90c11b4207fc0b4927d005619f41f187ad00a6415a0d7c05d0002376c2a3859508ca398451992990f72211406d87af042a37120d1c04d1c520ddc1048e18810b398c0268e290002376c17782e309c20ba417684e51baa12a424280851be20ad441f828d06ee0df470c8e3b24d6080472b81e9162102160268e291c0e)) (q (ReplayFast.packedGroup 6 0x18841928f9d0fc21f8c7cc8f9b2672189437786328c43169c29e82bd245a2c1c15d8311064a1f847cc862123621892310c5a70a7a0af49168b07064a1f8c7cd800f1f3a285446a9259004a179c3108a0a874724e44ad8a2d049a513c7ce8a04801f169c29e82bb0c4a169c29e82bd025e18040738149028e003c34e86bf08d21ccc39e8b070b32072403893cd0fc21f8c3f28f991f361e9c8d8811f01fa05ac50a88d510822812007c30d0b4e14f415e812f0c0248b45838599279a1f843f187e51f323e6c3d391b1001e14f42c1823b0c42235c47285e724b1003e29e80e70a6e14c429481490a76051c31984510a020e8c262846d0392172c00743a388a205240068015028e01c4040811f099203f48e983a308d918ce50a89d924022352310c149001a00540a385c7039202042ebc05109920d14a4c4599847623b229ec59901f216640a681470a7a0c0c36682868a7b175c29e823b11c914f62eb853d0c42189611d88c88c43175c17b93cd0fc63e6c2cc814d028e0c04143869d279613b40c946018eaa0c8c7db45d78b3214f44a78993133e00340a58015029a051c00d84bd060203e414386cd134e13b42fd89af0eaa0c8c1ae45998a7a0b042d3453d8b4e0adc2eb831b119a249417c899f0a5214ec29e89a70da21a9c2c18599045e23da2ccc53d134e267c0a392c1135e264c25e859900ad175e2d382b70636175a2f2c4330f49175e0a4814b1186160c11d8223118a18bc32888d305e623b42dfc4fd25c1169e8da9483001a005404085c90b05125e24b84ca8b473fdc92445838b06266411f88cc8427084c1088ee4897312e42fd405188864c9a026c149028e01440268dd88b430edc1e084748b3307a479541e79e42079c76945918c46081a2c1c23b048e23722beca93025a40b22bbc6ef107115c604081c88adf005400d92c10181159e15d85cb0e91157e35f8f9c8ab7127c25086d301fa41722acc88d0aa31faca01454389fe51fa29ec75306123eda29cc07929010b7630182dd0f02137c7ee82e10bc90b7616e8fdc87731c2c1dc442988524742297c6510f05149e0bf90088a2f39a47328e6f019e3b1a287c44108662d12278cf0d1e06045c74941bb844e06ec11044a5844e503414644218c424c12203c4f9085e0d5421043c598a20f142038837094a1fac645831128064bdc5fa440798de31fc21984f5080d12964168f9b09e22e346288c7f094a322427680ad0bce0f14628823b162a0c147da44a592c21292278c23518a10f9e21f850c878b31bc0968131013631fc62884f50866101c41688370f92201c3f58235171a0c7c11d8241162a2a1c10681d318ca13ac1ea83c510460f9c100833905e2053c0ac824b17ea0bcca01826505aa0b5c34e8785089611ca259c3d508561e6c405879501ae0fb420e807106720d4c1e6447d80f2049a235c4b10a11101e28684070a15117622c810b0945106600c801306ed103e385870501b5102e18480f72471101e2768c89061212f49348c86878b31fc63785e709d613d4213850b105a201c92080a3162a0f141fec23517190f1604d85e709ea142c4168f9b015a322418481330ea618741e2831f03a613d428588370fd60bc49b88bf5241e4c54a478c8a878b074c184875312c218bc9848c8b06420cc417886950ed10f0e2f39022877313fc3bd43b58bce015a0fcc6a728a907ce0f981f905e10eb6032919082a7161c7ee85db02a50ea60338ff8874f17143a14347868e02ac20543918e32440438943858bba02441f0400f801e48a21bbc00f24bd0db6007928086d7003c9d04369801e220a1aec00f20750d6600787d2867f003c9be4337801e34c219ac00f27b5086e007821a8667003c35a4331801e4c1a171c00f287d0ace00792a6852f003c73f428d801e4d92138c00f26b909ae0079128842b003c9b44209801e4aaa0f6c00f14f1070e00791ce837b003c37c41bb801e49ca0dcc00f217906de00791f6835f003c94d41ad801e4baa0d4c00f0ded0696007924a8347003c92941a1801e3e4a0cfc00f0a1d065e007925c8323003c35c417d801e3fb20bdc00f20b105c6007904e82d3003c8144153801e1daa06dc00f0a79008e007802281133fdc29583e0810b018487f40838ade150c844406389da13dc933850905924b2a02bc4ed09ee175a028c001035606946eb404d835606746f3404b8ce63c7a015cff30391000e0018e511c0e012c0158171033600046ed84e5033a37c42c2908308e5012e015819b0006394470380011bb60134931858500950136007804d1c52000c728802b0336381c2ac910f1cc605c46e280011bb61d643ab84e109ca391c24f847900a226ec29e85851be2067c6c1803b056604646ea40519c8e00ac0268e290002376c0c8804b833a37c2015c0031ca201347148e0709c21394015804b0e6e1d04042849f1c8e020c1c183751b0638640e1803b0565012e01580031ca201347148e0709c21d54272804b00ae014472383831b06070c85a8adb25e2127c2598d4a80a3381c0268e290006394403181b91be215f4028406380063944703804d1c5200ac02b855909c21d54272910f1cc602246ea84a9090a2b2a02bc0011bb60bbc17187551c32466c1b98375038638ec723916d0402395c0f48a5c809700ac0018e51009a38a470384e109ca012c2c081970352) (q (ReplayFast.packedGroup 6 0x296a338c4331a7d01b618d81350f6a0a7c97b87b9066a094407c8301007e0a1c36786bb0f7e088417790a70f6204e43d9842501b608941f081af0afe46cc03686708f7f4bdc3dc833501521ef47a347b98f6a0a7c09a87bd25ee0c6c3df47b38f6a0a7c97b87b1026a0f94180825101f21ef43d7831b0f6613ac3dc83350f7f029404782211e8d1ee618080f925ee1ebc01f80a9050e3d1c36786bb044a18bc198930904822b723dac7bd25ee094418093211aba029419a47b384822ada3d8d36d0f690f96180825101f24bdc3de87af15320f943d98335014a1ec23d9c0a90f610f96180825101f24bdc3de87af19921ee41f2820d087632aa1f2d2790602094407c92f70f7a1ebc6698cc9097a2a6403b809b06361ecc2868141106202cc1f247bda5ee03e41288301056e4d3c13f800125be023c3d6833523b91ee697b830101f209443d787b115311ed605383348f67064c97b830101f20944270850302724b7c8ee808f0f5a1ebc54c8cd7196e10cc3b58ba303a61ec611c8b2a8f5f504436693568f5b094415b934f1f46008a3d2c25123d60a1c15b91868f17074c16f825704023ed401f80228ef705f423941498d7e1d9c97481488ed71cf426887288ecb074c0d793a328591d2626784cd0dba121a2a9c5c508860f42019c0330aa51cf618b84330c8621fa39bc4eb07751c960838faa8e43064c607471d83b20262389c2e51f71055e3d981568cef15742ee80da801b003433b4435801a10d22a6c00d0a99188e0068622829700340a5440f801a103a0a9c00d02a50db6006836c86d300341b446f9801a22c21acc00d06b10cfe006833e866f003419b4335801a0cd210dc00d0435085600682148663003419842e3801a0b8a159c00d056509ce0068272851b00341464209801a08220f6c00d03d906f600681bc836f00340db41af801a06ba0d6c00d035906a600681a8834b00340d241a3801a068a0d0c00d0341067e006819e832f00340cb4191801a06420bec00d02f905a6006816881b7003406d4023801a008a0b7c1f302dd154e8c28553229d195e1ea820e801f179c9cd400d8cae003400746578cae00360f0800c8def13b40a246d98882146a340c2ff220119ee0ae92d88cef05f47ce45db8d16176c346416582ca0daa21ac0bf017a008c19a84348ccb171c0cac1cb0072071a0a3c147004607640bd91570329196612b92188a6321142984027804e151c3d68843207e08fc2d2454d8d7e518c30786030ed21d0c16f85ad0a9a036a323c09107f2407a311c33503da441c98a85d581661752300c4ed0d4e21d43f6445b86a20fd422d84e88aa3002c003811483ef07dc0f882988a6f0c4427e87770aa2226a1c4c31905d609640dd4215857208520f9c00103e5007627b801c85070e2414142a585ca0a92298c56d289114be000914288bb140422e4529864214ba20cc00b0831144615c8510829b0b9c0a6438587fe0e12199c60d26310a5e0008dda84e702a414b42699aaa4f5a10ac3190665084e179924e841f13e49cb41fd800209ca0a6c2ef0429052e27f840f0efd052623a90bb0a2901362768a9909da01341238ad6809b13b454c84ed25f608d411d8a7114b6006e0e993be802b5174284400d8cb2003418292e4801b013432c800d00360c2c0a485e70c2e186411a8915002a23fa00dc01b029308d4332890a805f1d4ca66401b8bce185c30c801b046a23fa00dc14b029a006c18282f080371d543238235122a005617b84ef24ad003602686590a6e14a4006801511ee19ec0fe8677134e02bc4bd86230466229429880810b92084c7db8755135e04b400d86431305006e0a48df111ee08cc00a81470036083c6ed8dbb1ca2371472e91130a8e00bc7148269207d084e09d8601061623dc2778149135e264c21d821310fd19ee32c814b028e14ee18281fe8a6305240a381c90b921a044b98079086e3ad2026c659041614dc29885290292052c29d814d028e19dc18292e503fe02bc3118663063e088c110826b0cf6000c6ed804d1ca237c41b88547026a1fd402a8dd48d730c8417846b5833a06ac79a4695849a1d920dfc307037d19de3a98659060e3edc18f86770cca266411a890a8cef2b3432c4665848e08dc47b4659801e195e44f82410472233213cc2790581191e188830f123518ce33e82248a3f1aac351851e8a4f0adc293462581ce14e2310c2f726221d822d3cfd9095d166627693ca8b0712f42fd4571896e1b94395453d9f36486a1d1c4ed0a11007e7cc84f70eed003e2d3853d001e264c1d1801e8adf1ce48c7401f857a249415d894f049a264c2988149002a051c2b8801f025e18044d784f7062a524c4c5850108a2156c930846c803f253c00a801f028e3e744c58115020e12c42b745718292003400a81470e8213242b8456f9e023c541308f0a87470af449282bb129e09340a4800d002a051c34e87330e7a1cfc8c781c9135e020427b83150d7e269c27691c12926039c4c58501248e11441d2855a801f169c29e82bd057605240068015028e003c1d187330e7a072404086bf160e463c2c1856f248e1664188832504761f8446492a911a915be1a283b7243e1a321d1c00f0b4e14f415d8015003e0e8c19185031f3a04540a0856f0b050e8e00785a70a7a0af415d83a3245a169c29e82bd160e003c15d85990622) (ReplayFast.packedGroup 6 0x13b4289893500da27c44ac84f5091f0c3400a43c9913e123c52189b10a262524430806d13da0f244b7448f913e123c4d084ed0a321fb4445880d0dee261228cc74f09da13fc3aa832f065a249c22880f925ee261404d84f5028a44b4333882d059a25f47cd93892965123e44f848f09ea14643f187e91f3620342cc850d0d3a10ec21f851d93aa4f844db451985ee13fc9e6832506161dfc38789568a2713b428e85190a261a9c0fc87ed0c421bc4123888711161f743c9880d10921cbc2868241087e169244fca2f144613fc4ca82f7032624ec353889f279a08d44ae8905048e1c3c2948a1e913f288c3f2879311374e643954883898626fa437c2ab10de220c2f4898c912317a450b48838bd2091c50692c110ff08d4481487586560cb427a841a90df48c45238a2f1362123c27a8a0090c34db4430886d88b2042c88a4861945e2184432c7e9101a1bdc5004861846a105448e896f051a517a42ec75308a21afc81184c528e520fe195832d0862106a40dc80f0a192066195832d0f7f13d420e47ab89d60ca419688190a291d2604d80a302660c1446c46b589da13bc4ee448f89da0bdc43044238862123a155c7bf0f56041c27982ab084625444be806d124e1ad44d4874f09da169c4d08329065e0cac1968509225a20c44018e7b12ea0d142648e0a8b4f13b42d387ec8d6b1d6c91886b5107e26c235ac9a106561ad43a48fd5105e21742864423820e0aac43684ed020e03f421147ff86560cb412384391476441c05988470ffe27da3d9c4331401108e4328423061249a440d87b3062227944a0940308721fa451a880d115d206e3a589ed0872091c51d442390ca13cc197832b065a25144f4896b10de28fc3d98a47231e40bc88386d30c5e02cc702881b0f2a108a437c32906564c04523831128061f9c4018e7b139a0d142648f6290db13cc167486580da20a44b542cf8a1220dc3f5832f065a0b3c89682d5059a0c92167c2d7059e0c92155c4f309d6142441588510cce21b4275886501364bdc284882b10a224c406282aa90db13ac195832d12a20c6c21d80a3119e26141558801083602cc47c862f1fd121961798861865e0cb400a82d505ae44b2333c329065a13ac21d86668fff1ffc286485d88662612425c69d2919211e220843313ed20fe3a589a88f571efc195832f09e612247ea882f0a1a207c3d580d502491efe41f87bf145d2106328940a8f7f1efc04f483f907e288c27d832f0656064c4ca893b06220a7ca01895d0fc23e6440b91f509121b4c07e89f30622500c3f08f99238a241433a8241116520fe3d98994853f13ec18a86ef020e0a7c1268fd2907b1a7491648358e7e1da240cc09b0ccf199c1f6480186560cb421980bb0a0e1ffe407841c8f7f40bc317918f0da60cbc195832d258224143df89f28847108c4fe47fd8e9628ba35ac7fd05aa1ad23fec751065e0cac19684fb0dba20623fdc3db01b51efe27c8487017648f4211448f89fa0cac196848e8f7b1b4c243439b86520cac03c839a8aff15fc901427984f23cea23dc07908f51ee62f3869d0ecd188e194832d0c4515fe2f3857e8c470bdc2778622887b0bdc277843c86970d2c92347b582261c3c0b547b386221ad23d8c2cb235d1ad6197832b09f61b748d491d88cd709449a1443d86520cb421e86238be2479c90845858fc20c922bfc80707d5123ea12863123910aae195832d0856107214fc32f06561bbc24741fd81f224fa0fbc69d27c106ae28091d2833b05742de81cc811f07c40fe406d8636094418080f925ee1ef40d5806d0f7e3d1c8ee939f01520294011819d00ca063c0a084e1011d067618d82511e8e4e7c3d782ab056a07dc14f8277033a023e96f808f0d9e1aec06d429fa20207b4367808e83ef3d1c12887af0e1a07dc13bc193009a2984547873d153507de1288581033a1ad40fb866a80db1ef4180825101f24bdc18d90a700da067496f808f04fe1b3c35d827701b6062c14f80350b0a0ad409a82250afe4f422c2c58127a10a7e18080f925ee1ef4128831b214e01b40ce92df011e1aec36780db03161ecc8ee82b5051a5072036c1ab24f21ef4036830104a203e497b87af0636064c0268a97097a0a7c8ee8a8f0dee20b47cd8585051a517c0a091071522138454d92df0dba023c34e80628b0b0c0401f80a9050e293c34e9394853f49e43de81ab152e064c25e806d25ee044c3d887b9066a2a4454680a909e610ec4198a4e83571ef497b80f906360c041238241047606ac2c281350f6a1ee414f833504420894054808f14ae1b3c35d81ae8b0b06ac11d8241032649e43de806d06024bdc07c825123ba1614146803f01520a1c528869d0dee3f642cc45858636517c0a0910709c23ea452e93af0e6906ae1208235032649e43de806d06024bdc07c831b04a2292c537939f041a02a405284bd14ca1cd421d8a6714e6143427a83d5220220ac04788510d9e188a0cec75700020a5c143819d03561b3c6f88e510b0a036a3f8c28d02811ece3dc833487cb12f465a427fa5ee03e4180932103e209fa047c08f06360944143803f03e244ec19a87a508e6477429184dd0046077c05f814080db0c0412880f925ee1ef43d783e5032601b48ee87b301520294011831b046a090453881d30fa70a34a2547b387ca0c0412880f925ee1ef43d782410476)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27cc0c9893b018648c451484ab0622027ca0185c50fc6201c14f8a93068a510c22a9333078e0d8c155429f833e0ca419689dd0d6a10ac3a483ec818704b40cf8995033e48c4514829f06220c3c51789052582030c50f843d13b90a7e0cf854113ba1554061c19f01ee03c40fe832906560a3418f926f02fa155c50384b5137e0d1414f8a2f220e4cc40358e9f1dda030c76b429f833e07f407b80f1051a0c7c9378557140e12d44df80f912760a7c4ae83350282137c9c0809e8aaf14040d281408a83067c9188a290a8217f446c83050bce3ed42aac23512090bbe17781d703aa468a211c9f309f2108a2a0c19f246228a427780f9074e24ea211c32f0656463c98086d312ba041c7eb8838874f156405642ab814e02ac01142298aae15543b3419f845207f40cf82ab2462291c25888908557067c11481fd24621c7c255832d13520c4425d84b1139a285c94882ab128a500c3f087e91f32214440693390e6e27f436989e90e5220640b58917016649bc1e4419f845207f40cf84bd147d067e0fe82290abe15042be84bb1392067c4f284eb073613dc3a883a70be627ea1d3c32f065a20ac41b84db0fd60b541d3419f833e27ec51a8423134115f625e81fc8abf12f42588a108a8312f42588a3f1486284445289a1048e28d21e4c111034a05f41a542cfa20e06ac13cc067012a0a34060422983fa0b3c25884bd095608a45218a1b1362114492a896f10ca1052114c1fd059e12c425e84bb079208a44e48a11134209e451a823b11c215043f4880d0dee27ea2a0c235082a09044878967108222ea28ec2f709da15042cc427993420ca431189e520560d149c3827927c108a60fe82cf09620f2427684ab045214742be898d0df64c544c2862f0abd15f60fe84ab096208a4123851c8abf3e3c40788748a3b13b4506899b08a249544fb89630a3305141f9841484530c8c960822910fe2632289c6a70c410f2625e84ab097612c43d983c9055628421e4c433064608a44f842cf859e07f4258898d0a3236b2167c1fd095612ec25e82ce85b70d840d542cf89ee13b43a7832f065a0aac285882b105a20dc26d8f9b0fd60b5416687610d3a114423880f9059e4f841d384f709da142c415832d065e1d3c26d82db088e38da1d3c9412806268216dc4f709da142c4158f99065a0cbc3a784db05aa1dd436982cd105a3e6c3b0869d074d0b3e495940312e90aae2198451084a211c4fd89b70876275428e83450afa1acc361923b0ff507f615583c905b60b3c0fe42d988a21bc2167c75109da0b3c27b8329065e0cac196912d0a120b34416883100ae3e6c40187610d3a1cd416c897d27c239ec4ba42d98bce13b42fe88cf060a199c04d8fb511f220044c242cf89ee13b4167898c83fb0aac0fe8a1705b60f2416c89db0a2610e45064519886627c2289c4f7115e20ac42889f10c6220fa16cc4f70ea210ec3d580e701f20b6449a41fd87920b6c27b81fd1352144c4f484eb059d144e188851301ce03e44a294030fc21f943f48f990f4e203499c81230a1a1b4c07e816b087e130c4e6451386520cac9c389cd13fa10b42868831100639ea0fec3c905b6157c28c851303fa10cc423843f033e26da0fec32906560e6c286882b106220dc7cc88030fd6523c498942503fa39ec0cf892a8a270c4427b8329065a144c36684eb0afd1b36286883707361faca01892e8a270c440738513073624bca0187e10fca3e643d3933902461b4c07e89d5085a26d4261816a8a2713ac28945198abe039c1e482db09ee1d4428c897d08760e6c49382d989d60ca4197832d0a0a20ac41684db0f92201c16682d907d61ee4133457f8a0a15fc416451987920b6c27b84391336261431884310a31157e28a87530a02114427483852405144e27b82ce85b70f2415582da830f061c06d42db85b6281a1cdc4510efe1b34a0880f925ee42ec23942db932a0b6c073839b032624ec17987530622140422884e908f6220c18894030fc21f947cc87a7024627cc07e84fd286648da1cdc31105b6039c2808a2905ee0c943f087e51f321e9c07c893b024603f41cd908d0da61dd427e89f2873728a41948469098a119c51186a71ec90b6e4ca84510ea20c441cd855f1f3a13149488a290d3a495449d82f712ba0c94310824d03cb1f8c26986b505b61f247cd820d04ca1d7c0f288d887370c44511851314520bdc19287e30fce3e6c4018a23032624ec3f686b5270e0e6a289c3110a021ffc0c9869d1276500c3f387e510061e4c39586d30dbe2574089908d09860e6e4df89f3085e0e6a1e4c2ab10de0f2428987fd14511ffe28a935b0ecd146640d883e8a27144c28c84eb10de0aac1e488490ffe25f44f688a5048e2782452d203245a180c0b483b98c9a0ee23ffc51308a2146443782ab0792212418487530816186c3ff84ff09d20f74450c3db081f103c44fc4ff08a20c8c0d29315028221860b584a9098646323ffc86f05560f2428985191092102c2288753099a26c428084e907ba06943ff484989d6291c4f489a913fa2124815896a90930c344249403064a251417a92f311cd21263f4880d0fbb10cc2864519855621bc1e4851913520b3c27a89fc8a3314643a589b08eff114436680f90de3130c2384519859e13d43a58a008a270aac43783c914361d2c50b43c9879228444c68a0705ee) (ReplayFast.packedGroup 6 0x1ffe574823516451ff611d823f19791ee63dc8b228f331ff43cc8b9a8ffb08d411b8cbc8f3f1e7c83f47f789da142c7ec92008fcf2d4436f8b108f73091c5a7478990b21e223dac23b16a91ece1238241158d1eae3ab900c84df0c14057820d05e209bc103479f8f9a1e223ccc247179d147e0f6918e8187030c28f47918186404a2f7c0c30bdd1e36061878c800b030c002478981861e623c3c0c30f3d1ca606187f68e13030c3c3468181861e221aec1d50669094e2f89408817302e41ae82528ccf091c6a2435d9976352404f835d0bf308ec5a6455389921d0a272c3450992154a1aecd27032630ac18f82f7060a074c00d816d2582342c6a584ef08560f549f38311074e4b84a0185e70c5e1f8c7da84a5100e3e6c04d80a5002611541f693cb06721a743bd4253817232ec11a8bcc81730d7405c825309ca08ec21f843b08662d0467f8cdf0ab31864057937889cb08ec17b84e5048215645a086f7106e1fac960947b16a9156618f84ed060a04ac0e992c10bf220b441b8f9b0fd602b420a85590bce0c447da86e9159631f405482f1233a095c14645f9828a199a2acc4ed082a500c6188bf114ee534498444e58ab2139411a8bc117aa0fcc37b4559846a2ba2272c4ed046a09045e08a690dee20b441b8f9b0fd6166405684150d3a179c5c4932926021562129c0b904760d7405c84ed04a6091c6948b4f0dee20b441b8f9b0fd602b420a85e7078a13946a88311280630b43748fa889cb10541e281d30d0230b43f682411a9a2b1c37e816d086a1c22129c247046a2f3a05cc0b906b9040e1898838817332bc27a84330f220c7c0818b23060a074c37b882b105a3e643e48807017232f41298cc30eaa0bc412584e518020bec7f288690bce328c057820d0d26081a272d2f3194617c48f4924084a7074c18284f523b650d416482d1189a3f9443485e7194602bc106820701ce053c0008fa904c6300205cc10316461bdc418879b105a3e6c3e4882b10a23e640e98305063e082c21984f5131213b4331801b19460f540958c0105f61d8c3b085e70bd617dc7da82010dd2026c0a782f1049602e496081e3198502e606186a305f6147c3cf87c50492030c03b80d704c602dc05c80eb01d21e220f1c63d0ee215e420d412b83a60c1418f92c7268a0a6c0d78227094a03bc9c7825309ca439a081c4f50db232f408192c1198504a6146926e8207030c27684f50db232f417e86f7105a3e6c3b0869d0ec617e42f685e7105e1e9c3e4882b1f324e34651843313121d3c11c81e903c62a443948c010fda1a8c65f85c70f56313418a8535049a18bc31e87db04c61a1c3cf8129025603ac2218789192a040c25d91d68f570aec0bf8665086a49bc19a945a8e5313b439482b7057a31348d68cbe8e534db420c828d24de1eb41bb8c4d0e524d4a3c8ccaf0afe2c8c5cd860319861bdc4168f9b1056214405d84f509da08dc1198cbd15221e443bf92f302ba300410487ed197d1e4665192ff27e91dfe05793b68c47026c19c83ec86bb33041ae82471a9d0d76660835d1aa608d49608bd286bb1dfc5e98623063e0c4411d8b5303a6006c68884eb0e6e4c2441b862f0fd63f1c113940300ca02f4617833f05360d741b584e521ce0a323bfc6031a5904569c78fa902291d7e316881523891d26219843b19fd1ca631785348e473f64a2846f1868a132c9b146cd897a18021c8d3450721157e219855e8d6b0bec4344677905620b47cc8f9b0eee003c3b146678a1613dc6974623886634b2301c4330ed515fe11d906a8afb3d2474e913f1e8915662ac8bd08abf110469445598fda2dd22aac1b70f1515060e9940b233a18bc059842881bf037c2a0454d8f221fb22a0c0690229146e2138643261110f6218863126110fce1f9889c884710c428d442185ee0dbe8d68f9127990d8e0e9842086c303c4549432d8b1a0cb2197c6c727c10cb67f3836f00ce441a195d463098a1534307860306531bfc37a80da85bb076419a429f80a642b211ec64905b907f698a84510a062184883419f8e461d82061c19f0186288c0fe829f033e030c51181fd097e26fc11e8a2f09fe1d5422884e909560c8c4ca87b512ba0ca41e483dd0122025404b92f7065604bc253918e8657067c16c85150d3a28a435a8620865307f4255819f047a28bc3da84ff0186288c25f89bf0eaa114427481ab220e064c1b08095058227cc0be9387248e27741cf83a5085613c211ec19f0186288c0fe84ab065608f43a9922d240620a435b84b7097e281c4df84510a0213a433b835f03563cf408982c0847b067c0618a2303fa08f414fc4b7140d08f60cf80c3144628a411e899506220bdc0c9832512761f843f186a71f323e6c9d393ca847b067c0618a2303fa12ac36986df02d6044c4ae41e581ce1452061c19f032624ec061899503fa07945038329096a26fc11e8311061e0c34517890512ba4b0437e8447262a0b8c974423d833e07f40c9893b03ca281c25a89bf0186265419489f3246228a4a0187e3100e0a7c106844311b208f450f41e5833e030c4ca923114520bec3a781fd09563e7422892550d3a25741268621082a0c340f24329833e064c49d8a0713e613e49188a2901861d3c197832d065228bc1b186b5053e201426d82d508450d8e061819f041a08ec46c4329833e07f450384b5137e)) (q (ReplayFast.packedGroup 6 0xbc412e91830a5a11b47fb83a5874a4ef2251c31f0fe10b9e22b84a2810b0224031850108a205b404286ff0aca182c0d582e7108e1d1c096846f08e2158c7ed916b066e4934341484782da111c3a3812d08de11c42b183510e660e942788441086634f23a3c30504090b9e28082e703a6224c0a0460b860a042c0888137026a0694153817b014a4ff22b2c4510436437a042c45124aa05b42808305211a117424f8111026e04d40d2817b010a029404c9183242902262b288470ea61404182845102da131426184e9245a111423486b7026602941f0852b03ae212430580230112039412b92e68c171404182860b095251a414c945f00b613c2305c06100ce517c16084f08acb0c14901860b108e05ac0d5858d06b10c2e7bb8f1302363ad2176cf3b1d3a0de479e40858e8e1d0ca4382be80c70214957820d015e1404228816d01e20ba419984ab098a130c00184e907ba05f42b286d309260bb41858311062e05041468ba117462db4353806285db13dc176877509da2264406850d087e10cc67245658a0202bc2548061114d0cce2808451066602bc0b6820d01e20ba4957830502d606ac2c68365115241cca34861f0aca517c14694b8915316349f08ff7234e229e033945f05824ef2199d24d06650d96228833706520d3423642e9822204d40d2817b220905a67d98753041a1404228816d08d213a41ee83db034a05f40b483650355021604284eb09da05b427b82e901fa044c0858111026e04d40bd88a71a0e30746558c690c060bcc1098bbd25c205d4a3648a7908e0ba604284eb09da13dc1748d07183a32ac21982f306220c943f087e91f3220343ba850d0da612ac0b542e988a2140418288a90a02229c0a0945f08a21d4c274808509d60c1491682c105d251a4295858d07c206ac052858e85d30b940b684510a020c140b584a9098611a422282e902660394052802300c213c2174c43f08663362042c16d08a2140418282e90226042c0888137026a06940bd80a50132139c25382f104ba460c2968085098a127c2368fdb0e85212621f843308763362042c2c108a2212424f846d010a4ef2424c4c3207a4ef2423c10b022605b4088817b026e0c1409a81a5014a0264273881b85e2460c91642ed88a214040d584a909561b4c93342e98a020bb40a0831f0616114427b82e9098a128c369877511323e644068737028a211c40d42e985d214041768141063e0c2ca2f84f70582212440c87650a1620ac4168f991f36216439e8ba10fda2e8a424c4511092128c369933911323e644068145108d212627b84ab09861424222882b106e3e643f5884908663d12174c4510a020c1417488a9898a408c251861d0c160ca2174c50108a20bb40a082e909d20c7c18582e528be13dc160922d0d6e22a440c850b10563e643ba88590da61cf40b58ba1170212ac2fd48a988a2220c4548ef7094522a60b6845109ee0c1425584c308d21424222813301ca20ac41b80a524423e643f58061109210cc27842ed8276114427b8501114e0bb444981ab0952220c25586d30eca14249f5882d17463e6c3f684c51741224e228830500ce030404a84e90eae0004001906509860d7c0db90de85db05b42288501060a074c05f80bd051a05f4a4d80e505da095c27488750a4614ac45484c5001a06ac251846f008e1a743698733010a0e7c449881909e1224e99c889311323e6c40693cb0e6e051468348a988a20bb4274817d0e2a52ac25482d90111229e22885010ea613a404a83e10c16480a452c0a9034921860e98860910712a444184a090eb140405e88750519224601b8514910712ac369832690ff006443ac459234521be054815b040521961888241064a0bcc17b8a7c90c30c145eb4859996a46ac6254849909230943568c7090930c44a0191ab17dd1e660528798908f1f8441594030e6e3052421c67b035d20fe0e981fe9037328439e8b96903310cc21d8ca08fcf309c5be851b18391ee6219843b1a091ed632890168ecb2ff45b6875f17fd0a4644a817505211d260d782228d7b045c78246b187ee111a31ac33f26e2075401745f9835e1a222bfc7091085037e06f8220838715fc65d81c301722b342fc4307860e185c0d386bd0d621d922bfc0b90afe10e40e1457f8f721ed431a80b90e9248c440c8311105620dc7cc87eb26721b4c2bf823b04821f9c52994030632149c57f48198e6e143425e8d0e8f6b1ee431a80b90e961ed231ac1c3017210e43dc8b230c6a330c05c8ca301461cdc4168807195e1ffe45592408f73070c56680b88f6706bca0547998152008a1f7c33907dd0d8622a83608ccf441c2afd26f0669070e0e187b8853707648fc83768387070c3338cba83871e643d986350ffe091c6a8831103a602e41b1855f1a1a13ac39b9309105620dc3178f990fd6502c99c9403103230b4360829b02b23ec415e8419263e070a3ffccbd0c6a330c91f87990f6602e41b18ca30e6e20ac7cc885119461ffc6268541195d1ffea1a8cae81df0adc0ac825101de4b7a3bec2b702b2094488080ef80523e8c9f681d501de008a31ac74b017110a627a80bb0c6a10a2379d2d70ca20c842e392fd0efa1bcc0db47fd863248223dcc7fd0f7115fe2bf87fe903335448e18c788a9f039c2a747b38f662a441228cbc902b1114343480f836e1a12400c5490f3d) (q (ReplayFast.packedGroup 6 0x23a21afc07f2096018c1af83bb07be14f627a85f30fee20b4594853d15ed0f7e3aa850108a213a497b917b205d0eee1178b2a86f30c5c321877908361b4c8f741698a024f24a2f862f11ed01fe03f8b9700c608bc58f407f91f60cac03183df09d6018c3a5807f17422e9425e88ed077609bc415882d0226517c4288807016614bc411879d06a60de40b486fa80ff13d4275806300fe141c25e822f165101fe416880710562144031874b240618b42f3807f165923ee03188f28e6333343988cd48d970c0c365876c91f30eac8e248f781662352427c4bd09ee213a479c8ef173e08fc57148ef846e08bc59348ed95c6028c5cb48e991ca0f7c301835e91cf329c11f8b1e87bf239c5cc435f87be2e8a137c8e911ca09bc1af8899045e203439b8b9691d34ee411d823515de2bcc5728ae10dbe13ac95c45fb996a32e462583e50bf50f7e5cc8ae307be2e5a473c22f16410d7e590860315c5077622884c700d6127c1cf835f03b90f7e27a87f6801f003c97041dd88da11bc19b817d07be0772472d35f1749238e11d8b4a91c3441c280851708a2438c1e448dda2f64c5201ac03526e9236e123823504762bb2462c33f0a2922de0b98043007e1452448c0351121173673985cc8e1f2c1c00a41cb838e451c0e5455583a6155237fca6b275916ce27f93c90e1e23120dac4c32119017e0ae922b040500a60ac92dd0052071c02f8377014a22da014c037005206d22c9c35f0b661bfc2c945cd8452173246cd2c303a606c40c0883f25b21e64a4d81b691af477414646bd8d7a3c3a46ac4f523a1234e2de80da91a33efc2c39098919f40648eb48cda94203540668e74919304b48cf455583121554178465983161962463c1d3030219ec3cc949b02e1231610f82b08aab09640c5855486831d541a040e585d603940bd48c39dce031476748c189fe4f2245fcee701923a4a3cec50d0f3a035a32cc71105610176228865900ba020245ec58d28d1196601d803708dd017602e806123a506660cc84a0821b043432c400b8032002ca5d855691773ac40678ed89173110468e406580ca016c0e548b782b24d9c7d848b59fe6127a459c05b21e122c64588e75019e3b22458c0c9018a39aa457c11d01923b7a456cf071d62045c78848ab840a15840ff409980461e6404c489f89da13ac5de432986521bb49cf487f8b7a53122e9c4f5195213ac2e993f487d70f5427588231f820faa1c6c399071a3a823f8c3530a5d1dae25e8cd48e7b10cc21f8c928df72e5464f873d19251ae6219844119651a2627f921c8b5b1a2c34485ad036d182e0eb8e9a8a87179c17f92f880d7114424f806b211914be27a83d5084e1072292c62f27e912762288493898a4952248c4c502d60d9626286ff06c909be42c876b0a49052e249889e810b1d540e986b880c7018c04280630a8609bc8c7870f09fe0c8c0a58acd0eaa1144274816d0c161fc416084c326ea1244057849d1d3912460b6830510fe178422281d3017e088c343852f040109be031826f010b4bcc97b8491010909be228816d04dd124627f8755231e40bc248922a8a87150c26286fb09fe114424f806b0eaa13a4948816d115605f404a860a91570c1416d81329153110421f9044913f4c548c69106912702d405b8b988bc31784a5e47f189fe1d5422884e902da182c04a8135113e06ac167870b00ce3fdc1b087f08c17441c305918e90ff0c1422888932976025409a84a90dda4e7c1f0426f89fe1d54137902f231e4934305887f06d2441a453c247046a2f7a423cb8f082a2f92306c203040a06c4881426fa31e1c2c382902b06461d5442381d30c1a09ba452c4410876329a43ed3f527521caa0a5c3230c0e184c0a5484786461d54817918f20561c1438592870c1a075c13743f387e64b3a335c2b90cd5198618282f1273e074c330408590da03e497b82db010a1e623f8c50100ce04d40b684c31126423405e84a302fa21b416cd24720e20b623a3c2b722e1187e12882b4833b067406d460d8c3e183406d4715898a06aa368c3dd02f905a626181aa80c7018c97981688d071b047d9466f848208cc5d24565997202ec5d24563888210cc21d8d028a573bd47be8f6b10fa3cc21d9c00127e501261e083b3009114965d091ab17010cce91982830cde3d52174c311062e4f7a16dc0a5114905a6031886d0a0211440b6806d01f24a4497b80a5034a008c04284c3000613a4222884907c23c2478985330a561c549248061022e3ad2042c45105b63d2a031c085041a039c05780630a0205b40b480f106660ba425584c50986128c292850d105a20bc7cd87a707d2049c11a80791765149621f843319cd0fa66058cd52436335a044c43308763422042c525010a0224280845102da130c00184e907d204b405283e10a66148c368903287d3114428080850986000c2748849088a05b4044852500c60c1476d813301e2119c7af85630226517c2518893012a3dac0be83e100b6177475a8f7b06f20fa466e45638986212422282c11e8914962628084874b045c75a8f450576021a042c089010a11442b1816b074a04b4a5a846e874b02240428563035605ac2c6816d08a21404182813301e2128c449945f05821c54a34852508da0e941a8456382da114428083050226042c0888137026a069430582c102f6029424f809909ce) (ReplayFast.packedGroup 6 0x523c18884f728be02f42ae866b0c4e0904526455d84821b8c25e87470e1e157452d46e3960a29642aec86d0f5914f6225861f09d107760ee856303ba157429e4627822622122aec75300c6140491692030aba189c2ee886a8db71fcc5854593968e213c587453d83ba0db6031862906da028c0498ccf0bea20ea1b6c0630c522c9c8318b2a83bb10ec03f836d0a7a0cac2c987030a0213ac27b850b0fee20b462a80a3100e14d418a82390c5e4ae454c86d30b8e32dc92085e70d0e0774222459380c62cac5858b2d00c613ac27b850b105620b442887cf1f3614d418a862f25721b4c280831f08a213149668b21093e05ac0358af707aa0d4c07e82fb049a10741478761016605d434e822b03b2003229ec36d0cc6018c03f831f09d614f4494859318ae33543b5850d047220b4418882f0f92201c3cd87a70f26028c3a9850108a20e6c2748c0b07a60be412683f107da179c3b3869d04ce1cbc39583af0dc6475c86d459389d6018c1b6807f0a7a24a427b850b105a20bc3e488070f2608e42c946d5863e089c92182eb269e155a2c9c4eb01461d4c031850108a20e6c27482c107a60fc42f387670d3a1b2435b88b7035e164c25e884f0e5e1cac53f894d0b2a1b6c36a9353039a17bc44890d88b27314c60382f9049a07a4132453d80c614f42c9870399ae028c049459380c613ac27b850b0fee20b47cd8169109e334a29ecb2d09d613dc285882d1f3605a44278b2886db01fca2f8113017e1efc29e836d06170c240d187030cea48b432786590316431c39f8593088a0c2a1b6c07f00c606443a9945f017a044c280831f06da05fc435861f8bc2246c1f0436d861201fc05f80bd00c6431c163817d0a2a13c438d834b08890646184945f017e02f40898501063e21b4128836d118a0cfc30f84a3214e00fc3888191050d1efe27a84f7197114f6a2f80b30226018c275850b1056214429e87030cea1efc3fb891e8f7f2c841ea87bf06a61c5229ec4eb0a1620c43cd882d100e20ac428945f016614f43fb80a3047232dc06b924115320ecc03c85e70c5e522c64e453d89d62c84595806d0a791fcea1a8b208af713d42bd87f312391bee27b83110df509d613a8b6716360c3447b427589ee0c4428588f7106e2d9413a8b1692532cb4594884f1615249e32793e2924b05f428a491196422c3c5a29403048619d44888a4c92432d242f88b44923f08e454c491d991e1fdc58d45af8c9e16ba0c6c18d0449246e0ed822280a7480c02985fc8d6b32cc65b86b517fd24663fb8b270d6a2bda3d2c0010aa90db63a983090632094417881d9214e062c0c4836d0322231419f860f0f49245e6209201160924560be813292230ae48ae490fa4022d9c3f68b0889af093426b8fe2875713dc1d5877086b711041ad8024812713ac049490d8afe1692485cbe524022bba292c0bb0a49241e309933e91e73504614921b1a851af635e8e9c91b7236c1f0458b8b164e0a477ca4d240229f20ccc199093d16be2d7868a91b7178c17847af89ea15ea3bec2f505ee2cf204cc17b013103be18280ee8be70bfc3be451b89d6146a129c4ef04a5158618187ae82df15840b7457b89d617ca023c4e3008d015602a857a91ab236c4794495846a23ba1d9c42711a9052e24a814a84f709ec1d9442389ea108a482c75b017109fe175827e8aef0c542bb4307a78a0c1a481c0630385016e02d90c28f23074c8ce45278632149a2adc3150ab515ee2bd879084e707ec1394577820e15da252c31f09492406187830d17091d1e276874691ff13b444f48fb847a17f2007c00f074d227e17b80148e8f0bdc37dc4bd002901fe3a380630df601fc11d8b3480ff10cc03f4769861e0c445df4747887601fa37dc81900fd17f618181910ed113562f880ac86530bcc970426f887a2dca118c703065105a662a92011615024e3fb92010bfa13548d0407f812601fc0b4826f04622efc5de889f062213dc17b850b11ee20dc5dd87eb280610545b8866b170908c618786fb1a12341c27b84ed05ee08c4116850b11ee2ab459a882d106e34147cd87eb015a4f2ca0185e70d3a46ec60a46fb89ea018c37d850b09da1d1a137c169012601fc1378bbd113e2ed427a850b106e1fac20a902b170909be0b4809300fe018c187874705ee23dc1374747845a2cf2137c22d0bd22cea0b4c09300fe018c0b4823504de2b9c5e58bc909ee1fda137c4eb09ea17cc41b87eb04de0bdc3fb947b15e509be5f48af111fa0c44a0182f516fa23dc3358be482d3018c03f80930e8e09bc27584f50be620ac41b88510fd605a447e87f711f523f65788b9105ea4f3247dc41515c123de25e94448fff10541e2409380fe018c049823504762b92049c06300fe1d1c049826f84762b9a049c74709d6018c3a5807f09ea17cc41b87eb0ffe0c44a01809304764f1c56f409380fe1d2c03187470ffe13ac27a85f3106e1fac188940301260bd4192409380c60c243a5875315be09bc436945f25be3d1c04987ac8fff13ac27a85f3105a201c57980a30ffd1d1e11a807e8df720ac1168f99238a2cfa1efc2f528f50d7e18d81130e8d01fe1af806300fe23a21afc5e900fe0d7c65083e5196e14344168f9b2402018c590435f80fe412c27a835f172e32ac654850b105620b47cc8f9b238a486c65683df17f90d7e03f835f00c6)))) (q (q (ReplayFast.packedGroup 6 0x20ac7cc91b1105e1e4c428882d087612c491f84eb043248b434e857d0d2e19b40e9831b005e095c0b6828d0f221b5654a847f151d1a5e258948d0e622e82313c017038612c42758627025601b41a582e924cd189e00b81c30e6e20ac7cc91b1105e1e4c258923f043248b434e86270cdb0d2c3958c528c4f1a7430b8017060a070c18d862703a606fc3d5942d02ba1eca313c737105e1e4c258948d0ba712c45d0819f1969086600b81c3247e086438b834b111d086600b81c3096210ec2be873710563e6431382190ba62094317940b1532169c53a45d383a62a5ca05919d0c5e02cc2e94627802e070c313866b980e4fe45b64627802e070c31393f90b4e2e8a313c017038612c45d0819f043115f60cd8077058e15f2300c83d0e5517d618d82b904a24e7417f939f035245c407e80770242039c36391ea8b9b041c38045b38dde47ca2b3c8ef0b4e2962157c4c90acd056e102820305d607540ad8335055d167636e88250cda3a622c9c2b90d824e74a0f81a9066a45c22c2c47f189515ee23f8b988abb067c659447f8ea20f543188fbd23b6106c23f82d50f090d2e96886dd18a508662588cb5196e2ffc36e8600833f13ac21388f883232d049008d2c80ff32dc9008b2080830bdc1888735113a16143f18f991f36067c99c401780fe064491381912462005c020821906960db6188830d18d50d2e00b804100c61df419287e9101a0d2c69286f71a110d2e02080170322018c3be83250fc63e6c3f08f9900fe13dc99c87770da618bc1a5869d0b320cae11d8b3c843312740c8c32b0e960864195801700820644031851906da0e6c166436d862251ec47b87e11f3246ac2198c608657005c0318041032208ec1954219802e15ec02041918a02018c020801700fe517c089836d043214642bd855d05ea0b340c88247167115ee03182fc8abb0c44a3d88f70fc23e6499c86d3036a21221b6c0630082005c815877d05fa0db428cc23b167d0db625e83110e6a087c47b42fd84762cea166c2f505e62bea020c0412462005c03182cd1032005c03f804105fa31243da8cad062a13dc8258cab00c62c7c2858535257220b431786d31f364e5434e834b8a020c7c2628f9d08ba01ac07b800d051a490a17ec063163e189c13ac2391519010600b8ca9097a01fc0318b1f0082329c452850d105620b47cc8f9b004a32ac18f850104ea31248d58cad088e329c654839b05823cfc26185cd192216747a0427580c6005c0208ca7195212f4452850d10621e6c58f882d1f360094655807f28be02cc05e80bf069501060318017195212f403f836d189201043a58cad2356226440688190a19010600b8ca900fe018c1b68501163e12f4655904b05fa09d465685290da62064300850d17fa20b4436845125ee03e47cd834128321d8404880230d3a0104239436d897a517c40c80b3017a02fc286882d10623e6c3cd836d19560d2e0be8515013602c406b834b00f232421b6d21b00da2ff2195cb3b166a2cf458684f506170c343a342cd99562c7c6538423194109d665485831891087e2198d0683bb4944222868a802f005c0ee82750ac5077600b807f244e07720e0c4eb16562c9c59085f11f1e20ac4168851100e07041d941dd86da08ec0ee807f002e0b34031836d0a32086418584bd0a1a091c41b8b150fd61ab41cd8b02843304d41848755063e23042d986530432087c43a91010f562244163833104520caa28cc44700c61d5488380fd061612f4286882f0f4e049434b807111c22cca185c24716bd077600b82cd00c60db481581dd097a1434123823b106e1fac18541dd89d608ec0ee436d802e1d2c166836c87bf17d4667432b82c60722166c01704eb1a2403f41dd968e2d9428c8b16802f10ec0ee8275002e08ec031824716c5005e0ee84eb09ee142c41b87eb07be005c0ee84eb09ee142c41b87eb291e4c24317827500c601fc166832b0482091c52b935316060af436086d525a602f4462432b848e0c2e1e2841516c10b3612383c5109e2d7a00bc27503ba13ac03f82cd05ea005a166c113051613ac27b850b106e1faca47882b1f323f24369831100c61574166866b1222509458142cd86121d4ca2f80b3022614042bd805303b64b7a13ac1dd047609d419581dd0616018c1668b1b061a09d45b388f705e60e6c584430b859a09d43a981dd00c6140403f831f28be044c0c880bd017e0c2c11d853d89d62d2c5848b6709ea0f540a282f3048220ac47b8a5d05aa0b5c0bf853d09b50b3613a832b0dc613ac0ee823b0e6e20dc3f5882b1f921b4c984862f04ea1d4ca3d82cd10a213dc3a880630a0201fc18f84eb0b260f5426d844b09d21bec09a82272486076c1f046fb8a02050425480b30fe11b8e0ee823b0e6e20dc3f5948f105609d4031850100fe517c0898191016602fc185857b90a213dc3a884eb15fa2c141ea852f0df60d4c16688830896136a13ac66303ba018c03f86e304ea1c0c17a857a8e0709d403f806303ba198c3718b6905ee15ee2bd88e284eb077411d81dd09d601fc03186630dc609d439b88370fd6018ca3d9291160d09d613a82f71632213c5b246e389d6082ca2f80b30dc6238c27a8145105620b44288f9b27ea14bc2ba823b16d223ac05693cb0bee17ac95188570e521a7c3518b670cd62c22371c4eb0e6e20dc3f5823b0abb) (ReplayFast.packedGroup 6 0x9c047809d19a213ac258843b0a0e20bc3d3882d100e02d408080d9018504061848c57020e475c09190230d7e327c07385e70992145423a809b07dd036627581c3096248fc21d8507105e1e9c06c8ba503ca15f454d40d989d612c421d8507105621442148cb8816b009c2758017038612c491f843b0a0e023c04e8cd1105e1e4c415885119aa09149168a9b0d3a15c462b80b5018708fc59640b5997210a42a08ba4813b334427584b10876141c41787a7105a3e6c41587cf19ae20cc90894890be22cb416482cb18161d7434e809d19aa02d462b85cd153602de0ac82bd25c502d612882b90bea475454d409da35e01b462b408f804e023c04e923119a90276013809d165a10ec2758017038612c491f8507047220b4047882f0f26201c47280a3135a32e48fe85e70ece1a74395872f0dc21b5c2ca86c90d6e17bc0d7837110290276566808f89d6005c0e184b1247e009c21d8507105e1e9c4168f9b19ae20cc596809d011e02dc05a8c56816f041c2e68a9b057a171c96e802900e21a74090875d01ce150a05ac30504a20ae418d85f5273e4e7454d80ef27261d5c0c3408f8386027491f84b10876335c4198b2d060a13ac283882f0f2620ac3e78cd501f24bdc036812b18ae1c5c5d281070dca0c4c8d785711e323d4c125869d026e023c143409da47e12c421d8cd710662cb418284eb0a0e20bc3d3882d1f36302c1f482fb0ec61d842f3869d013a074c374855518ae041c8eb8123063e327c07382f10992516204ec4eb096248fc21d8507105a3e6c17d87630bd61d844198b2d060a0272050c1d1016a022a04ecba509d612c421d8507106220ac428882d135a32e42b2866f0766195c2978a9b0c82327c1ab85c701861324259809b013a0284099878d01ce113c127810101b1009e0138829016d03ae96f82b90bbe3e7c9b340b7816e009e013819f002e070c91f80eb03c607bc39b80a3105a201c275823f061232cc1e191fc83df1cdc4158f9910a220b421d84eb164e11fc59041e389d610ec39b8919105620b46678f9910a23e6c23f807e81d7009c0cf8017038612c491f84eb01d61cdc416882f100e1e4c0f180a3245a480c34e85e723fa523465a41e396520786425922c82d348b43c9937a81d712c421d873712320864415882f199e3e643c9859c804f067c275843b0e6e20b4403802701d64f1c03689290146218c2fd410584a20adc9a7833520d903ae01380b7802e070c0cf873710563e648d8882d1f3601b40b44027802e070c0cf923f004e48c439b882b1f3246c44168f9b087612c40b4857b03c203a405b8833123d02de21d873710563e644168f9b10a201fc1ea81e3016d03a615d817f0cca10d48ce82dd28b502de1058737105a3e6c41787a710621e6c21d8663096213ac4658b2b05f6015c3b085eb01861f14124807722e6049407580e9020a1e3404e80b701ad078621d88e8812710ec4768ba301262b8a013c0170386067c91f855d004e1cdc4158f99236220c43cd882d100e10ec27581e103de314a0f0c3090e6e20bc3c984b103c107be18f8b29014608e454b817f196a47f42f387670d921adc45b81af245e088c059813505d6053406b82b50b0201c492240278e6e20ac7cc866b0e6e20bc3c987a7105a201c3e0882b1f3210ec25884eb0ba61b749fc882523b223b457188f505a60b243958e9904721a7435486a10ada1d9c2f381ef07e209841eb8539024e1c24013455d8e6e20ac7cc882f0f2620b47cd8807087612c491f82190dba2094317855d0af72bdc4198c088abb13ac2d38e991656165405186850bce47f403f4219965220cc66941e18dba30cc395419f89d6005c0e1923f0432067c21d8737105620b47cc8851236207842ae8305057209449f6939d06364e7c0d4900922e201a4084879902f64b7c01780010b21078600b81c3247e13ac10c819f0e6e20ac7cc91b1105a214421d81e10abb161462841e1802e070c91f84b109d608640cf8737105e1e9c41588511f3220b421d81e10aba15f42bd86d503cb0c6c0e9802f04ae45cc0f281d3063602a43e987988af7086400b923f033e070c0f0855d0afa1cdc4168f9b0af62a5453a9489153115f643084350f2115ee00b819f038612c421d819b00ee111c7bb8eb50992021a2aec737105a20ac4288f99087613ac2bd8b9e83c312c427588530ab9067e00b81c309621cdc4158f99236207842be812b033d15f60f08099860a0ae412893ed273a0c6c9cf81a9225e043c084817b25be139c09a809883c3005c0e1873710563e648d8882d1f36201c21d8acd060a12c427581e118aa2fac17d80570ec2179c34e819f03a60c7c7da8c4b0dd20fac178833928ae2a120cfcb81033e312a0f0c30506360784157c1d30aaa1eac30981b7035e4f4a0f0c01709d6070c39b882f0f4e20ac7cc88310f3620b47cd885108762b34331830503c212c41578b6d11ea2e8c17d8b9900ae1d841ea81e30bd6030c3e2824900ee45cc09280e701d203ac08281330f1a026c44980d6855f1d9400b81c3096213ac0cf873727d61b4c18b882d1f362b3465b82fb04661d84547869d0b8e0abc22286768aab074c18d83051f6a1ba4052855505e2088405f878a8433005c39b882b105a3e647cd8627043220a40e191b109d612c40368c510696315439392668433189c00b81c30e6e)) (q (ReplayFast.packedGroup 6 0xa6014874b004d017e04d83ae8053009c48184f3096213ac21d8507105621443e78817105e1e9c081805f06461d54182930103aa074c042802918aa173454c902f04324e3c13882bd25663ec42e082728053005c01384eb120612c421d84f30a0e20ac42887cf102e20bc3d3810300be111c98081d50e3e0c8c3aa902f0c5e086412f938f04e214fc0b386c51e4a00a49fa80b3220e03f408a93e500d2463c3698fd109163dfc9e88eb5089a01d40ab402989d6240c258843b09e6141c41787a71062217c6598c4b0be2173433c8a8f0b2a0af401442198c5e0c1404281d3120613cc19180170d6a4fd4059821581be441a0eac4eb096210ec2798507105a3e6c40381d517322e7c5d183d504a6522404d92f716d90756275843b0a0e20ac42892ff0b3608dc659405f8a060c8c3aa92c1041240bc29085230c2618bc840920d0da621dc0ea8b81020e17342458a610896017a0eac2330b362a3c6259393020e0c4c41c8bfe820713ac48184b1087613cc283882b10a2009c081918f205e161c3178017060a07540f7d4150e324a1c34c808483ab05b4182890309e6140c191875500da1ad49fa80b30431040e960866309d6240c258843b09e6141c4158851049e040c0ea8cb704962e8a0ead2c10cc613ac48184b1087613cc283882f0f261e9c41588170f9e07545d08b81020e17342b886e5052a3a6424691d70d4a3cba0eac4eb120612c421d84f30a0e20bc3c9882b0f9e21440ea823304960c145478c4b01f2056408385710dca0c4c34e8a27052507561258cb4820713ac258843b09e6141c41587cf0206334c5d18c0903aa3152081c4eb096210ec2798507105e1e4c41587cf10a207bc10a82330b3602ec317863b0c82195c98a86d30206169c3958e9912461a7c352890c8207314c60381070205093e03692c10cc613ac48184b1087613cc283882f0f2620ac428824f134a32dc6698ba31812166c05d862f0c76190432b93150da61cac74c86a10d5208cc486424f920613cc27584b10876141c415885103de4b0410a824ba5fe166a10cd10706ba129a10acba10b4e2db20f7ccb50b4e2ffa0eac1070dca040a0dfc0fd0902441c059852e8377094407c92f7268e0adc2b0412b81ce03dc078812301fa128a047c44b03c900be17f91fa804f005c013808f0876070c95e882b106e1f3c3f5802f0256067c11d8b1b061a10549e68b6905964f1c8d78b66833f07549e6823b163504ae0178027002e0904047812b033e0c0418c8247047629745b181050a4e03a405e81d92486161c1c8419f804e023c00b81c309d610ec95e802f02560c64120882d1f36091c11d8a5d16c603a44878b690ea6074405e813d0a7904ae0178027011e4caa017c027002e070c21d92bd106e1fac12084f3011e067c0f7802f025602d418281d3063e4d14095824715b2358c43081590ea63e549c7861d051a06ea017c1d308764af441b87eb105a3e6c40387c910561f3c2798247063e0854017824b037e2fe461f830d235e0c1c62141bf85e61ab41e281bf28ca069a10ac21517f210546224215860a13ac17986ad2806323c16882d505ae16643b18c750d3a179c1ea83eb25b2136c19c814f0896529423941ef838613ac9dc84b109e6091c00a823505ee08545f1419f804e005c0e1843b257a09044168f9b1056214404781ef00da13ac10c8247033d08660e983190afa21843c8940b01660a343178257076600bc479419f95b215540cf85e7015a2b720f7c06d004e023c00b81c30876091c11a8b7f17c607bc10acacd17d107be95e88370fd6500c16b82d505a20bcc182882d1f36201c3e4882b09e613ac2cc87630d3a179c5e583d509b6112c0f280e7025a50f413141e58266188c23941e3896200520eac2f505e62c220e8c309233a249c0ed8358833f185c2aa418796ce03a452e413785fe074c0af92d48203094418d802f03aa0bfc9cf859281b3132403883ce811f009c2758017011e10ec0e18fc904761b74377818701b22c5c080843b1b5904069e38b1881b3005c013808f030e1cdc41b87eb0482070c275843b1f921b74369823b046a04049e380d915dd0406128830109d63f2436e86d302020ae418d912f2012042408781371b5a2bc20c3c737048213ac21d93090c5e070c7e486ef0dba01b411a81870ea64f1c9dd8a89063e21847f4938f0519061e41b87eb09ee13ac0c3819f078a02d421e8c72833f20b47cd812b14be2e4415e85c70b321a740144187991a4eec09580b4828f3ea40778a6e826f149c8538215050247aca0f814704f503ae36080eb2569048657684d515e1040644e8b6481b3149c52c40b585ee21a43ff409d86ba44ba047c02709d61cdc11d88370fd6523c047809d160610f457e409d811e009c39b88370fd6523c275843b002e070c7e486ef013a2fd421e8bee813b1cdc41b87eb291e13ac21d93090c5e0274a058247048229ea04ec4eb0e6e20dc3f5948f013a09bc5bc409d8e6e20dc3f5948f09d6146c4298c22811f009c39b88370fd6523c00b81c309d610ec7e486dd0476023c56692311609023e01384eb002e070c258831109ee1c3c0138737106e1faca4784eb08764c24317801703863f24377808f05ee2fdc04e8b7d2816219204ec737106e1faca4784eb04161f9a047c02709d6005c0e184b10825009e00b81c3247e) (q (ReplayFast.packedGroup 6 0x48c46918cad002e344c0368c1f03821fa44068089239500760dd92310376009c00b8041038612c400e8169105207841df92b7020e2fb20f0cc1b2926319a0b4c4cf099a31241a5933c803b06ec0138017038612c40f081ef0dba00740b4889483df01b460d948f0fd220343dc92bc83c312c40138ca90dba180443c880d1032472a0ddc017004e01042768d110962133c2668cab037634840f08c1d24f231a40f2d1b1020e16ca0f0c017004e3444258948f0fd2203410f850c83770efc95b8c1d020e01b46344041802e009c0dd8d130082023c41588370f9e1fac65681c1183e4f1c69180a318d6090411d823515722cfc9e78bbe8383500c3b481ef06d906ee0208027038207849e381df09620c9c36e86ef0376319a0f0c1c1062213dc0138acd059a078c0ef41c1802e070c047882f0f2648c40138017038612c40f08ca88083009c00b81c10082344c692808f05ee20b441b8f9b0fd616649e6869d18d60c6c0f28d23042a0c0415c8251005247aca0f8281167e09ec116829b177d08560138d2505ee4f346358c1f28061da40f7c0730a3107962d3806d183d01060e08027002e01040f281c309620c9c37783f324f231a20f2c311004e077c04788370fd6523c8cb8c1c83bf005c0e14041862213dc02084b1064e1b7444f8d20808334440208d0e8383009c65681c1004e005c0e1808f10563e648d8806d18910706013801703860704047882b1f3246c4624808f10563e640f28b1f03be03a413a41df811e20ac7cc81de83cb01cc0efcb97238a32820e0c02703822ff20eacc670b4e31a20e0c027002e070c0d3cca90b4e32aa0abc4bd0a9904860ec8022820740bc32492c1231e0c8c3aa86910d32069c17881df264a040a05acc4b06aa311a04ec3370aa5022e321905e80e70c6c18282ae80530bfc18d82b904a247aca0f8281273e4e7413d81a90139009e27580170242005c0138029011601cc0ab81c30e9602d40c8c24704762d8205ac4f3260202d20abc4eb0e96055c3f187e91f3620343d7808f0321055e98092c10e9613ac0ab808f105a3e6c0e0823511f9070620a9201046a2b820abc157082a2c441168b8882af2d4c1168bd280e713ac00b807302431fa4406808f038501ce00b80270052022c090874b0a060c1427581c309e612c4284882b105a21447cd807303a602140e08157022a02cc0ea92ff076507561238d3a82af0c1404281d30a060c8c37e87ab04ae4c540ab88ab0661070618284eb016a02b412b85e71f6a055e05480a5066a128a039c74b046a01cc1238be080e713ac27984b10a1220bc3d3882d1f36201c41b882b016a135403940ef8eaa1bf40778511077a162c98a41218e9613ac960902f041218bc2dc918f26021b4c0e184f309621424415882f106e21443e787a70fd6048411a81571721048643b841503822e1c1d982410166297c883815d01fa49ec0e4408f89e611aa045c0270e96022a039c7550fd608d442884b109e613ac5e2890907aa090453680ef16f2500c16982d505ae01cc26d408b805208ec0458029004e1d542758017275e140c05c84f30a1220ac41688370f9e3e6c3f58235011e07543148121205e463c32981ed0ac6111c71c8e371eee3dec265892106920f5420b878522f63e82047c1e5011e028c58c408f9f36201c27984eb0e9e169c2cc84150e8e1a7457a8b0f05aa03e418083d5084e023c3c241e596ca105458b41d5846a13ac2798509105a140c191875503aa2d2457883d50ca2090452d817f245e088c05e81db020a0f8438782d505ae3e843c241d589d613cc284882b10a220b47cd823503aa20bc3c985030b4e02b43a385e705aa079432885290da61cb42ca8687088a01b427584f30a1220b47cd80ad0bce1a1c2cc869d0e9e20bc3d38afd04820f5409585670f0a16840bf9353245e112c0e480bd0d361dea0f2c06d15bd0756331876f09d6242c5b288df168e194405685990bee17ac1208a59245e02cc05e83b30a5e04142ba89170c8a1a8c3c441c185ee18aa045c027002e0c14045902f231e161c2b1844703de05b4817918f0b0e0c143aa806d037e196c0eb82991e8906fe28183230eaa074c0428653094e095c1b4408b89d60704258802909e6142441b87eb10561f3c01392c1046a022c42381bf01462e420dfc027060a4b0427584b1005213cc28488370fd620b47cd8415015a16640ea85e70d3a09049948a5e811713ac0138029038208d496084b109e6142441b87eb105e1e9c4168807105621440f2821512262f241ea824114e217cc5be940305a60b5416b878500e7113422781bf024a01d406480cf00e60ecc297808b2482208c2ec85750d02152c3c34215860a01b40eac4eb096200a42798509105a3e6c2cc869d0e8e0b542d3874f105e1e9c403882b10a2009c5b9843b07aa07520f2c4eb096213cc284882b106e1fac41787a7105a3e6c4038851060a1d545e38be507aa109c3a7859904821a740a38b7b28060b540eac785089606fc7d281e48383005c05c4157861a041c7dd93cc822b0c8c10a40a3861a1ec49e64093861e500a03fc6510de6403c9564029804e13ac00b843b0052070c27984b10a0e20ac4168851100e3e6c3a5843b09d601fc1ea8093022a028c90083df07e1045697f81c081274b0481785250125040e6aa910680d3002400380a91189) (ReplayFast.packedGroup 6 0xb32169c23b15e62b9c1888433097a1434525882b1f32476499c91ab03861b4c1af8ae0859b10cc5e242cb800a091c5ef86152821051e11a8029028e0a0413d82f704762b9c21988f7061a01b4570414797ca2f1c37b88370fd60b2c481889d17ce1d540f18241028e2e3a165c23b15dd0ade2198c22855f4abc002429b886631ca14cc45101f24bdc9c3800329650a06979800484fb10cc69d40b78d8e02da137c0e70419092e10680318f4e3e92014c2470062092c014800504de4c041408b7904fa30fa140c68311a909be018824b04e200a60028439260200a41378b7c805308d4363802904f708ec578424b8062092c13d8c3d16f209f43a58c3e84fb180c611427ba78e09c611a8be0849708d4002827116fa4abc1254271800a4f1c5c88271106e1fac47e824114e209d60ac877e84e300149e3824f176209c45f485e9179202e4139c433257909c6029832f038509be6228603184d00c611a8031260200141f182f709da49e44788b7f062209bc04784b1105a015c93391e11f3608ec37586e70bb220042cc426f9206092e11d8ade806300c412583fc84db240c46a424381fa475a018c24b048600c410486c50a46148411a824114be094e15e82b2806300141f193b90496090c17b84ed0eb61c7c92c83250fc21f8c3f48f991f3620342cc808f0172094c01892cf09760cbc5c14253828a31d2125c24b0485093e25d83e684971d6c27684150fd220340479291017100c62a484ed09ee1ddc99c850b0d1e1abc43387cd045a00c2121c243046a2daa121c24305ee4f343f087e91f322034276808f1206092c0a28b72849708b458491c515f9090e3ad85e90172078e279830d05ee13b40f1423d8d4e1cac4388873102e3e6c68a421f8e1a1c1c0cb81ee8433093417c87e304321f24a5142198e9e1f843f187db1f360ec210ac6370c7a1ca20f7c411081a0d343fd41a783c2069a0f2c2df222107860f0838d01c507861c38393072a3a920efceb3234a0e0475441a79d463ac2022c04506a105a60d3929f1a8d048e7cb8c96811311e42428122809f0224181902f02d2193402741d584fa11ba0e0d43b0ee905e625b81788377140442e41a7896a12dc67841a1a18a0ad20c7c309240e22da0bcc6dd236e4fe20b4c3b911f5040e18e900922e2162c3c141018baa0882076c5b90c261a32051c0a306cd03aea4d84a481c73d747b8838f1d65028e1d485891fe60892050c305010901a68ef8022809f463c08187188083141c7d5882a800b0054414801501d600740138017017212c403480051956091c68e8d0708661434415882f106e1f3c3d387eb014617349e68d21156e013c3be4005804e00740758015002e02e42588069020e13b4047882d1f3620bc3d388370fd610542e68a8d000a0104654404fa58221dc9c94041857a049409191d700e2039c64880e30b96082496e8040800b12c4276808f105e1e9c2e688370fd610544bc87931056205c3e7810709e6097c37294ad0916123474c8295024a1364227804f0ae601d497b80ed01361e8432f8005014205e2034cc49046a2e149608068802b00543a5801c802b005c0e184b109e603ac00e8027020200545f68c1d17fa13b417b848e802b070c25884f302d2041c0c782f3061a1ab400a87e1099e205c9cc848a831f070c25884f31956412c17d808f105620b441788171f361e9c3b08701024a475c091869d151a01c464880e70b96132423a84710692112c104848906a6111c986416998d2312427682fb048e005463292c1120104060138017038603ac279810102d22fb460e830b183505a625884f303aa0bcc126830d0d5a00543f084ed0f9e46bc69040eb80da00743a5801d260203aa056c4ed015903ae00e8027002e070c2588101031e03ac4178837205e463c3c987eb0da61c1c0b4820b0662158c223832d0a7e3ddc7b584cb06920dc47af833b0fde197c0d08f451d323d0c1508f308343091c68d418f8202063c080807305fa0cac2d3823b15f5063e25884f302d21fa4406850d0746087a0b4c169031e30740498bbc831f13cc2d38747061e2dc20b4c235177504060d38bfc81d712c4047850d09da22e2044c23d205e463c326870703da06843654041994e009458f401d8082009c656801d048e347a020c01d0082009c00b81c300a601a663282471891014e25884f7062a1bbc0f284cf24cd010600e80410ea60c240298069020203aa034c01d004e077c0298069048e3064a4787e9101a158c95e4069804e329c11b8b97194e239c122857d1519014e0ef8041004e00741848753240648b434e831b01124b7c2ef80530bfa01a40fa835d04da145431a818f1d11022604482471a360efc60c4089896232a436e88a51ab10106013801d008213b468e824720950106013801d002e02e4258808f105620b47cc8f9b236202241e28c6900823122044c027011e20dc3f5882b1f3212c4044885502d232ac5de83270486523c3698ab70a4e30720b4c027011e20ac7cc84b1105a3e6c0448855105e1e9c0128041163e2e5c0368027114a12c45fe85a71952111c2be8f77151a132438083a522e5022627b8ca71a3a0c4444f4041862202b433491e0803b009c00e804109da34949188d23002e344c25884cf099a32b40448c6b020e1b94245881f0fd61f640514089804e007402084ed1a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a82037c00504be00549b6806f02430b2c146406f802e097c00a92ef00de0af40438449119901be9b6929100da03e4363831f08324cd4037828d05d6037c17a41158d8e0c7c28084c5065e051c001828d04a621aa07ac31f000e4eb417582e101ea3314143410586fe3db2037c41902520dda027ca8100a62aaa019c301017a02fc19f8274802f005c0024031924e0c040278221044e192c0b886cf0565005e036801708ee097c00a803325821c5c180831f0962095401884cb0006028c128813501be0b54493826b032e1b3c2de806e8063110c2d78197006217e2070c12127590326241912c810b193c0c6406f82c25102027c2eb02ce0532025c25501b500ce002825f002a00cc025936d11ad012e09a803384be00540cc801708ee0c0408292f701f200cc3aa8503205e463c8838115010a194c32a932d04d21c6437c86bb016d00ce97b825f002a0664082801708ee0c7c38b803323ba013c128804b0556158c2238f811e2612147b5404b830201ec0374033802e11dc12f80150332041438b825501f24bdc180831f01be00cc13481d31fd20564110820103720a1a019c25f002a0c7c180801708ee066408280df214e1c5c12a803308ee013c258804b089222a47bb404b86c20d1417c93e5079900ce12f81990336005c23b84cb06e20d140198015063e041406f871704aa013c0254033852e00cc70c404b84be005418f8301214e005c23b84cb05f20d141b8813901f24bdc0cd80c907964f9407084e908e60e1436780db0ad6060c18180cd1ef63d7c7bc804b1e61032623b84cb068a0dc425580fd01f24bdc180819b09e610941e0933b07f2143427491b31056112c8348287102e06c424584890af20324181ceef1df23bec770867321b503260648ebb1d7a3a9c746804b8a8a012a17ec371087e5272082d2ed0209094623b825085f316dc2e180da8333066409a825f002a02fc97b91dd055600120ccc25f002a0c7c0cc80f900da097c00a82c504fe4eb417ac59f0d79013e24d804f0449066600b847704be0054180831f01f201b416280df04fe4c7485382210332089a16ad36d24de0cd41628f4884a346fc2658f171ede12147c4411585d6094408a40df85d6037a157c50102960a242c6860484ef11441a083db055d094e1ee855683334d140b8404f84423f147e185890299005e12f80150386013c00b40ef869e11ba027c31f10da4db4146926f0aad009e1f18026809b3f840cc402988662e6200ac04d002a00a45b68277038613cc5cf844104a603bc5d09451105e1e4c3d3882b102e0be40274277973e094c0778ba1097a018c571835b07362e8a129c027172d03be02785e9038612c45cf84410a1a20bc3d381c3096213cc3a58ba30db22b8c10680ef01ce4dac5c0404f974a013c5d08b9f088251444158f9923560bd2027c04f04ee070a027c06311a9013616a801500522db40278ba309da2e6427a8005028a20ac41788170f4e1e4c1298ba1009a070c17cc4bd0a061d5418082f5295a08442b880e708961a74a59813284a717a498081c3170212c412985cd14c10b5600a802916da2e9416a8ba517420be44148ba285f313b42c182f580da2e0216ad3c7252202e413bc05324f22e02119c1eb0f3907b60138c1882f714b4a1b402f804e2ff200ac2d5005e00a413b80630386005417a8c0705f2083407380af060a0c8c30586190e962ffc60486f7105e08cc3d38a75295a2fac9df877f10de03c4175835d02ba05ec0f6860d1f450bd603181c3096213cc3a58c0909da142417a882a85f308dc60242f5896240bc9808bff0c5e463c5f580bb08661b4c39242d787a621aa16ac02f005208bc57b42b786aa39ea14cc441056d09de014802f04ed0a0621f8433181909de5ff86031815083e1aa8407041e18bc26c87bd262909d61b59400816f138c05b4211820e1b94245416782c247c205bc6f108e500c622185ba805f09dc014802f060200c405b8063064640bc8c792870b0e075c1c840b791aa00c63aa8503009e02dc0b38031042209d4002421180da12c4219850d10561f3c05d822f16522c2c3728107052a08447d54167896213cc65a8cb7050200142768b21095e20ac41688171f364e5403692f701f21a7462594b30dca041c9a84103901a179205bc04f0172005c026d36d0a061d5497b829910d6029c36788a080630a047a3402f84ee00bc05b82f4805f09dc2818031005200bc16a403185721bf4081402f84ee059c01782d705ea08cc279804d000a12c40838509041a00c441742f582ce235216eccb3196e1b6459042d784ee059c01785e90171059e129816685ab08cc53f425384121b14291852104a5059e10486c51e8e059c30988c9120d0b4e256850484ef00a413b42cb826a477213bc82904ee0b2c94880b900a6180c0368c4a8597180c1f28cb709da13dc284882b1f3201b442c4277800a0b4c13b929119a2335c91f86d905950b4e002876b19ae0b4c6688277846609dc13a88e485a70d6c165d2f316590abe1a7834d081d0a7e10f918e828f477407980e108e100be18186c1005e1db48178773053d013e9e3804e805308d40a3802904762b7c566824716f100a611a814716fa13b40148b7b04762b7c48184af105e1e9c002824716f208342ac80e70a722dba0a3c2350052051c15782cb05a6013c46a42cd8882) (ReplayFast.packedGroup 6 0xbec37b882d10623e6c40187630bce04fc19c8345056e3262020c0490e96140c06f902f041248348c782750c5e1b4c02040df80921d2c0e184f3011200146598ccf173e13b417d86f7096220ac4168851102e3e6c10787610ec6326434e85e7068a4ba409680d88113070c27980490e96198c00280890882037c16e81bd05f61b6437b8fe51062179c401813f06720d1415b8b1c827f04fc06c812d08e64ba42718449081106f63a580050112037c094c23f1655037e1918503041a02840b680f1051a128c33380de8207179c98140898cc62354024874b038613cc0028663041a02bc0738441020613b417d850b1fca20b441785e71f361e9ca5b876107b61a7406c834d08ce0fd40de93150cb616242588f7501123d9a081c237174502de05e80bf124901263a58049042202dc8c7902b000a09dc17d81290a0613b43aa845110d60f7415984ab0986125c88380bf050e1a743b086211116040c638427785f604a428182fb09da00143aa8451205621ac15c83dd064a0e9c13b82b30fc61fa42f384ab1f3620342868761084a1a74208812d1fbd04a628184ed000a1d54228886b196a0f7437b8277105a20bc7cd87a70ec21a749f08fdf08da326c07384ab08f902de281821100920bec27680050eaa070c27984b1011e20ac416882f10a2205c7cd87a70ec61d842f3869d04f609a4149918f0da604ac05b84e90896115424580fd094604a4055936109950a4e453823b15de15641068baf01ce11f213dc005038612c4281827b231e1b4c65a812b038613cc3aa820d016e2ca4274804f089601442438355193509ee5d081c3096213cc0028cb5041e326c11b8ccd26f2014409680b6842301249cc86cc809301246698005048e35841088be5003608ec5b24211846a334a08ac6712579012600284bd00920844179806304f6463c81586d3022a0a6c126830d0d5a1f843f287cf0f260a4c39580fd0d3a441c05f80bd050f114413b877a822b23dc186811484f70c8c005806309fe0bcc002875510d60f7413d8433087e33949c384c3079203dc167427b91ee0c3c13d4049800a0a1c1088049048e34ec00d823b16910126143918f0386140c3aa82d3205e194c32a82cb0da613cc25e8005105620bc40b87a70f2604ac395820d0d3a02dc27486f9089611541a6848b08ea03f426584a301560d1c9c2920b00910b4e143918f0da6070c2818755057a0b2e21991ca857b13cc25e8005105620bc40b87a70f2604ac395869d016e13a42258455091603f409484a30996110c1a342878422070c143823517910a1e0028287048e10cc5f092bd105e08ec3d38af10ab208343128bb0850f0bcc187843311ed084625e80050eaa084427f8287231e1b4c65b84330a1a20bc3d387930e561a74228886b02560f7413b8472850f08445d180630775084625e80050eaa33042798503196e0af42198ba32396463c415882f0da6205c3d3879302561cac106869d016e13a4225845508a60844245848718aa03f41aa870d0252128c64e80ab068e4d841438049241640ba15ec005198213cc25e8cb70866472c4158851102e083c64e8237199e15641dd42b389fe1d54435827729320acc23742b9861e3ce2159c0e70d3a1472107c0bb041d012e219804a852b1c8c90d4287832e110c206427f8962233c13f40618b8a110c272834509920d841e38061055640b4368944284ff13cc21f82d281b352dc91a84c9293101d622184ca808316e42918521017209fc2768005096218440208c4b1702179405d882b10a2101c62383370bad010625884f3020e03641898b9900521794020882b105e224c3e788170f4e0a54245848d0b9a049422780750b2d036608384b109e620e43eb880d0f52141c092842501b21cf213fc4f3174632dc62a80bb062610cc258810704fd0a16002823b048208d45388af102ba1dfa13fc27f10710106279804084ff1f543eb8795103a3e9a13ac32d231d09ae26c841a84d30c3c47f42558cba2e645cf90211749094e1748ba50626315a108c4b70421094699588e4843b0bcca5141e18956078210bc01516ed06e61828132836313f41bc419985d61bfa0c6c21d118d060e18288d882e3304436c8c1282df005c1238b0282cf0c24901860906b1058616f813282b3302c6038bfb09722faa0a3cf0704c23dca09fc2e3205d04e627194b2825311c423a8455069e128a090c75907b6126208ac23b163103ee8d88f910d5903e62188631075503d6220874c804b33040128cbc81e732646499435188d021659386db165901be2b192e91151013e66686d919a5012e2208d38806712f425d8cf880634a843dd4017800a4bcc002801700620af412f801500de1b1c019936d051a42fc8ee845501e6051c272813f08e61d04001834d08b60fec3464033802e00c415e82b904be005403786c7063e03d401991dd0282038407c84dd010a4bdc96684730e721d041a684030bb6012a019c01704be0054363803105720af418f93c1006603e49bb90968067097c00a80170d8e01bc01882b9057a03d408a90ab09ca028c18f93c105d64b043a080f9212e05bc89d8685104e085c76e804e8063097c00a80170d8e00cc07d81210066005c12f801500de0c7c180933500620bac9a2403384be005400b806d0d8e0c7c07c936d04fe00cc14293c122764d54239404f809e)) (q (ReplayFast.packedGroup 6 0x14344158f9900b2334c65b8fbd0da601041228a9880830c640bf8041299602ac07b816080b31b747de8cb6806312c402f8005003a005418483630816186c35c850d105e1e9c01886bf204618240d4912b0082036c0c5805922e61c0407380fd029220d41584059952a08fc5274031896214344158f99002a001400e801706c6063c23b828b09ee082c0b3818b00621b4c81885810b1a1dc402c819b058e16a202cc0a11e4e0bf47998f831ede151c82d80590c621fd2050d203245a1d4c265846906e2145420283ff0a5604f48d9403182ce062c1b1818f0632082c01882c705620ab409a82a48063059c2b592030516066c0508f2705fa3ddc799840102ee00c47b140a18336480c9168167081611dc265846908ca0dc42db8515014e101419a8f131f023cc47af8f790dba43d2049d45f017e02f4205817d021a0a3202fc09300be0bec2768005003a0054050890519721bdc416882f1f361e9c90d876119aa1a7428080611f3a327c25d812a814300140508c5700be024c276801d0b4e041c66a827f00c2327a050c00500be0284482845119721bdc4168f9b2436124c66a40a1800a005402f8093003a006c59685a719aa03a411c8a9a8127017c0028cd10126315c05084ed000a007427984b1011e041c07a882f04962cb2049c00500be334417d8441052a335404980a192062cb43df86d881270014668844109da005c00e801509e612c407a8fe5165a179c18281d3015e05b4103857d22be50c406c405f800a017c00e843919ad017e0028cd7000a334400e801506c6030a02ac28d24de0692020c2bb086a157c911402983a60c643d581af03a60c643d58fc703161e940db8200802b028406b80ad00520054a4787e9101a001400e8093049e01040308bb10dee2ea2020c015291e1fa4406831109ee024c0208433179201245e34041802a0bcc04988f70082142a014c0ad01ae13dc02f80a1000a0074049801517362e8c280845109da0bec024890300522e84571850b098a0184415882d105e495402e8b951f323e6c3d382e9009a12ec03c87750ec21d8c74581250d5617b402a40d78322017e049801509e612c406b80ad00be0c44a4788ff0fd204fc5e4405f8962035c0568157002a524c0508005003a024c0148b991aae2e8c5c0850d09da012402b831b105a20c45d085e71f36200c0308761172a1a741aa8e7b0672017a041c1bf07561bac2bf8082837f0854298405f80f212c4286882f0f4e20c43cd8005003a09fc09380e708e64e1426e805e815b02b4050415781ae12c40508005003a024c00a8619041a02bc073815726f206fc179831101be11ec5d841bf8142001400e8619015e12c49bc820d01ce024c0148b950a1a01e44af882e82af2b3405040d78142001400e8093002a2e945e582f308664af441688370f921faca0182d104a21dfc349820c814309b406b84b1000a19740498015059a143441588371f321faca4780a104aa20947c3844909922e8206bc00501262f8c1238ba481432e7c3188b988127035c0498603000a007405084bb046a040a0a3c69d0019040e1f280611925028606b8093002a040c05081c30a0208d405081c3000a00743018cb7009232d403084c51926017492d40a18c06001400e84f70142523c13483bf0fd234fc4068061049e3392050c6630c06009c27b8981196e13b4284822f0141040e05680d781ae12c40a340d7802a024c27b860301ae001400e85090a1a13b422086b91a764abc1168b4481af20ac41b8f990fd62154a478cb281430bec18b882b105a3e647cd87770eea1d843b1863f0c721b9c355879e812700140ab8103002a024c17d84ed000a007427985a70962023c134882b105a20c44d68cb90aca33544288f9b0f36200c21980610ec21d8c64f86a30d5601e41aa84071cf6035c42d863b0141024e0498191800a055e48182508127040c002801502ae335c04987e9101a4af42198d4282af08d4002801d28a632e466a8433239620bc3d38251041a15640738539193d040e081814792061252081c015000a040c04982470fd234f409fc80d04e5040e002823719a102b600284390039028642686410e11012627684f702ad01062768be4800b010400292c1002900be18287991f69001600b802f0082028409f890309e601040508005187a13b401780490532142c4168f9b015a040c0f6400580920014017804106c6028409fc23b16050286123802f8082301409f8c09009200bc5ff842315ee083405083050a060c848c78781241e05b40df413f80823014024802f00820d8c044c23f15ed00be020802e80df309c3a38c2480930054020c0490e960104044806f258208242f49301038613cc14284b103c609a411d8ae080df0644024850300821d54002806f0386114443584c507ba0aca037c04101120644024800509da140c179825f0962023c416882f1f361e9c3b087630d3a179c46a812b027e4ba4037869b08923c940a3856f15510646044874b032201020dec44125790226024874b0082240c04492c10412037c14240899206010404480df89da13cc17980050962023c10680af11fe20b407382d10f923e6c13194b10ec50226481874b0a06010400284b1041a091c69d8433257a20bc3d3812b04e1010602085e900910106024874b0a06070c0448005008248746598ccf09da) (q (ReplayFast.packedGroup 6 0x4e5434e803120f2015c2f38433009e2fec03c80508093001400e801f004a005c013c75b004d00ce002801d0872007a018c005003a005400f801b004a005c584823b1815007e00a8005003a012c0128017006200cc27b801f095612c425e84bb1206070c280805900be05bc024817080bf0c2442e4059848e30ea00fc031003e009411d816e803f00c40198311004a005c4818053003e091c5fa401f82da0054002801d041a03c4146804b02fa074c18f8025002e062414c822b0a1a18bc00f882a80934e1c1b083c901ee128a019c025002e001461f82470063009400b8005003a00c427b8033096212f425d89030386301457b8c0717f61b649f086bf181100ce01884f7004a005c002801d0066240c0e18c0515ee0a6436c850d181220ac184805903763e645f591ab180d00ce0188053004a005c6028beb011200c400b8025180a1104286882b1f320054002801d00960d8c057820d02da3024078833517fe128c8ed84df05920ed4a5b4031804a005c0028c0a804f10e46044025800a007400a80250096009c27b8311291e1f843f187e91f323e6c40691f50da600c427688ff2796023c255869d038605ac228811102fa11c2018c05f004a009ca4787e9101a00c4002801d009200cc127843300c2339202fc025004e13dca4787e11f3247d436987e9101a0054002801d00964af428681c309561144280908d00d606940be80ee80670094013948f0fd2203412784f70fc23e648fa86d3002a001400e804b0092017c0e1805519ca00cc3ee405fa91e1fa440683bf0229009e00a8005003a012c018801b004a017c276806303861144280807700c21314001925510d6009c1ed87e306ca3e6c0358147279501de2768005003a01dc127814519ce35042a7938680ef13b4002882d1f361fb411d8b6680c713b400a8005011e169c41b87eb004e090411d818680bf00c4002801d002a012400d802504762da2024c005003a10e4018c025000a007400a803100c6012427b948f0fc21fa47cc880d23ea1b4c025824f1666015628083c90369012e05e926e809300c4031800500920092018c025038613cc25880310622523c47f87e9101a4af402581bd04f9012e01281c3006213cca4787e11f3247d436987e9101a4af41df9493000a007400a92af048e0f14219850f0096010411c8abe80630094002805500be358c06f803080bf091c0124055804a001400e92af0093091c018c23b16c5009e00b8005033d0096002801d002a009c3ad84ed05f6009401884ab096212ec05c845102061bdc4168f9b0ec21a742368471069e03c42808055094500c600a8005003a009401382fb00be0124276875b09ee142402b882d1f361d8434e808500c2000c39e8031017213142288f9d0a0211b407b80f1025a21ac02e828d07ea5082018c02500be009c00a8005003a006c02482fb00ae13b427b8509105a3e6c3b0869d010a018439e86a30d5620bc3d388311006198c00b9493012617b4018819b01d2311c05a894d189601e403b40318e7a001400e80ff010e02840188a8b114601e41aa807781060e72018c077006102860438c93151e01e4018409388ee2c8458e8b0b06aa01e407480ff010e293c8b9826101463a0a042c4f709da142441787a70bce0054002801d00361d6c594831f196a10cc0278c9b00f2014405c850100ea02cc121814080eb01e4219823280a311dc26583551d7244247b7404f800a0074221834526f2014484d8e3b025a04e2018c1511d0d009601382fb00be0124276875b09ee001400e8025095612c425d8903017200c422886b90a1620ac4168f991f3649543b081f701e5009600280270eb60bec02f804909da13dc00e80150a12015c41685e71f361d8434e93030062013c01284c527c21ae4a4e404f80be13dc013875b00920054002801d05f6015c2f384ed0a1220b47cd87610d3a4c0c018882b1f321d44a4986b905ba01d402794b701b20f4c1ed83dd069a0d3c1fa81a9066a38dc78980c91f0101d600280850db23142027c005003a029c05584f709da14244158f99002a0cd402786d904722a540bf86750b6a10d4a268712809f001400e8015164e03e43698041048a293a018c04f165100960128b22804f001400e80310126009c0308003193a12ec03a8cc1196e10b4286882f0f4e140443583db0486124203ac0930062001400e8027002a006c595805f29263154074891e804f0054002801d0062006c0498b2b134a017c27b8cd3097a0c7c65b84330a1a20ac4178f9910a21e9c8d58c55004e3304a2f8501016602fc0958239270e043454c8003055605fc435813307a60b84a35841e804f12f4219850d105e1e4c3d3882b1f32005418f8663000a007401384770dba5234412872d0d421aa431786370c7a165410a8709108a21342ff8075014202b4073826102660a5c17085d1057902b629c91730b490286202868a80eb001400e8f7b00ea3e12049c005003a10e4018c05f09ee00c40498ccf18aa1104029824d0386114465b8631286a14d444b88990a0213443ca880d083614341a984ab0ab5024e002801d002e1d4c18486b90126070c22881bb0a0213a416092030d623d12049c015000a00741b1805f29260f1411f8b0a806300c448181c300b204a46674059800a007404980148063017c002801d002a12c40188ccf0882) (ReplayFast.packedGroup 6 0x1f847cc831b0226030c27e85bf238a091431780a70da605fc86740a180661c7c160831d004a463c150804f047619447e380a0821b3cf479d83731e89022649380888093043407f822d03ee1a9c38f82fb0eb6097c9e6862100921f8c26987c904321a54137822a821b043481581c4821b0714353810d096e045443d889a822b03fc35381c7096e0714281832305f61fac3cb832505a20164133830502da039c0998103041a029427c8115066a4dcc0b441c783ee08b4126909c838b036417d80ff291e0efc3f087e3021a21447cd850108a21fb408184d1099a506c12281f70da6517c08980b3036a12a40538353085e10720ded44701b506ce28084c3036a4f8445e81aa8347079c07786df030d067e0c582f302e104e606180c9016a0624a0d81e881bf08747d786ac813b03b40d785ac80af02740128acd00c60164019815900a6037c11d805702a21d2c06b81bd09fa091497086df0c5e051c0d184390b8e077206fc24d0066063c095874b01de524c27e81c3027202fc06f8187034610e42e3864f03b9037e18a871f0dbe0b043ba829101bd05660b7823b02ed055e04b82f0828b04ac05d80fe80c7079c11d815880a7018c02941398a021d4c18f892720ce042c01983090346063c16081390aae22440e68229011214cc22b84e927560f8209cc3090ea6076440d40df838a071c44885ce813b00940f0819100660594140819f04fe0274127402f83a63fa43cc8305278200bc110883f0cfa06cc28b409d832200cc0b282f30272037c27e820f013a08ec0ab409d863e064412081452586006c141862f0b8e4e8c345821b0c0e0274222420f81be06441b7820e8507064409c80df09fa00cc1948164849f093c0c8427f84fe0642140c0252926037c13fd2c1049f08d4108424ba926079a034c07b00fa05f419a806883bf0f5421583ec820b077c1258105049e3aaa13ec17b21a109ee0bb920102e109de17d90390ec61a9c277820683430c640d04273832200cc0b282f3004a08ec1208157028a502c138c62f0ca2037c2df813881d70c7c182886101d606da136c5b111a509ae13580ff062e03ba135c311061e0362134c0791d223a541ba8e8e84c3085c11a816e84b3062c11a811484ab13bc1d3425182c216fc07a424f84960df475b424b83be04141c9837b1d5904161cb83950209077e0ef91a507320e0c7b44247848e0ccc14183a0848f0ccc123838b06e63ab2123cea506fe3d5a122c311274906f60bb80d7037a524c0ac4243842a1de211ec4fb0dba12dc11e423f826a1af211cc0e301ae009c9c680de82d31a9c27787ed1102221c428879327ea4ec43954123815e18640959379003603fc05d92af03220834073930101de190c24e818900f22414091840712be204a002c00502d1048e0028122846f00143904233800a51d2117c005053908b60029340845700145754211800a2f6a107c0051ab5082e0028d00840f001468b41ff800a13020fbc005171507b60028bf283d7001463141e9800a316a0f3c005189d078e0028c8083c3001464141bf800a32120dec005169906ee0028ce8834f001465d419f800a35220c9c005132106460028cc8831700146524189800a325a0c3c005198d05de0028b0082e3001460b416f800a300a0b3c005186905960028c3682c3001461c4159800a2c4a0abc00516b505460028b42829b001459b4149800a2c920a3c00516b105160028ad0827f00145694139800a34d209bc00518d904ae0028cb08253001455e4115800a2eda086c0051799040e0028bc281ff00145ce40f9800a2f6207ac005184103ce0028d3281df001466540e3800a346206fc0051abd03660028bdc81af00145ae40c9800a33ca061c00519c102d60028cf0815b001460740a7800a2eaa050c0051661024e25b8f6e805300a4050940b060a024a050c02928160c6442092c3013e06bc04282590cc1027e30994c680531e440468305004a027c33d8028813f184c014409383a653047da408f89f21de444a88971faa1e541358486811306bc0a68226810b1d5c3ac80da81074b045ab407783ce07a40f58ecc80eb00149ac406f800a2c943ef8cc880d7001411d8b3080c7001452a405f834e078402f80e307163d8202fc3971eb5016600292c880af00142314053800a4eca028c8bf019a0354736404f800a325c11a8baa8093001410b8bd9176e2e2c5ed804189de144a019c005032500c60028c76804f001469b4025800a027a00fc28d0441007603d81c8802f523443888731f321f248ff8774802b074c17f813702ca07fa007c2fb0622003a002c025002e001400e8015003e006c0138031097a12ec024806104762be2018c027002e0054002801d003e006c0198b070062009402780610502143441588371f321fac99c824104764f343698a4d00822bd2027c027002e0054002801d003e006c0198b0700620c4427b802500de10cc47b804984762c12013c01f004a005c002801d004e12f425d8c0700c22fea013c031000a007400a801f0036012c18f8025002e01240e18af717fe10cc286882d1f36009c604907909da4e5402b869d27c22fec03a80b320ce517c088800d02b101260188053000a007400a801f0036009400b8af717d60124074823914e9012600b8025002a001400e801f00362bdc0248c0909da2ffc37b882d1f36)))) (q (q (ReplayFast.packedGroup 6 0x248178057088605bc17d81e7031613bc095875b016a01bc3b091e5098e1144182888901ce11bc405813300530ce404d81de803f015c019816f05f6079c09581870d4e007c07781a309fa01aa00fd02f001319f42218425001218bc00f865104b240ac0e1803324060984014812b028a06441ea84f9083e13bc4088f9b26020632014c2350422012498080f8803f18bc00f825904d600bc11a8033042e040c29b80d8803f00cc901862f003e05940c882f304e1007e3ad803700520bdc00f402980de00a4028401f847609042df801e806f04fc01480d6803f04a40148150801318bc02b803300b60bec004813703ce08d40fb86510b7e06fa004c033003e0b0401b800900b2001c18281330c8e029401d918f0c9a192443b850310fe044201dc8d100aa00c200fc4430066016c21280570012016412c82fb000e18bc00f8147005e08d408185bf01b100be0958145238e03ba00fc67f0cfa463c3268877041217a40ae887f20f607241db856880130c7c32880370886015c019805b049a1d6c003867d0c5e007c004886f01a2035c18a905f017214040178175075a419c07e80b6805f19f4003807d006619fc0ca81c9058200fc0b184c7035a043409a88b0803f0c7c328864b049a001c317802f0386417c06b86e903a60c141788fb50cf6047401d801e805f0c7c328824d00ae010c2ab9067002200640ec80fd005e088406880d702ea0c5405bc28f0fa2201c109812b26360522021c5010bc204d422f828c806f110c02b803300b609343ad80070cfe19f431780cd0ca204b40978fb501ae417c05c8037016e1144280831f0aae006438e81d909ce130c17884a7093e460c1cf846c806f002401b804303920eb445840d781de08ec06b40cd80ae096402c80e700b6093417d874f0c5e0c140968203040a053c0e782630f8e1f2442887e3019a04ac0a280ff09ae4fd2066c2fb2799016e02b862f04c205bc07a865105ee16fc0b04053806607b2028c22f000e014c011c073004900560658eaa800f065c029816d00a60c14003822f017a02fc09d81d300460054096815f0f6d005600390bf047d001e117805303a60054019831f02820c149d6822709c2140c1788013000e04e412e82010cfa3f1200ac22f00a6074c0288197002a016c0cc8135025a13c200ac053045e005485f8197019900560e98009000e005489b853a8043023401080c08333035474e419780660afa027c04f02d2082a0a0c31f2782050200ac0cd002a0afa028c31f278600cc15f8050831b1fb40c34189809203e209fc0ef048204fa06fc1eb00660c3417b874f0e3e05c4353824d064a188406f87e10fc6134c0a787db1f360c140e7943904ed05ee0fb81bf238a04da0bbc37103fd013e21b804e82d310bc027415b897e013a0a9c4b5009d053615783a8828f4ee4129413d8636056a09cc2e503310476182818c8233025430f4111810a1be2086c6f505cd042e46d84e880f301e4027410587f221aa066c0cd257503460c5823b0299031ea1380c701a23b12070c8ad01c2046408e8e7c81c33c1c77f811b1ced017e02f83d1009d032e1aa804e810f4b040124081a38a058201ed2c10195008604380210a06032a010c03d07fe1844010804f088616bc0cb8085276900f601e80870102032e0828030810f00840278689009602ac0d281b28103140c1968528807b020401e803305864b04018403d810200840278087007a4e1a043c31f010e04d4088810b01c1021e02785010946116426184a081030084a38804e80430414010403b85d6096c3a440218272008405f837100763ff47f981cb010d00ee0658139004202fc1b880810076043209cc0cb004204e474e8f4506fe3cf209cc0bf06e246347fe868a819b03540678ece8197015c3ad8021017e0dc496080cb00621404001813500664304865886b07ee0fd49c2817b28d2168a065c37100063a740678ed5027a0fe4201886b1ff20bb2010c10502720dc40518021124e381c01885030ca2441c19e8529044a4d4c17081db265a0aa406686f907f204ca010c371010e0b1402884cb04d2014c20184010042080a063c0cb018e399a09cc31f20ce042c08881050556034e77580c51da903361b880512182230c06680d31d89041601982c081870f3c082804e816b05bc0d3824b01dd00c6018941680ef02d403b40b7817e02f40be40b58c1e0c243ad805706361d4c05b80c3071202d4178863303b2145c4488334816f04d405b40778eb6015c03b8113016d01de28a8033031e4b04918875b00ae070c0648077058e03dc078828d03a103260bb814701ae0efc0a440b7816e030e3ad8057061202d40d08153044902d60bf8052815b13a404a8140814f0f2c123804e814302ac1558335025a16aa005c45102da1404039831b0226517c25484e9001609e2035c3150381005e25b86dd09f6005a027c189009e0324188823705e6500c3f08f9900d602d41df80a1037614040618139238a13f4089945f014e1dd432c82890da64922035c237009e032418894030fc23e6417980ad03d203ec0dd85010186471427e85bf014e1dd431784c508a20c7c369849f1fe63f1c03540ad846e013c064831128061f847cc80ad004a0456074807300a5013e01292c1009d02b606191c5014d028638f8033015a0b1c16082f3014203241df948f0376) (ReplayFast.packedGroup 6 0x48ac98540298f9e21447cc8025051648c42bb831501721404262845100221f944049403009a062c277862d263603fc0a481d3063e0c1401d800100de017c23780290371017e26280510b8e0374907874280770c14991803a809b009491887cf0aee02e422884c50a0201442e3828b00c205a402e804d0036012c006c05b008a07240c0800c80b71144000869b10d60754a4c404d88a221447cc804d01fe07240d8800105ad00460129231017211442628501062a093417d80510b8e1f2c00880e708e21a74a51814f0076018402e8045839a072439988b48077009422884c508e21acc361846f0a0201442e39231005e008c02c831f035e022434383d9237a17747fd402388a2131423886c308de14040b6830505de0d44099820105b6086c0da40118f961e9c012923101721144262850105f601442e3871f04ce098c34e86ab0d46050c7ce846d01ee014c008803b09fa047c09380fd02ee06d441086d3048500460178079009e01740228d7501861484008802280a713140308079023e03f4248816b02421c5201dc071005e00ec09a8053025a035445d80cf02363b2a029c07101aa038201dc0710a2e39c409680d5115d00be01d844680470d4402d8460802f000c0f5401584a205ba007c08101e9000e0018087000600940079107021e042400a82ab053e000c8838503241a40ac003918f099600141518ee9018a3b4200ac003001e441c084810f00da140c012920d0e96002c81581c30076005c1518023096e08d400a4023840e03cc05d9422802f463c0014015830e05bc0a2819100ea010c3538ef1060a1e642c78ef2801f000c0368503241a1d2c81581c30166003c0c3816f032212dc3538015031613bc3f68881110e04ac428879309f221f200ac003004a40ac0e18503241a003c0c384b704ea04ac00b8007099601e44598014802f000c00b918e803f07bc06d82ab069a4cc405340178006009410f80af00b1003e0018503241a01b43a58235001708440c482168007000c06b800301de008c004c23501b1000e0078003030e002411a80f88013003c00181870066059c179805101e613f40bf831b0b7e091431786d3044648bc17581350569000e02880250636005c005805902fe000c11d801f05e605440e184fd0b7e044c122862f0da6433a001c00b00b20094028817f0012056c0018017063604ac27e8169005e1144280811328be13a405680b3017e0f4c08c817d014210e4099819105c2079435387fd0da61cac31791e310e100be0058059001e04ac00481c30996028c0658092801700240ad8003004a01cc135802f01fe0514095864302d2002c0e186dd00d5002e27e84510a02002c27486d307a646e2017c00f004a01cc00b823503122b3403f4009804a005c004823b046a007c0e18501022606d436982f3048a13f4081807302a1005e036801702b1007e11d806d001e00941df80c9002f01cc1304009802e01b40b78051001e00942e4801f03221a9c00480691d8200bc13e8ec303850026012800700a2002418d945f0386014c07f817f21a9002604680bd012a03fc8168008803f009402885c9003d005e0368051004a01e42e48017003f022c21c806d00e607440bf801e802f014401280790b9201c40b7819100f61a9c01781c3047a045c00b402f801e009400385010226130c0da805f20e20d140218f7e801f009408a8059004a003c30c8051060a02bc04f802e801f023c04c80250076014403980250b8e12740e1823504c2096403e80d909de13ec007408f804a01cc07f81230011022e566807480ff09cc108407da46203a4108406f80de042a03dc2f305f6064203bc1e7028a010c0838ee7026a3c3202ac10700a900460088ff680df055c274406b8196023a02dc523069a0f8202ac15300f20492029c6a702f101262999195273d010e0c5842b025500fe071842b004d00ee0038444806f03d42158170803f063c0e4908500ed007618f92c303a60c140758fb48013062c004812a8033074c18f828d2586526c40781b7108500263af80ee800f001c0048443006601442e4801904c2016412c801d013e007c342402f840a075c15d81a90279007e21285e70c0e185c28f826b003e04ac07f873b01dd007e11a82550421007602c830500a21724003831b015204b40528335003a007c3cc825727e1007e00380510b9200240c2807b03924a94342401d863607d40f8801f030a007200fd06526aa039200cc05126a601cc3fe817f245e0b840ec89150162421401f81c8800f015c3ad8009088600cc00f8235000e0964081821703ee0124277824d01f240bc06c84fd01f6188405c84c90d3a00ea003c01f000e015c17b80330eb60024221802f006e05c410580d101be074c430820700fe038c27e80fb094a091405c80190da6015201bc01f005e001c2e48057001213bc17b86850bce4c4a017c01f000e015c004844303d6018c02984ef060a074c430802f25b23ed40a780a5006e1a7435381e309924d4c252817d08aa11c201bc2f70ec2221c44687cb0fd609941688324805f014c02b85e7258208cc1d3401f8066198c02b875b0012110c003818b0256064c0f3816f0336093400f802f0d3a1aac35184c9205e03bc27e8037017200ee228846d073e14042ad4037849a417c0458577042a1f443e1880726360922017c01f0066)) (q (ReplayFast.packedGroup 5 0x341608051001e0304008c0030079003e2e48064801b000401980030582381c02b875b08a2140400684c3001e0c8c008910703fa02b40d582d900ce05f2008c4510a0213a419181350792025c8c782d9025e129a007c00100060094006800700660b0402b8f450a02114470384e9001e00dc01f8043002204dc07980410415004601980010856067c00b941b040d003e1ee83c9036500362808451000200cc00182c11c0e015c03c805109d2066c0068e9d00ba12ac00783e3002205a47a283f5020a0fdc79d8ed51e9a00b42a583430ff21e3c0aa8f23007243cc0694011825604dc01380f501e61b7c21084cd03f1003e027802f1e89003601284510a02000401980030582381c2748079001a04c409680470296003c09a92490e161c1400980350021004e1c2805107b600841fc826d0026007a008c04f005e3a4a007c0910646441c2ab849701562372006c32308a21404000803300060b0470384e9001a003c07b8011018e155c1ee802e8023003c097802501ee03c4006832308a21404000803300060b0470384e900a204d40a6828d24921bb4385870505e201bc2f1819d2699003e2808133060a016490e8024801b1404000805d0012441c24b918e80134dd40418024800301440018057006600240f3812b02de003c0004009801a003c001822d00ae00cc8cb87e11f3205ec0048001046a040a004c033001100360198003001a00240f6400d801a009496080150066004200ac01b00490036012831f2582171c017868b0bb618bc3278337002a003404e886103a60c1404282f100321a6411081830e890056001803300ae0bdc00a80118006015c0318001025608ec0a8400f804a0144960820900b2003601285c70c2603b40ae94c3005d0026012800925820982004c0250516015c0b782f700a248c40b093cd0fc21f8c7cc8f9b236202e428084c508a203d400a800f09fa18bc10b82450da64d4c22e849f00121e6400e4009898a00942e3827b00c2016c02e802a80030a2c00487e1000208cca014001804a0024006802f100a0a2c077818b263605240118477000203fc31688130f2a225c0084023851602d2006c0090f46009402885c72462018402a80b90a021314228805300ba039c7ce820d00b60112004c24d10a21f3c01480ef00120a2c077823324620c7c00680b909f2041c1478175004600fc07183d50076074c0808fc6807748c411c4023804a006c06b400d804a01442e38501098a114401180610036012c02e800c80470094918802f0472000618f8051060a4b0c000812d01e2012402f809f046206f2000c4510a021314028846f004606e4801800103f6) (q (ReplayFast.packedGroup 2 0xc40038005099601e474a93750aa200248834007804a0004001803305820034018800b231e000c9968011054e0144191800f0b92001ca3781f32589003e2a880510b9205cc962400b804a001c000800300ae1d6c01982c1001a00c40e19107001e02f40468095001640b411a8076801f00cc01280030002) (ReplayFast.packedGroup 0 0x2000c01982c1001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35375 : (runProg 6 (evenMask 217) (s35375,get4 s35375 0) p35375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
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
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h64 h72 h76 h78 h79 h80 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s35375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1143 u88 88),(R Z4647 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1962,(R Z5602 u96 96),Z1962,Z1962⟩,⟨Z2757,(R Z6524 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3873,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1355,Z5353,Z1355,Z1355⟩,⟨Z2204,(R Z5699 u112 112),Z2204,Z2204⟩,⟨Z2878,(R Z6795 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z516 12),(R Z4392 u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5438 u112 112),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z5791 u103 103) u112 112),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3034,Z7181,Z3034,Z3034⟩⟩,⟨⟨Z968,(R (R Z4521 u96 96) u103 103),Z968,Z968⟩,⟨Z1826,(R Z5521 u96 96),Z1826,Z1826⟩,⟨(R u113 Z2603 113),Z6024,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3261 u128 128),(R (R Z7817 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1195 u88 88),(R Z4696 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2002,(R (R Z5627 u103 103) u112 112),Z2002,Z2002⟩,⟨Z2780,Z6584,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z260 8),Z4264,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1395,Z5376,Z1395,Z1395⟩,⟨Z2237,(R (R Z5717 u96 96) u103 103),Z2237,Z2237⟩,⟨Z2950,Z6840,Z2950,Z2950⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4424,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z5456 u96 96) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z5814,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3054,(R Z7517 u28 28),Z3054,Z3054⟩⟩,⟨⟨Z993,(R Z4543 u96 96),Z993,Z993⟩,⟨Z1846,(R Z5539 u96 96),Z1846,Z1846⟩,⟨Z2649,(R (R Z6100 u64 64) u128 128),Z2649,Z2649⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4724,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u8 Z2050 8),Z5650,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2806,Z6640,Z2806,Z2806⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4312,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5394 u103 103),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R Z2263 u42 42),(R Z5741 u96 96),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2985,(R (R Z6882 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4459,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R Z1736 u42 42),(R Z5482 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2523 49),(R Z5836 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3098,(R Z7706 u28 28),Z3098,Z3098⟩⟩,⟨⟨Z1031,(R Z4572 u112 112),Z1031,Z1031⟩,⟨Z1862,(R Z5560 u103 103),Z1862,Z1862⟩,⟨Z2669,Z6216,Z2669,Z2669⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1327,(R Z5329 u96 96),Z1327,Z1327⟩,⟨(R u106 Z2171 106),(R Z5672 u103 103),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2839 u103 103),(R (R Z6708 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4359,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1486 93),Z5419,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),(R (R Z5763 u103 103) u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3007,(R (R Z7052 u64 64) u128 128),Z3007,Z3007⟩⟩,⟨⟨Z924,Z4498,Z924,Z924⟩,⟨Z1800,Z5504,Z1800,Z1800⟩,⟨(R u113 Z2555 113),Z5869,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3181 u64 64),Z7748,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1095,Z4607,Z1095,Z1095⟩,⟨(R Z1920 u103 103),Z5582,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),Z6416,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1147 u88 88),(R Z4676 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1971 u110 110),(R Z5606 u96 96),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2768,Z6536,Z2768,Z2768⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3877,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1359,Z5360,Z1359,Z1359⟩,⟨Z2211,Z5703,Z2211,Z2211⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z6807 u28 28),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),Z4405,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5442,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5795 u103 103),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3041,(R (R Z7271 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨Z979,(R Z4529 u96 96),Z979,Z979⟩,⟨Z1830,Z5526,Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z6040,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3325,(R (R Z7832 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1199 u88 88),(R Z4703 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2033,(R Z5631 u103 103),Z2033,Z2033⟩,⟨Z2784,(R (R Z6600 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u78 Z290 78),Z4274,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1406,Z5380,Z1406,Z1406⟩,⟨Z2241,(R Z5722 u96 96),Z2241,Z2241⟩,⟨Z2961,Z6848,Z2961,Z2961⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4428 u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5461 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),(R Z5824 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7556 u64 64) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4547 u96 96),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1850,(R Z5543 u103 103),Z1850,Z1850⟩,⟨Z2653,Z6132,Z2653,Z2653⟩,Z3437⟩⟩,⟨⟨⟨Z87,Z3797,Z87,Z87⟩,⟨(R u24 Z1223 24),Z4732,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z5654 u96 96),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2815,Z6656,Z2815,Z2815⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4322,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u29 Z1468 29),Z5405,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2282 106),(R (R Z5745 u96 96) u112 112),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u106 Z2989 106),(R (R Z6900 u64 64) u128 128),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4467,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u106 Z1752 106),(R Z5486 u103 103),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2527 49),(R Z5855 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3102,(R (R (R Z7717 u28 28) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z1038 u88 88),Z4579,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1866,(R Z5564 u103 103),Z1866,Z1866⟩,⟨Z2673,Z6260,Z2673,Z2673⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1333 u28 28),Z5334,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2178 106),Z5678,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u24 Z2844 24),Z6723,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u12 Z462 12),Z4364,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1492 93),Z5425,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z5774 u112 112),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3012,(R Z7121 u28 28),Z3012,Z3012⟩⟩,⟨⟨Z928,Z4504,Z928,Z928⟩,⟨(R Z1813 u103 103),Z5508,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2574,Z5964,Z2574,Z2574⟩,⟨(R (R Z3207 u110 110) u128 128),Z7770,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u24 Z1108 24),Z4615,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1943,Z5586,Z1943,Z1943⟩,⟨Z2736,Z6432,Z2736,Z2736⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1155 24),Z4683,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1976 u110 110),Z5613,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2772,Z6552,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1382 u28 28),(R Z5367 u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2218,(R Z5708 u96 96),Z2218,Z2218⟩,⟨(R u113 Z2921 113),(R Z6830 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4412,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1557 29),Z5448,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),Z5805,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3045,Z7370,Z3045,Z3045⟩⟩,⟨⟨Z983,(R (R Z4533 u96 96) u112 112),Z983,Z983⟩,⟨Z1834,Z5530,Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z6068,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1206 24),(R Z4708 u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2038,Z5642,Z2038,Z2038⟩,⟨Z2795,Z6616,Z2795,Z2795⟩⟩,⟨⟨(R Z296 u72 72),(R Z4294 u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1410,(R Z5385 u112 112),Z1410,Z1410⟩,⟨(R u12 Z2249 12),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2973,Z6856,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4439 u103 103),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5468 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z5828 u103 103) u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3080,(R (R Z7611 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z1017,(R Z4551 u96 96),Z1017,Z1017⟩,⟨Z1854,Z5549,Z1854,Z1854⟩,⟨Z2661,Z6148,Z2661,Z2661⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1281 93),(R Z5319 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5659 u96 96),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2822,(R (R Z6672 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u8 Z366 8),(R Z4328 u96 96),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1473 29),(R Z5410 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),(R Z5749 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2994,(R Z6985 u28 28),Z2994,Z2994⟩⟩,⟨⟨Z894,(R Z4471 u96 96),Z894,Z894⟩,⟨Z1761,Z5496,Z1761,Z1761⟩,⟨(R u49 Z2531 49),Z5859,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7731 u28 28) u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u29 Z1056 29),Z4586,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1870,Z5574,Z1870,Z1870⟩,⟨Z2677,Z6284,Z2677,Z2677⟩,Z3574⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z1343,Z5338,Z1343,Z1343⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5684 u103 103),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z2852,Z6741,Z2852,Z2852⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4369,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5429,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2382,(R Z5780 u112 112),Z2382,Z2382⟩,⟨Z3025,Z7145,Z3025,Z3025⟩⟩,⟨⟨Z933,Z4512,Z933,Z933⟩,⟨Z1818,Z5512,Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z5992,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3232 u64 64),Z7797,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1127,(R Z4627 u103 103),Z1127,Z1127⟩,⟨Z1948,Z5592,Z1948,Z1948⟩,⟨Z2748,(R (R Z6448 u64 64) u128 128),Z2748,Z2748⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1190,Z4688,Z1190,Z1190⟩,⟨Z1996,Z5621,Z1996,Z1996⟩,⟨Z2776,(R (R Z6568 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R Z244 u77 77),Z3885,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1390,(R Z5371 u96 96),Z1390,Z1390⟩,⟨Z2229,(R Z5713 u96 96),Z2229,Z2229⟩,⟨(R u113 Z2934 113),(R Z6835 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z569 12),Z4416,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1590 93),Z5452,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),(R Z5810 u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3049,(R (R Z7397 u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨Z988,(R Z4538 u96 96),Z988,Z988⟩,⟨Z1838,(R (R Z5534 u96 96) u103 103),Z1838,Z1838⟩,⟨Z2642,Z6084,Z2642,Z2642⟩,Z3370⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4716,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2044,(R Z5646 u112 112),Z2044,Z2044⟩,⟨Z2802,(R (R Z6627 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u8 Z307 8),Z4300,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1443,Z5389,Z1443,Z1443⟩,⟨Z2259,(R (R Z5731 u96 96) u103 103),Z2259,Z2259⟩,⟨Z2979,(R (R Z6868 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R Z4450 u112 112),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1712,Z5477,Z1712,Z1712⟩,⟨(R u113 Z2518 113),(R Z5832 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3088,(R Z7693 u28 28),Z3088,Z3088⟩⟩,⟨⟨Z1024,(R Z4560 u103 103),Z1024,Z1024⟩,⟨Z1858,Z5555,Z1858,Z1858⟩,⟨Z2665,Z6164,Z2665,Z2665⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1293 93),Z5324,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z5666,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2835,Z6692,Z2835,Z2835⟩⟩,⟨⟨Z429,(R Z4351 u112 112),Z429,Z429⟩,⟨(R u29 Z1478 29),Z5414,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2306 45),(R Z5753 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3003,Z7009,Z3003,Z3003⟩⟩,⟨⟨Z920,Z4491,Z920,Z920⟩,⟨Z1786,(R Z5500 u112 112),Z1786,Z1786⟩,⟨(R u113 Z2551 113),(R Z5865 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7740 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1082 93),Z4598,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1886 45),(R Z5578 u112 112),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2682 49),Z6380,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3863,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1349,(R Z5347 u112 112),Z1349,Z1349⟩,⟨Z2197,Z5694,Z2197,Z2197⟩,⟨(R Z2861 u64 64),(R (R Z6763 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4379 u96 96),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u29 Z1505 29),Z5433,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2393 45),Z5786,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3030,(R (R Z7162 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z959,(R Z4517 u96 96),Z959,Z959⟩,⟨Z1822,Z5517,Z1822,Z1822⟩,⟨(R u49 Z2589 49),Z6008,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3237,(R (R Z7807 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z1139,(R Z4636 u103 103),Z1139,Z1139⟩,⟨Z1954,Z5597,Z1954,Z1954⟩,⟨Z2752,(R Z6508 u28 28),Z2752,Z2752⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1144 u88 88),(R Z4648 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1963,(R (R Z5603 u96 96) u112 112),Z1963,Z1963⟩,⟨Z2762,(R Z6528 u28 28),Z2762,Z2762⟩⟩,⟨⟨(R Z190 u72 72),Z3874,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1356,Z5357,Z1356,Z1356⟩,⟨Z2205,(R Z5700 u112 112),Z2205,Z2205⟩,⟨(R Z2887 u128 128),Z6797,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u12 Z520 12),Z4399,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 Z1533 93),Z5439,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z5792 u103 103),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3035,(R Z7240 u28 28),Z3035,Z3035⟩⟩,⟨⟨Z969,(R (R Z4522 u96 96) u103 103),Z969,Z969⟩,⟨Z1827,Z5522,Z1827,Z1827⟩,⟨(R u113 Z2604 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3263,(R (R Z7822 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1196 u88 88),(R Z4699 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2003,(R Z5628 u103 103),Z2003,Z2003⟩,⟨Z2781,Z6588,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z263 8),(R Z4269 u96 96),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1396,(R Z5377 u112 112),Z1396,Z1396⟩,⟨Z2238,(R Z5719 u96 96),Z2238,Z2238⟩,⟨Z2953,Z6841,Z2953,Z2953⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4425 u96 96),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5458 u96 96),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2507 113),Z5815,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3055,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3055,Z3055⟩⟩,⟨⟨(R u24 Z995 24),(R Z4544 u96 96),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1847,(R Z5540 u96 96),Z1847,Z1847⟩,⟨Z2650,Z6108,Z2650,Z2650⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1219 24),Z4727,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2068,Z5651,Z2068,Z2068⟩,⟨Z2807,Z6644,Z2807,Z2807⟩⟩,⟨⟨(R u8 Z354 8),Z4314,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1463 u76 76),(R Z5396 u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u106 Z2270 106),(R Z5742 u96 96),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u106 Z2986 106),(R (R Z6883 u64 64) u128 128),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4460,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1737 u42 42),(R (R Z5483 u103 103) u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2524 49),(R Z5837 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3099 u128 128),(R Z7710 u28 28),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1035,Z4573,Z1035,Z1035⟩,⟨Z1863,(R (R Z5561 u103 103) u112 112),Z1863,Z1863⟩,⟨Z2670,Z6220,Z2670,Z2670⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3842,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1328 u28 28),Z5330,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2172 106),(R Z5675 u112 112),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2840,(R (R Z6712 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z452 65),Z4360,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1488 93),(R Z5420 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),(R Z5764 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3008,Z7059,Z3008,Z3008⟩⟩,⟨⟨Z925,Z4499,Z925,Z925⟩,⟨Z1801,Z5505,Z1801,Z1801⟩,⟨(R u113 Z2556 113),Z5871,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3182 u64 64),(R (R Z7753 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u24 Z1099 24),Z4608,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1924,Z5583,Z1924,Z1924⟩,⟨(R u113 Z2726 113),Z6420,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,Z4678,Z1148,Z1148⟩,⟨(R Z1972 u110 110),(R Z5607 u96 96),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2769,Z6541,Z2769,Z2769⟩⟩,⟨⟨Z218,Z3878,Z218,Z218⟩,⟨Z1360,(R Z5363 u96 96),Z1360,Z1360⟩,⟨Z2212,Z5704,Z2212,Z2212⟩,⟨(R (R Z2891 u88 88) u128 128),Z6811,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z551 79),Z4406,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1553,(R Z5443 u96 96),Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5802 u112 112),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3042,Z7313,Z3042,Z3042⟩⟩,⟨⟨Z980,(R Z4530 u96 96),Z980,Z980⟩,⟨Z1831,(R Z5527 u112 112),Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6052,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3326,(R (R Z7848 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1200,(R Z4704 u112 112),Z1200,Z1200⟩,⟨(R u8 Z2034 8),(R Z5638 u112 112),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2785,Z6604,Z2785,Z2785⟩⟩,⟨⟨(R u78 Z291 78),Z4276,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1407,Z5381,Z1407,Z1407⟩,⟨Z2242,(R Z5723 u96 96),Z2242,Z2242⟩,⟨Z2964,Z6849,Z2964,Z2964⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4431,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5462 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R Z5825 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7565 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4548 u96 96),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1851,(R Z5546 u112 112),Z1851,Z1851⟩,⟨Z2654,Z6136,Z2654,Z2654⟩,Z3439⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨Z1254,Z5313,Z1254,Z1254⟩,⟨Z2083,(R (R Z5655 u96 96) u103 103),Z2083,Z2083⟩,⟨Z2817,Z6660,Z2817,Z2817⟩⟩,⟨⟨(R u8 Z360 8),(R Z4325 u96 96),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 Z1469 29),Z5407,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z5746 u96 96) u112 112),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2990,Z6924,Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4468,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u106 Z1753 106),(R Z5487 u103 103),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2528 49),(R Z5856 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3103 u128 128),(R Z7719 u28 28),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z1040 u88 88),Z4580,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1867,(R Z5565 u103 103),Z1867,Z1867⟩,⟨Z2674,Z6268,Z2674,Z2674⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1335,(R Z5335 u112 112),Z1335,Z1335⟩,⟨(R u106 Z2182 106),Z5679,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2846,(R (R Z6730 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z473 12),Z4365,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1493 93),(R Z5426 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z5775,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3016,(R (R (R Z7127 u28 28) u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨Z930,Z4507,Z930,Z930⟩,⟨(R Z1814 u103 103),Z5509,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,Z5968,Z2575,Z2575⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7775 u64 64) u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u24 Z1111 24),Z4616,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1945,(R Z5587 u96 96),Z1945,Z1945⟩,⟨Z2742,Z6436,Z2742,Z2742⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1158 24),Z4684,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1983,Z5615,Z1983,Z1983⟩,⟨Z2773,Z6556,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1383 u28 28),(R (R Z5368 u96 96) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2223,(R (R Z5709 u96 96) u103 103),Z2223,Z2223⟩,⟨(R u113 Z2927 113),(R Z6831 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4413,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1564 29),(R Z5449 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2493 49),Z5806,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3046,(R (R Z7376 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z984,(R (R Z4534 u96 96) u112 112),Z984,Z984⟩,⟨Z1835,Z5531,Z1835,Z1835⟩,⟨Z2626,Z6072,Z2626,Z2626⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4709,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u8 Z2039 8),(R Z5643 u112 112),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2796,Z6620,Z2796,Z2796⟩⟩,⟨⟨Z300,(R Z4295 u112 112),Z300,Z300⟩,⟨Z1411,Z5386,Z1411,Z1411⟩,⟨Z2250,(R (R Z5728 u96 96) u103 103),Z2250,Z2250⟩,⟨(R u106 Z2975 106),Z6857,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R Z4440 u103 103),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5469,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z5829 u103 103) u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3082,(R (R Z7617 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z1018,(R Z4552 u96 96),Z1018,Z1018⟩,⟨Z1855,Z5550,Z1855,Z1855⟩,⟨Z2662,Z6152,Z2662,Z2662⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3816,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1286 93),Z5321,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5660 u96 96),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2828,Z6676,Z2828,Z2828⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4338 u103 103),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u29 Z1474 29),(R Z5411 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2301 45),(R Z5750 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,(R Z6987 u28 28),Z2999,Z2999⟩⟩,⟨⟨Z904,(R Z4472 u96 96),Z904,Z904⟩,⟨Z1765,Z5497,Z1765,Z1765⟩,⟨(R u49 Z2532 49),Z5862,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7732 u28 28) u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u93 Z1070 93),Z4588,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,Z5575,Z1871,Z1871⟩,⟨Z2678,Z6288,Z2678,Z2678⟩,Z3575⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3859,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1344,Z5339,Z1344,Z1344⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5685 u103 103),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u24 Z2853 24),Z6744,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u106 Z495 106),Z4372,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1501 29),Z5430,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R Z5782 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3026,Z7149,Z3026,Z3026⟩⟩,⟨⟨Z934,(R Z4514 u96 96),Z934,Z934⟩,⟨Z1819,(R Z5513 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z5996,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3233 u64 64),Z7800,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1128,(R (R Z4631 u103 103) u112 112),Z1128,Z1128⟩,⟨Z1950,(R Z5593 u112 112),Z1950,Z1950⟩,⟨Z2749,(R Z6496 u28 28),Z2749,Z2749⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3721,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1191,Z4691,Z1191,Z1191⟩,⟨Z1998,Z5622,Z1998,Z1998⟩,⟨Z2777,Z6572,Z2777,Z2777⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨Z1391,(R Z5372 u96 96),Z1391,Z1391⟩,⟨Z2232,(R Z5714 u96 96),Z2232,Z2232⟩,⟨Z2942,(R Z6837 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z574 12),Z4418,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5453,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2499 49),Z5811,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3050,(R Z7490 u28 28),Z3050,Z3050⟩⟩,⟨⟨Z989,(R Z4539 u96 96),Z989,Z989⟩,⟨Z1840,(R Z5536 u96 96),Z1840,Z1840⟩,⟨Z2644,Z6088,Z2644,Z2644⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4719,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u8 Z2045 8),Z5647,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2803,(R (R Z6628 u64 64) u128 128),Z2803,Z2803⟩⟩,⟨⟨(R u8 Z310 8),Z4303,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1448,(R Z5391 u103 103),Z1448,Z1448⟩,⟨(R u12 Z2260 12),(R (R Z5738 u96 96) u112 112),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u106 Z2982 106),(R (R Z6873 u64 64) u128 128),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4451 u112 112),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R Z1733 u42 42),Z5478,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2519 113),(R Z5833 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3092,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z1025,Z4566,Z1025,Z1025⟩,⟨Z1859,Z5556,Z1859,Z1859⟩,⟨Z2666,(R (R Z6168 u64 64) u128 128),Z2666,Z2666⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1299 93),Z5325,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2164 106),(R Z5667 u112 112),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2836 u103 103),Z6696,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4352 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1483 29),Z5416,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z5757,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3004,(R (R Z7015 u64 64) u128 128),Z3004,Z3004⟩⟩,⟨⟨Z921,(R Z4494 u112 112),Z921,Z921⟩,⟨Z1788,(R Z5501 u112 112),Z1788,Z1788⟩,⟨(R u113 Z2552 113),(R Z5866 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3158,Z7741,Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1083 93),Z4599,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R Z5579 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3589⟩⟩,⟨⟨⟨Z177,Z3864,Z177,Z177⟩,⟨Z1350,Z5348,Z1350,Z1350⟩,⟨Z2198,Z5695,Z2198,Z2198⟩,⟨Z2867,(R Z6768 u28 28),Z2867,Z2867⟩⟩,⟨⟨(R u106 Z505 106),(R Z4380 u96 96),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1507 29),Z5434,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),Z5787,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3031,(R (R Z7166 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨Z960,(R Z4518 u96 96),Z960,Z960⟩,⟨Z1823,Z5518,Z1823,Z1823⟩,⟨(R u49 Z2590 49),Z6012,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R Z3258 u128 128),(R (R Z7811 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1140,(R Z4639 u103 103),Z1140,Z1140⟩,⟨Z1956,(R Z5598 u96 96),Z1956,Z1956⟩,⟨Z2753,(R Z6512 u28 28),Z2753,Z2753⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1145 u88 88),(R Z4674 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1966,(R Z5604 u96 96),Z1966,Z1966⟩,⟨Z2763,(R (R (R Z6529 u28 28) u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R Z191 u76 76),Z3875,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1357,(R Z5358 u112 112),Z1357,Z1357⟩,⟨Z2209,(R Z5701 u112 112),Z2209,Z2209⟩,⟨(R (R Z2888 u88 88) u128 128),Z6800,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4403 u112 112),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5440,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R Z2456 u64 64),(R Z5793 u103 103),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3037,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨Z970,(R (R Z4523 u96 96) u103 103),Z970,Z970⟩,⟨Z1828,Z5523,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6032,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3317,(R (R Z7826 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R Z1197 u88 88),(R Z4700 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,(R Z5629 u103 103),Z2030,Z2030⟩,⟨Z2782,Z6592,Z2782,Z2782⟩⟩,⟨⟨(R u78 Z281 78),(R Z4270 u96 96),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1400,Z5378,Z1400,Z1400⟩,⟨Z2239,(R (R Z5720 u96 96) u112 112),Z2239,Z2239⟩,⟨Z2957,Z6842,Z2957,Z2957⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4426 u96 96),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5459 u96 96) u112 112),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),Z5816,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3060,(R (R Z7545 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R u24 Z996 24),(R Z4545 u96 96),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1848,(R Z5541 u96 96),Z1848,Z1848⟩,⟨Z2651,Z6120,Z2651,Z2651⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4728,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z5652,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2809,Z6648,Z2809,Z2809⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4318,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5403 u112 112),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u106 Z2271 106),(R (R Z5743 u96 96) u112 112),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2987,(R Z6890 u28 28),Z2987,Z2987⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4463,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u106 Z1749 106),(R Z5484 u103 103),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2525 49),(R Z5853 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3100 u128 128),(R (R (R Z7711 u28 28) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z1036 u88 88),Z4576,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1864,(R Z5562 u103 103),Z1864,Z1864⟩,⟨Z2671,(R (R Z6232 u64 64) u128 128),Z2671,Z2671⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1329 u28 28),Z5331,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2176 106),Z5676,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2841,Z6713,Z2841,Z2841⟩⟩,⟨⟨(R Z455 u77 77),Z4362,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1489 93),Z5422,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),(R Z5766 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3009,(R (R Z7106 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨Z926,Z4500,Z926,Z926⟩,⟨Z1811,Z5506,Z1811,Z1811⟩,⟨(R u113 Z2557 113),Z5956,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3183,(R (R Z7767 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z1102,Z4611,Z1102,Z1102⟩,⟨Z1936,Z5584,Z1936,Z1936⟩,⟨Z2731,Z6424,Z2731,Z2731⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1152 24),Z4679,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z1974 u110 110),(R Z5609 u103 103),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2770,Z6544,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1380,(R Z5364 u96 96),Z1380,Z1380⟩,⟨Z2214,Z5705,Z2214,Z2214⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z6817 u64 64) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z554,Z4408,Z554,Z554⟩,⟨(R u29 Z1554 29),Z5445,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5803,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3043,(R Z7345 u28 28),Z3043,Z3043⟩⟩,⟨⟨Z981,(R Z4531 u96 96),Z981,Z981⟩,⟨Z1832,Z5528,Z1832,Z1832⟩,⟨(R u113 Z2615 113),(R Z6060 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1203 24),(R Z4706 u112 112),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2035,Z5639,Z2035,Z2035⟩,⟨Z2786,Z6608,Z2786,Z2786⟩⟩,⟨⟨Z292,Z4277,Z292,Z292⟩,⟨Z1408,(R Z5382 u103 103),Z1408,Z1408⟩,⟨Z2247,(R Z5724 u96 96),Z2247,Z2247⟩,⟨(R Z2967 u42 42),Z6850,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4432,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5463 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5826 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7582 u28 28),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1005,(R Z4549 u96 96),Z1005,Z1005⟩,⟨Z1852,Z5547,Z1852,Z1852⟩,⟨Z2659,Z6140,Z2659,Z2659⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),Z5314,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2095 45),(R Z5657 u96 96),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2818,Z6664,Z2818,Z2818⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z4326 u96 96),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u29 Z1471 29),(R Z5408 u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),(R Z5747 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u106 Z2991 106),(R Z6948 u28 28),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4469 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u106 Z1755 106),(R Z5494 u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2529 49),Z5857,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3104 u128 128),(R (R (R Z7726 u28 28) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z1041 u88 88),Z4583,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1868,(R Z5572 u112 112),Z1868,Z1868⟩,⟨Z2675,Z6276,Z2675,Z2675⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1337,Z5336,Z1337,Z1337⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z5682 u103 103) u112 112),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u24 Z2847 24),(R Z6737 u28 28),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4366,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨(R u93 Z1495 93),Z5427,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),Z5776,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3017,Z7128,Z3017,Z3017⟩⟩,⟨⟨Z931,Z4508,Z931,Z931⟩,⟨Z1815,(R Z5510 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2576 49),Z5980,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3209 u110 110),Z7776,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z1114,Z4619,Z1114,Z1114⟩,⟨Z1946,Z5589,Z1946,Z1946⟩,⟨Z2743,Z6440,Z2743,Z2743⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,Z4686,Z1167,Z1167⟩,⟨Z1984,(R Z5617 u103 103),Z1984,Z1984⟩,⟨Z2774,Z6560,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z233 65),Z3883,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1384 u28 28),(R Z5369 u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2224,(R Z5711 u96 96),Z2224,Z2224⟩,⟨(R u113 Z2928 113),(R Z6832 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4414,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1566 29),Z5450,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2495 49),(R Z5807 u112 112),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3047,Z7380,Z3047,Z3047⟩⟩,⟨⟨Z985,(R (R Z4535 u96 96) u112 112),Z985,Z985⟩,⟨Z1836,(R Z5532 u96 96),Z1836,Z1836⟩,⟨Z2628,Z6076,Z2628,Z2628⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4711,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u8 Z2040 8),(R Z5644 u112 112),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2797,Z6624,Z2797,Z2797⟩⟩,⟨⟨(R u8 Z303 8),(R Z4296 u112 112),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1412,Z5387,Z1412,Z1412⟩,⟨(R u12 Z2251 12),(R (R Z5729 u96 96) u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2976,(R (R Z6862 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4447,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5473 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z5830 u103 103) u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3086,(R (R Z7622 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z1019,Z4555,Z1019,Z1019⟩,⟨Z1856,(R Z5551 u103 103),Z1856,Z1856⟩,⟨Z2663,Z6156,Z2663,Z2663⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3818,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),(R Z5322 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5661 u96 96),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2831,Z6680,Z2831,Z2831⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4346,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u29 Z1475 29),Z5412,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),(R Z5751 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3000,(R (R (R Z6991 u28 28) u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨Z906,Z4476,Z906,Z906⟩,⟨Z1770,Z5498,Z1770,Z1770⟩,⟨(R u113 Z2549 113),(R Z5863 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7733,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4591 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1873 45),Z5576,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2679,(R (R Z6292 u64 64) u128 128),Z2679,Z2679⟩,Z3577⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3860,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1347,(R Z5341 u96 96),Z1347,Z1347⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5686 u103 103),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u24 Z2856 24),(R (R Z6747 u64 64) u128 128),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4377 u96 96),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1502 29),Z5431,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),Z5783,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3028,(R (R Z7151 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z936,(R Z4515 u96 96),Z936,Z936⟩,⟨Z1820,Z5515,Z1820,Z1820⟩,⟨(R u49 Z2587 49),Z6000,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3234 u64 64),Z7801,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1131,(R (R Z4632 u103 103) u112 112),Z1131,Z1131⟩,⟨Z1951,Z5594,Z1951,Z1951⟩,⟨Z2750,(R Z6500 u28 28),Z2750,Z2750⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3722,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1192,Z4692,Z1192,Z1192⟩,⟨Z1999,Z5623,Z1999,Z1999⟩,⟨Z2778,Z6576,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z251 8),Z3958,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1393,Z5373,Z1393,Z1393⟩,⟨Z2235,(R Z5715 u96 96),Z2235,Z2235⟩,⟨Z2946,(R (R (R Z6838 u28 28) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z580 12),Z4419,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1592 93),(R Z5454 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2502 49),Z5812,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3051,(R (R Z7500 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u24 Z990 24),(R Z4540 u96 96),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1843,(R (R Z5537 u96 96) u112 112),Z1843,Z1843⟩,⟨Z2645,Z6092,Z2645,Z2645⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1216 24),Z4720,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u8 Z2046 8),Z5648,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2804,Z6632,Z2804,Z2804⟩⟩,⟨⟨(R u79 Z340 79),Z4304,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1454,(R (R Z5392 u103 103) u112 112),Z1454,Z1454⟩,⟨(R u12 Z2261 12),(R Z5739 u96 96),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2983,(R (R Z6877 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z4452 u112 112),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R Z1734 u42 42),Z5479,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2521 113),(R Z5834 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3093,(R (R (R Z7704 u28 28) u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z1029,Z4568,Z1029,Z1029⟩,⟨Z1860,Z5557,Z1860,Z1860⟩,⟨Z2667,(R Z6192 u28 28),Z2667,Z2667⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3824,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1304,Z5326,Z1304,Z1304⟩,⟨(R u106 Z2165 106),Z5670,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z2837 u103 103),(R (R Z6700 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4354,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),Z5417,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z5760,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3005,(R (R Z7036 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨Z922,(R Z4495 u112 112),Z922,Z922⟩,⟨Z1789,(R Z5502 u112 112),Z1789,Z1789⟩,⟨(R u113 Z2553 113),(R Z5867 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3179 u64 64),Z7742,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4603 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1906 109),(R Z5580 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),(R Z6408 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3591⟩⟩,⟨⟨⟨Z183,Z3866,Z183,Z183⟩,⟨Z1353,Z5350,Z1353,Z1353⟩,⟨Z2199,Z5697,Z2199,Z2199⟩,⟨Z2869,Z6771,Z2869,Z2869⟩⟩,⟨⟨Z512,Z4382,Z512,Z512⟩,⟨(R u29 Z1509 29),(R Z5435 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2396 45),Z5788,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3032,(R (R Z7172 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z962,(R Z4519 u96 96),Z962,Z962⟩,⟨Z1824,Z5519,Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z6016,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z3259 u128 128),(R (R Z7814 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1141,(R Z4643 u103 103),Z1141,Z1141⟩,⟨Z1957,(R Z5599 u96 96),Z1957,Z1957⟩,⟨Z2754,(R Z6516 u28 28),Z2754,Z2754⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,(R Z4675 u112 112),Z1146,Z1146⟩,⟨Z1969,(R Z5605 u96 96),Z1969,Z1969⟩,⟨Z2764,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3876,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1358,Z5359,Z1358,Z1358⟩,⟨Z2210,Z5702,Z2210,Z2210⟩,⟨(R Z2889 u88 88),(R (R Z6805 u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4404 u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1535 93),Z5441,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2457 u16 16),(R Z5794 u103 103),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3038,Z7265,Z3038,Z3038⟩⟩,⟨⟨Z971,(R (R Z4524 u96 96) u103 103),Z971,Z971⟩,⟨Z1829,(R Z5524 u103 103),Z1829,Z1829⟩,⟨(R u113 Z2612 113),Z6036,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3318,(R (R Z7829 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1198 u88 88),(R Z4702 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2032,(R Z5630 u103 103),Z2032,Z2032⟩,⟨Z2783,Z6596,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z282 78),(R Z4272 u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1402,Z5379,Z1402,Z1402⟩,⟨Z2240,(R Z5721 u96 96),Z2240,Z2240⟩,⟨Z2959,(R (R Z6847 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4427 u96 96),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1659,(R Z5460 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2509 113),(R (R Z5823 u103 103) u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3066,(R (R Z7551 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨Z999,(R Z4546 u96 96),Z999,Z999⟩,⟨Z1849,Z5542,Z1849,Z1849⟩,⟨Z2652,(R Z6128 u28 28),Z2652,Z2652⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4731,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z5653 u96 96),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2810,(R (R Z6652 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u8 Z357 8),Z4320,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R Z1465 u76 76) u96 96),Z5404,(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨Z2276,(R (R Z5744 u96 96) u112 112),Z2276,Z2276⟩,⟨(R u106 Z2988 106),Z6893,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4464,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,(R Z5485 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2526 49),(R Z5854 u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3101 u128 128),(R Z7714 u28 28),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z1037 u88 88),Z4578,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1865,(R Z5563 u103 103),Z1865,Z1865⟩,⟨Z2672,Z6256,Z2672,Z2672⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3845,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1330 u28 28),(R Z5332 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2177 106),Z5677,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2843,(R Z6720 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z459,Z4363,Z459,Z459⟩,⟨(R u93 Z1490 93),(R Z5423 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),(R Z5767 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3011,(R Z7120 u28 28),Z3011,Z3011⟩⟩,⟨⟨Z927,Z4503,Z927,Z927⟩,⟨(R Z1812 u103 103),Z5507,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),Z5960,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7769,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u24 Z1107 24),Z4612,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1937,Z5585,Z1937,Z1937⟩,⟨Z2734,Z6428,Z2734,Z2734⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1154 24),Z4680,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1975 u110 110),(R Z5612 u112 112),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2771,Z6548,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1381 u28 28),(R (R Z5365 u96 96) u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2215,Z5707,Z2215,Z2215⟩,⟨(R u49 Z2895 49),(R Z6829 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u79 Z555 79),Z4411,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1555 29),(R Z5446 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5804,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3044,(R (R (R Z7352 u28 28) u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z982,(R Z4532 u96 96),Z982,Z982⟩,⟨Z1833,Z5529,Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z6064,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z4707 u112 112),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u8 Z2037 8),Z5641,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2787,Z6612,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z293 78),Z4280,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1409,Z5384,Z1409,Z1409⟩,⟨Z2248,(R (R Z5726 u96 96) u103 103),Z2248,Z2248⟩,⟨(R Z2970 u42 42),(R (R Z6855 u64 64) u128 128),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4435,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5464,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),(R Z5827 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R Z7587 u28 28) u64 64) u128 128),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4550 u96 96),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1853,Z5548,Z1853,Z1853⟩,⟨Z2660,Z6144,Z2660,Z2660⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1260 29),(R Z5316 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2096 45),(R (R Z5658 u96 96) u112 112),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2820,Z6668,Z2820,Z2820⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4327 u96 96),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u29 Z1472 29),(R Z5409 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2298 45),(R Z5748 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2992 106),(R Z6984 u28 28),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z883,(R Z4470 u96 96),Z883,Z883⟩,⟨(R u106 Z1756 106),Z5495,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2530 49),Z5858,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1042,Z4584,Z1042,Z1042⟩,⟨Z1869,Z5573,Z1869,Z1869⟩,⟨Z2676,Z6280,Z2676,Z2676⟩,Z3572⟩⟩,⟨⟨⟨Z139,Z3855,Z139,Z139⟩,⟨Z1341,Z5337,Z1341,Z1341⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5683 u103 103),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u24 Z2850 24),Z6740,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u78 Z491 78),Z4368,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1497 93),Z5428,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z5778,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3018,(R (R Z7136 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z932,Z4511,Z932,Z932⟩,⟨(R Z1817 u103 103),Z5511,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),(R Z5988 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3211,(R (R Z7781 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z1120,Z4620,Z1120,Z1120⟩,⟨Z1947,(R Z5590 u103 103),Z1947,Z1947⟩,⟨Z2744,Z6444,Z2744,Z2744⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1187,Z4687,Z1187,Z1187⟩,⟨Z1987,(R Z5620 u112 112),Z1987,Z1987⟩,⟨Z2775,Z6564,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z239 65),Z3884,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1385 u28 28),(R Z5370 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2225,(R (R Z5712 u96 96) u112 112),Z2225,Z2225⟩,⟨(R u113 Z2933 113),(R Z6833 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z567 12),Z4415,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1568 29),Z5451,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2496 49),(R Z5808 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3048,(R (R Z7382 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨Z986,(R (R Z4536 u96 96) u112 112),Z986,Z986⟩,⟨Z1837,(R Z5533 u96 96),Z1837,Z1837⟩,⟨Z2640,Z6080,Z2640,Z2640⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4712,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u8 Z2043 8),(R Z5645 u112 112),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2801,(R (R Z6625 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u8 Z304 8),Z4297,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1441,Z5388,Z1441,Z1441⟩,⟨(R u12 Z2252 12),(R (R Z5730 u96 96) u103 103),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u106 Z2978 106),Z6863,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4448,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5476 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z5831 u103 103) u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3087,(R Z7688 u28 28),Z3087,Z3087⟩⟩,⟨⟨Z1023,(R Z4559 u103 103),Z1023,Z1023⟩,⟨Z1857,(R Z5554 u112 112),Z1857,Z1857⟩,⟨Z2664,Z6160,Z2664,Z2664⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1292 93),Z5323,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z5662 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2834 u103 103),(R (R Z6688 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4350 u112 112),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1476 29),Z5413,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2305 45),(R Z5752 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3002,Z6992,Z3002,Z3002⟩⟩,⟨⟨Z907,(R Z4483 u103 103),Z907,Z907⟩,⟨Z1783,(R Z5499 u112 112),Z1783,Z1783⟩,⟨(R u113 Z2550 113),(R Z5864 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7735,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4592 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1879 45),(R Z5577 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2680,Z6352,Z2680,Z2680⟩,Z3578⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3861,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1348,Z5346,Z1348,Z1348⟩,⟨Z2189,(R Z5693 u112 112),Z2189,Z2189⟩,⟨(R u24 Z2859 24),Z6756,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z4378 u96 96),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u29 Z1504 29),(R Z5432 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2385 45),Z5785,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3029,(R (R Z7157 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨Z958,(R Z4516 u96 96),Z958,Z958⟩,⟨Z1821,(R Z5516 u112 112),Z1821,Z1821⟩,⟨(R u49 Z2588 49),Z6004,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3235 u64 64),(R (R Z7802 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1138,(R Z4635 u103 103),Z1138,Z1138⟩,⟨Z1953,Z5596,Z1953,Z1953⟩,⟨Z2751,(R Z6504 u28 28),Z2751,Z2751⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,(R Z4695 u112 112),Z1193,Z1193⟩,⟨Z2001,Z5624,Z2001,Z2001⟩,⟨Z2779,Z6580,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z259 8),Z4254,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1394,(R Z5374 u103 103),Z1394,Z1394⟩,⟨Z2236,(R Z5716 u96 96),Z2236,Z2236⟩,⟨Z2947,Z6839,Z2947,Z2947⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4420,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5455 u96 96),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2505 49),Z5813,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3052,(R Z7516 u28 28),Z3052,Z3052⟩⟩,⟨⟨Z992,(R Z4542 u96 96),Z992,Z992⟩,⟨Z1845,(R Z5538 u96 96),Z1845,Z1845⟩,⟨Z2647,Z6096,Z2647,Z2647⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4723,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u8 Z2048 8),Z5649,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2805,Z6636,Z2805,Z2805⟩⟩,⟨⟨(R u79 Z343 79),Z4308,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5393 u103 103),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u12 Z2262 12),(R Z5740 u96 96),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u106 Z2984 106),(R (R Z6880 u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u79 Z768 79),Z4455,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1735,Z5480,Z1735,Z1735⟩,⟨Z2522,(R Z5835 u103 103),Z2522,Z2522⟩,⟨Z3094,(R Z7705 u28 28),Z3094,Z3094⟩⟩,⟨⟨Z1030,(R Z4571 u112 112),Z1030,Z1030⟩,⟨Z1861,Z5558,Z1861,Z1861⟩,⟨Z2668,Z6212,Z2668,Z2668⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,Z5328,Z1307,Z1307⟩,⟨(R u106 Z2170 106),Z5671,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2838 u103 103),Z6704,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4357,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1485 93),Z5418,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),(R Z5762 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3006,Z7045,Z3006,Z3006⟩⟩,⟨⟨Z923,(R Z4496 u112 112),Z923,Z923⟩,⟨Z1799,Z5503,Z1799,Z1799⟩,⟨(R u113 Z2554 113),(R Z5868 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3180 u64 64),(R (R Z7747 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1091,(R Z4604 u112 112),Z1091,Z1091⟩,⟨(R u109 Z1917 109),Z5581,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2714 113),Z6412,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3868,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1354,(R Z5352 u96 96),Z1354,Z1354⟩,⟨Z2203,(R Z5698 u112 112),Z2203,Z2203⟩,⟨Z2872,Z6777,Z2872,Z2872⟩⟩,⟨⟨(R u12 Z515 12),Z4386,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1531 93),Z5437,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),(R Z5790 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3033,Z7180,Z3033,Z3033⟩⟩,⟨⟨Z967,(R Z4520 u96 96),Z967,Z967⟩,⟨Z1825,Z5520,Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z6020,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3260 u128 128),(R (R Z7816 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z1142 u88 88),(R Z4644 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1960,(R (R Z5600 u96 96) u103 103),Z1960,Z1960⟩,⟨Z2755,(R Z6520 u28 28),Z2755,Z2755⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35375 ok35375)
