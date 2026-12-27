import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s38575 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 7305658328797149446158) (lf 57349)) (node (lf 8486322024707362447522) (lf 1135043453861691459) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874309) (lf 116559775957036) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835670185) (lf 738668406630473742) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7305658333200028598407) (lf 878296495940796446) (lf 936831191234314262) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 7822320292945868685340) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150867) (lf 9371846808334429126708) (lf 14430150867) (lf 14430150867)) (node (lf 136905641205973) (lf 1130531060825522212) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161436819) (lf 1008913530458210348) (lf 8560226090190170095654) (lf 14161436819)) (node (lf 31339772813353) (lf 100066161770526) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827019) (lf 9150539929242110165056) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131196) (lf 1071971070926241872) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10478164998020038606860) (lf 954873085252239432) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341855) (lf 8265006128515753967656) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 9372062999808240975958) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 1153030365385375752) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3244397) (lf 8707800029585975410702) (lf 1335435)) (node (lf 2751766537) (lf 6346436651858344083484) (lf 2751766537) (lf 2751766537)) (node (lf 1044949476249747652) (lf 7896017207143898185774) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16980484331) (lf 1130537656418992142) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624254603) (lf 963859941058854942) (lf 1153052356557783062) (lf 13624254603)) (node (lf 532525) (lf 9150548916650155622428) (lf 532525) (lf 532525)) (node (lf 134704470319253) (lf 136351522422836) (lf 134704470319253) (lf 134704470319253)) (node (lf 17114800359) (lf 1044926383417786406) (lf 17114800359) (lf 17114800359))) (node (node (lf 12147925125) (lf 1144021519413788718) (lf 1044943972181000248) (lf 12147925125)) (node (lf 1564861) (lf 1144001175227056158) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 13422411848) (lf 15101305045) (lf 15101305045)) (node (lf 141304358969569) (lf 1130537662861443182) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1581215) (lf 116561319460942) (lf 1581215) (lf 1581215)) (node (lf 17248559293) (lf 9298113868637915480104) (lf 17248559293) (lf 17248559293)) (node (lf 7852630117) (lf 738675560167014408) (lf 7852630117) (lf 7852630117)) (node (lf 3391797) (lf 7674512144379207122956) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 7305658332095684329492) (lf 9463472261)) (node (lf 127554691580040) (lf 9150359765465805717532) (lf 127554691580040) (lf 127554691580040)) (node (lf 15906513093) (lf 954858784151945262) (lf 15906513093) (lf 15906513093)) (node (lf 140203773452463) (lf 1130533258775068692) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171471) (lf 774711505823563816) (lf 7305793448880598712356) (lf 1171471)) (node (lf 64325255864357) (lf 7379454321087469649950) (lf 64325255864357) (lf 64325255864357)) (node (lf 14967038151) (lf 12214452278) (lf 14967038151) (lf 14967038151)) (node (lf 1117025763931635894) (lf 138004547862584) (lf 1117025763931635894) (lf 1117025763931635894))) (node (node (lf 84023517546408279781031942) (lf 900827140072210486) (lf 9002902928456405270596) (lf 84023517546408279781031942)) (node (lf 1548349) (lf 9298275992726942973982) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 9372062992111659581512) (lf 6376054815) (lf 6376054815)) (node (lf 3260675) (lf 639585917635510280) (lf 3260675) (lf 3260675))) (node (node (lf 29140078370853) (lf 14228414548) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295834821) (lf 98967589650476) (lf 14295834821) (lf 14295834821)) (node (lf 9003074085041038983332) (lf 1071941932593037320) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440961) (lf 936825693676175372) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543626759) (lf 878301993364799516) (lf 1153049057888632852) (lf 1543626759)) (node (lf 7315234829) (lf 9371756723147742019612) (lf 7315234829) (lf 7315234829)) (node (lf 44535523106831) (lf 138550143057966) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727597867093) (lf 1130534358420930582) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 122893) (lf 11275624488) (lf 9003056033251550101540) (lf 122893)) (node (lf 1098981675319574676) (lf 9297933719155262193694) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1549304248956272724) (lf 138550679928886) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2072827) (lf 140750642700356) (lf 2072827) (lf 2072827))) (node (node (lf 7896026205551422750854) (lf 105558351306816) (lf 1153035867104346182) (lf 7896026205551422750854)) (node (lf 12685058205) (lf 95668786282536) (lf 12685058205) (lf 12685058205)) (node (lf 17248821471) (lf 117661971955796) (lf 17248821471) (lf 17248821471)) (node (lf 3457297) (lf 747672308692598792) (lf 3457297) (lf 3457297))) (node (node (lf 8412526037914533249156) (lf 15033720928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575462789314) (lf 9150449846254446313516) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892519) (lf 882790748511567884) (lf 1892519) (lf 1892519)) (node (lf 3408207) (lf 7305577264003856629774) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 882783596854050830) (lf 286739)) (node (lf 1384489) (lf 1144052856904466556) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 117659287601196) (lf 7047094345) (lf 7047094345)) (node (lf 9150634525732254580904) (lf 85221681070094) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11342520455) (lf 810734798842003486) (lf 1153029266813255702) (lf 11342520455)) (node (lf 855780147877691534) (lf 954848888547295260) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 1116991671688085556) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 1130537657895387172) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46731190509573) (lf 1144008874291871788) (lf 8781695105466144456742) (lf 46731190509573)) (node (lf 66524279136297) (lf 9150449838557864919070) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056403) (lf 9150548936441364922432) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 140754334384208) (lf 2089087) (lf 2089087))) (node (node (lf 8117414155484147122316) (lf 1008916280780783688) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114341567) (lf 7822320299542938452008) (lf 17114341567) (lf 17114341567)) (node (lf 1892515) (lf 9298276029010826690656) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 1153035862943596552) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 1153049057485979662) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 7379454319987958022172) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249731208) (lf 8264961095818015064110) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127590573) (lf 738675560972320788) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 1008913529518686238) (lf 7674593222366639472676) (lf 1155085)) (node (lf 3691405331) (lf 9298167905236374257692) (lf 3691405331) (lf 3691405331)) (node (lf 1098999269653364932) (lf 9372080995515052818484) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16711999671) (lf 1130537658029604902) (lf 16711999671) (lf 16711999671))) (node (node (lf 117110136348821) (lf 900827139937992756) (lf 1044949469739221048) (lf 117110136348821)) (node (lf 2056381) (lf 9298113863140357341214) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 116561655005256) (lf 16980353237) (lf 16980353237)) (node (lf 141304224751809) (lf 6051162634893771505672) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1843357) (lf 639043) (lf 1843357) (lf 1843357)) (node (lf 614467) (lf 136350717116456) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 85221278416904) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 8707538819708075819020) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 140747420925972) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 6715398554930970476572) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906513037) (lf 1135002771931119662) (lf 15906513037) (lf 15906513037)) (node (lf 139654017663150) (lf 738675561106538518) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 5301854223) (lf 878300894658461736) (lf 1153029267752779812) (lf 5301854223)) (node (lf 93091568025198314593337380) (lf 9150341752166807830558) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510272597) (lf 8265096208204882935862) (lf 6510272597) (lf 6510272597)) (node (lf 8121131113) (lf 891820488761327684) (lf 8121131113) (lf 8121131113))) (node (node (lf 10671546503) (lf 963870381587324982) (lf 8781587035567761784900) (lf 10671546503)) (node (lf 8389140541) (lf 6641602578033813061672) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 1144030862041055310) (lf 15101321431) (lf 15101321431)) (node (lf 3449251) (lf 8559928836122088685576) (lf 3449251) (lf 3449251))) (node (node (lf 88255274378863047984037892) (lf 1117009268907638868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369674949) (lf 7379517379178834346028) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 140746615382024) (lf 7047274535) (lf 7047274535)) (node (lf 3178821) (lf 8560172032700990390284) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764917767) (lf 963877533110681628) (lf 7231862349700968775702) (lf 4764917767)) (node (lf 130303739076749) (lf 8264961085922410414108) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 7822239241346715402292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727329169461) (lf 747687708499165220) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 663567) (lf 1144021519011135528) (lf 891803990382542886) (lf 663567)) (node (lf 1499191) (lf 7822203200455068467230) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 7822320312737077985344) (lf 778333) (lf 778333)) (node (lf 2072701) (lf 1044943975603830854) (lf 2072701) (lf 2072701))) (node (node (lf 1220745) (lf 963875884313002048) (lf 9003074066341757288518) (lf 1220745)) (node (lf 16980091037) (lf 6715425583125804515368) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564942032) (lf 136353669906516) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211543) (lf 882780298319167496) (lf 3211543) (lf 3211543))) (node (node (lf 88858040197222780681601030) (lf 1135030262339436640) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 8265042159511796252716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196222757368004680) (lf 936833944040112140) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424597) (lf 675618013189423118) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 7305793436785970806798) (lf 1204357)) (node (lf 57727112241189) (lf 711654508266242076) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 136350985551916) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 891797947900542990) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261111941) (lf 900809546275553310) (lf 9002902903167637831702) (lf 110512261111941)) (node (lf 1071961176664227982) (lf 1144000075715428380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933397) (lf 9150539922645040398388) (lf 5704933397) (lf 5704933397)) (node (lf 9298276040563618513076) (lf 91269867438118) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537312403) (lf 107214061289518) (lf 1153055656166457382) (lf 10537312403)) (node (lf 66524816023593) (lf 109961766567966) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956932425629850) (lf 136352327729216) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544365527102) (lf 1130537662458789992) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777399822) (lf 1117002666804314179) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 9150485872852442087464) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 138004682096667) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 1153055654153191432) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 7305586274501646270484) (lf 2483101701)) (node (lf 57728185999369) (lf 9150341751067296202780) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772246155) (lf 105564793733166) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 85222083723284) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 1116979577060089886) (lf 1153012775078117412) (lf 95118293049483)) (node (lf 16308936883) (lf 139648446742556) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 105565330604086) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309215415) (lf 138001863180344) (lf 16309215415) (lf 16309215415))) (node (node (lf 30238650327059) (lf 12080930868) (lf 1099005860212703288) (lf 30238650327059)) (node (lf 2056383) (lf 9150548917749667250206) (lf 2056383) (lf 2056383)) (node (lf 16980353181) (lf 117661166649416) (lf 16980353181) (lf 16980353181)) (node (lf 1157564759124410560) (lf 7305541231908302716936) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 319523) (lf 138546787237955) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 7084333445201925619756) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 891797947497889800) (lf 15638241477) (lf 15638241477)) (node (lf 3309881) (lf 7674584201973245181964) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13221666949) (lf 734173611149213724) (lf 8560181044298291658772) (lf 13221666949)) (node (lf 11745452171) (lf 9150368772665060474908) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472298791108) (lf 9371900848231422787630) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 2007283) (lf 85222217941014) (lf 2007283) (lf 2007283))) (node (node (lf 96217938911367) (lf 864783498371137576) (lf 9002902910864219226148) (lf 96217938911367)) (node (lf 134702322573477) (lf 6715389548831227346974) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120967255) (lf 9371900852629469298742) (lf 8120967255) (lf 8120967255)) (node (lf 17249018101) (lf 1044942876092203076) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429642887) (lf 12214362166) (lf 1153049061109858372) (lf 14429642887)) (node (lf 4094009373) (lf 7822194198753371848744) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 1117015860944044110) (lf 14967038111) (lf 14967038111)) (node (lf 3383707) (lf 675614714654539784) (lf 3383707) (lf 3383707))) (node (node (lf 95119098552453) (lf 14362001475) (lf 95119098552453) (lf 95119098552453)) (node (lf 47834058006599) (lf 9150404810258172526636) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 698136016963354636) (lf 16040927463) (lf 16040927463)) (node (lf 3293509) (lf 9002947933666353479692) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 8707601875600417259542) (lf 11208302727)) (node (lf 1062952877763674252) (lf 7379562406379015110684) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436465225) (lf 8265006135112823734324) (lf 5436465225) (lf 5436465225)) (node (lf 136905641320661) (lf 882795697320525860) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 663561) (lf 819749701120606252) (lf 140748628885542) (lf 663561)) (node (lf 11437260579666835947542) (lf 810734799580200990) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 680011) (lf 9150485886046581620800) (lf 680011) (lf 680011)) (node (lf 14020088513050675216444) (lf 1071965573368102982) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1286299) (lf 12885450816) (lf 9003056057440805912656) (lf 1286299)) (node (lf 4362592303) (lf 8264952085320225423400) (lf 4362592303) (lf 4362592303)) (node (lf 876647) (lf 9372062998708729348180) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 1098953083654176776) (lf 3391773) (lf 3391773))) (node (node (lf 96218610196615) (lf 16644333688) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259987013) (lf 9371846803936382615596) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757367775272) (lf 1130533258238197772) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3277145) (lf 6125057700878335901710) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204359) (lf 3260777) (lf 7674737325460087685134) (lf 1204359)) (node (lf 31338833174537) (lf 86871887822876) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 9372062976718496792620) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 1130531059349127182) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 107212987547678) (lf 8707908120375079010326) (lf 1006739467)) (node (lf 385065) (lf 9298113862040845713436) (lf 385065) (lf 385065)) (node (lf 64327135043605) (lf 117659824472116) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040562678857908) (lf 891803996086911014) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 117110136283283) (lf 11678277678) (lf 1062957271447273528) (lf 117110136283283)) (node (lf 516157) (lf 1008893184392675358) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 9372062987713613070400) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099197104318) (lf 1130534364192292972) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8191210140077751713934) (lf 1144024264971190339) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592313) (lf 11274928168) (lf 4362592313) (lf 4362592313)) (node (lf 7315726437) (lf 698139315229851656) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 7674485122781442850828) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 738671706507608084) (lf 4630618117)) (node (lf 128104447385737) (lf 774704903049543708) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906463941) (lf 109962840309806) (lf 15906463941) (lf 15906463941)) (node (lf 69826438291503) (lf 1130512368053829652) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10537246853) (lf 1135014319085289502) (lf 1044925280483213348) (lf 10537246853)) (node (lf 8929043885775664726162) (lf 6346436652957855711262) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12617996332616565440534) (lf 9150485880549023481910) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 15503909047) (lf 138002668585016) (lf 15503909047) (lf 15503909047))) (node (node (lf 10256777031044682629126) (lf 1144013272338382900) (lf 140753863868472) (lf 10256777031044682629126)) (node (lf 1400987) (lf 9371954882630858309662) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 136352864600136) (lf 8523620447) (lf 8523620447)) (node (lf 1157563659344150720) (lf 1152998479547695112) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1368227) (lf 963886879429279828) (lf 1368227) (lf 1368227)) (node (lf 11953868501719538221060) (lf 7379508371979579588652) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906676901) (lf 1044920334828765192) (lf 15906676901) (lf 15906676901)) (node (lf 3522875) (lf 7674593209172499939340) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006706695) (lf 774708756574732316) (lf 9002947938064399990804) (lf 1006706695)) (node (lf 3020251173) (lf 7896017197248293535772) (lf 3020251173) (lf 3020251173)) (node (lf 1062970471896088716) (lf 123156980039726) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1990835) (lf 1130512368188047382) (lf 1990835) (lf 1990835))) (node (node (lf 95668115988618) (lf 954870334661230632) (lf 8781587017975575740452) (lf 95668115988618)) (node (lf 134702859460757) (lf 7822194193255813709854) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120868937) (lf 9150593966940080570422) (lf 8120868937) (lf 8120868937)) (node (lf 140754200461544) (lf 1071964473856475204) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 118209782145171) (lf 1144014371850010678) (lf 8560226107782356140102) (lf 118209782145171)) (node (lf 12953559213) (lf 6715398561528040243240) (lf 12953559213) (lf 12953559213)) (node (lf 6510338129) (lf 17046683726) (lf 6510338129) (lf 6510338129)) (node (lf 3293449) (lf 738665109437841416) (lf 3293449) (lf 3293449))) (node (node (lf 125905424130181) (lf 1135024762163740739) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821732469624815622) (lf 7822284272944942678060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958119) (lf 1130493675819008012) (lf 1958119) (lf 1958119)) (node (lf 3260743) (lf 1153052355886694412) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355835527) (lf 1144003926019784732) (lf 7305658333195195957270) (lf 13355835527)) (node (lf 3154436111) (lf 9150449837458353291292) (lf 3154436111) (lf 3154436111)) (node (lf 15101206729) (lf 7896107282434980642868) (lf 15101206729) (lf 15101206729)) (node (lf 134706483601589) (lf 936838892849070116) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10134659219) (lf 107213927071788) (lf 7674737338654227218470) (lf 10134659219)) (node (lf 12819292327) (lf 9297969747952281223198) (lf 12819292327) (lf 12819292327)) (node (lf 1810635) (lf 1144019866924728384) (lf 1810635) (lf 1810635)) (node (lf 141304224719037) (lf 140754334302278) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1286173) (lf 1135014321366990912) (lf 1153052360450097232) (lf 1286173)) (node (lf 4228309023) (lf 819747496393097256) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 9371954913417183887446) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 8560172030501967134728) (lf 3359007) (lf 3359007))) (node (node (lf 100617059360903) (lf 16912449603) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028807) (lf 1116987273641574444) (lf 7047028807) (lf 7047028807)) (node (lf 128108608430249) (lf 140747891376140) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391835) (lf 7674584203072756809742) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 7674593210272011567118) (lf 155653)) (node (lf 8486285992611741450374) (lf 1135043458626453624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 9150539918246993887276) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129425608) (lf 738675560569667598) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1122313) (lf 783715955963707422) (lf 1044917583901818902) (lf 1122313)) (node (lf 131404458746023) (lf 109961632350236) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309199059) (lf 954862082686828596) (lf 16309199059) (lf 16309199059)) (node (lf 136905641205941) (lf 1062939682415673380) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 8707800042780114944038) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 9150404802561591132190) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056415) (lf 9298113881832055013440) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345000124) (lf 1130534362313244752) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537312397) (lf 963880277192015907) (lf 10537312397) (lf 10537312397)) (node (lf 12953575607) (lf 105564391079976) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 136354475212896) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 8560226073697495678984) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597579) (lf 3309933) (lf 8781587005880947834894) (lf 1597579)) (node (lf 7046766629) (lf 6420223628153316507676) (lf 7046766629) (lf 7046766629)) (node (lf 936859236700815496) (lf 98967723868206) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127639725) (lf 140747891392526) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 963857187447791646) (lf 1153055655092715542) (lf 11476787339)) (node (lf 532521) (lf 9371909845535072895004) (lf 532521) (lf 532521)) (node (lf 134705007206597) (lf 138550545711156) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114800343) (lf 1130531060959739942) (lf 17114800343) (lf 17114800343))) (node (node (lf 14295408773) (lf 819754099167117364) (lf 1062958370958917688) (lf 14295408773)) (node (lf 1548467) (lf 7896161313535881281566) (lf 1548467) (lf 1548467)) (node (lf 1843421) (lf 1117002666804363336) (lf 1843421) (lf 1843421)) (node (lf 141304358969537) (lf 140754334629998) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1843359) (lf 117653516173379) (lf 1843359) (lf 1843359)) (node (lf 140750441922748) (lf 117659019165736) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693637) (lf 1130493675550572552) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 8707529812508821061644) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 8560036929110215540756) (lf 10000343173)) (node (lf 127554691563656) (lf 9297933718055750565916) (lf 127554691563656) (lf 127554691563656)) (node (lf 14027366541) (lf 1008901980485697582) (lf 14027366541) (lf 14027366541)) (node (lf 139654017663206) (lf 1130534358286712852) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 2080497675) (lf 783718705078321192) (lf 7674728330355460833316) (lf 2080497675)) (node (lf 64325255864341) (lf 7822176178857304195102) (lf 64325255864341) (lf 64325255864341)) (node (lf 122609976533143) (lf 1116992771199713334) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144050660230742198) (lf 138004682096696) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 10671546515) (lf 100066497511478) (lf 1153030369411907652) (lf 10671546515)) (node (lf 4362575925) (lf 9372062969021915398174) (lf 4362575925) (lf 4362575925)) (node (lf 8523604047) (lf 14227767374) (lf 8523604047) (lf 8523604047)) (node (lf 3285391) (lf 7231763262812585050120) (lf 3285391) (lf 3285391))) (node (node (lf 29139809902597) (lf 14227767363) (lf 29139809902597) (lf 29139809902597)) (node (lf 15369576645) (lf 9297969755648862617644) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 1130534357481406472) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 1044912086343680012) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 864780749122306076) (lf 1153055654958497812) (lf 2617368583)) (node (lf 59926403915789) (lf 7084369465202851627036) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 139649654702126) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727597867061) (lf 1130537656955863062) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5435940877) (lf 13087604776) (lf 1153049058962374692) (lf 5435940877)) (node (lf 1098977826827436180) (lf 9371720695450234617886) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1549304248285167688) (lf 139650191573046) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 2089211) (lf 140754334285892) (lf 2089211) (lf 2089211))) (node (node (lf 1237141) (lf 954868679756480547) (lf 8781695123058330501190) (lf 1237141)) (node (lf 16980091061) (lf 9150368779262130241576) (lf 16980091061) (lf 16980091061)) (node (lf 15101305041) (lf 9298122900026426048596) (lf 15101305041) (lf 15101305041)) (node (lf 3195157) (lf 7674593206973476683784) (lf 3195157) (lf 3195157))) (node (node (lf 8412526040113556504708) (lf 15033172035) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 9371810775139363586092) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15503777959) (lf 1130511268005314572) (lf 15503777959) (lf 15503777959)) (node (lf 3457359) (lf 7674512145478718750734) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 891790796243009550) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 6198817663272125448220) (lf 2751782949) (lf 2751782949)) (node (lf 5436416009) (lf 9150548925446248644652) (lf 5436416009) (lf 5436416009)) (node (lf 1117020816129196200) (lf 137998239203342) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13490004103) (lf 819744752982736926) (lf 7674737329858134196246) (lf 13490004103)) (node (lf 1071961176664260774) (lf 1008892084881047580) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309182611) (lf 1135006070466002996) (lf 16309182611) (lf 16309182611)) (node (lf 139104664330421) (lf 140748494503963) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801187861) (lf 810743601377476654) (lf 9003056034351061729318) (lf 46732801187861)) (node (lf 35737953542185) (lf 9298023791147809767454) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728667) (lf 123158187999296) (lf 1728667) (lf 1728667)) (node (lf 1720444884832075870) (lf 1062977065811017832) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1302559) (lf 13423108168) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 7896107275837910876200) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 138555109113976) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 9003056017858387312648) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3195253) (lf 1153055654555844622) (lf 1089541)) (node (lf 3825541129) (lf 7822176177757792567324) (lf 3825541129) (lf 3825541129)) (node (lf 1663051) (lf 100067235512366) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1130493676355878932) (lf 15906676909) (lf 15906676909))) (node (node (lf 1946263563) (lf 10940039198) (lf 8560036937906308562980) (lf 1946263563)) (node (lf 7717969971) (lf 9371954881531346681884) (lf 7717969971) (lf 7717969971)) (node (lf 990909030104334484) (lf 864791189248278582) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16711868599) (lf 140748628738075) (lf 16711868599) (lf 16711868599))) (node (node (lf 117110136283269) (lf 963877534721294388) (lf 1062963868517138488) (lf 117110136283269)) (node (lf 1564851) (lf 9371900839435329765406) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 9150539933640156676168) (lf 14832803997) (lf 14832803997)) (node (lf 141304224555201) (lf 6124949611188743929864) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1843393) (lf 1597518) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 138549740404776) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 137997836550152) (lf 6778560549) (lf 6778560549)) (node (lf 3178809) (lf 1153003977374351372) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 8560172037099036901396) (lf 11074117765)) (node (lf 11745468587) (lf 7822203199355556839452) (lf 11745468587) (lf 11745468587)) (node (lf 15906611397) (lf 116559910174766) (lf 15906611397) (lf 15906611397)) (node (lf 139654017630382) (lf 1130493676490096662) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 5301985295) (lf 819747502097350696) (lf 7674737337554715590692) (lf 5301985295)) (node (lf 93091568025198314593337364) (lf 9297915704756752678942) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167561) (lf 116560447045686) (lf 5839167561) (lf 5839167561)) (node (lf 66528306077753) (lf 1130512371275055172) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282224791) (lf 1008906383028650038) (lf 9002947964452679057476) (lf 12282224791)) (node (lf 4094074925) (lf 6715389554328785485864) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 14362001486) (lf 17114603743) (lf 17114603743)) (node (lf 3482023) (lf 1152999579059339272) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414891845003001860) (lf 1135023667417153620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14295801989) (lf 7822239236948668891180) (lf 14295801989) (lf 14295801989)) (node (lf 7449927751) (lf 140747891343368) (lf 7449927751) (lf 7449927751)) (node (lf 3195205) (lf 1153029266142167052) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 1008895937198424092) (lf 7305649325995941199894) (lf 4765048839)) (node (lf 846771849111306380) (lf 100066027552796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465358) (lf 8264961099116549947444) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187077582389332) (lf 1130494776941264932) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 106505) (lf 783720904101576748) (lf 936839987327336486) (lf 106505)) (node (lf 34638441930775) (lf 8264925058224903012382) (lf 34638441930775) (lf 34638441930775)) (node (lf 761931) (lf 7896107289032050409536) (lf 761931) (lf 761931)) (node (lf 68727329366109) (lf 1130531063107223622) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10067542152) (lf 963875879145463872) (lf 1153051260267364422) (lf 10067542152)) (node (lf 9298023808193998979228) (lf 7379508369780556333096) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 843877) (lf 138552693194836) (lf 843877) (lf 843877)) (node (lf 3277079) (lf 891787497708126216) (lf 3277079) (lf 3277079))) (node (node (lf 88859811084653856798556166) (lf 1135030264486920288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 109962706092076) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004648) (lf 1044920335097200652) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3424599) (lf 7305586271203111387150) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3228003) (lf 7674728318260832927758) (lf 1335429)) (node (lf 3825541159) (lf 7822131141761518780444) (lf 3825541159) (lf 3825541159)) (node (lf 110514274869385) (lf 138550008840236) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 1130512367651176462) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490266249) (lf 900806791725080606) (lf 1153030366324899862) (lf 13490266249)) (node (lf 8781505959233624260750) (lf 8265096193911231774748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852433477) (lf 9298113875234985246772) (lf 7852433477) (lf 7852433477)) (node (lf 9298276040563618382004) (lf 137999849816102) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12147925139) (lf 954858789453594670) (lf 891820483057057848) (lf 12147925139)) (node (lf 11511308765289750364200) (lf 9298059819944828796958) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1810525) (lf 138551351017536) (lf 1810525) (lf 1810525)) (node (lf 17249067247) (lf 140753058881640) (lf 17249067247) (lf 17249067247))) (node (node (lf 10671546511) (lf 1117002671837872200) (lf 10671546511) (lf 10671546511)) (node (lf 17114325167) (lf 9298059825442386935848) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 698134917183275016) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 6051171644292049518604) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 7674521155976508391444) (lf 4630585349)) (node (lf 92919941079177) (lf 9297915703657241051164) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027415749) (lf 9298023799943902789678) (lf 14027415749) (lf 14027415749)) (node (lf 69826438324303) (lf 137998641856532) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10537246859) (lf 1116999920575774750) (lf 882795691481956388) (lf 10537246859)) (node (lf 12282388627) (lf 9298275991627431346204) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 9150449851752004452406) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114652887) (lf 108862053597240) (lf 17114652887) (lf 17114652887))) (node (node (lf 30238650327047) (lf 13087703092) (lf 140753058463800) (lf 30238650327047)) (node (lf 1466539) (lf 9371909846634584522782) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 9150548940839411433544) (lf 1826911) (lf 1826911)) (node (lf 9482770506747171569856) (lf 7674476113383164837896) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 352291) (lf 138551552344142) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 95669054717996) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1130512367248523272) (lf 15638241445) (lf 15638241445)) (node (lf 3359035) (lf 8560027917512914272268) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 878288799225069596) (lf 9002902902068126203924) (lf 13221798021)) (node (lf 15772016811) (lf 9297942725255005323292) (lf 15772016811) (lf 15772016811)) (node (lf 990906280788394124) (lf 117659421818926) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16443662547) (lf 137998776074262) (lf 16443662547) (lf 16443662547))) (node (node (lf 783713206178758790) (lf 878307491728326696) (lf 1153030367264423972) (lf 783713206178758790)) (node (lf 134702322573461) (lf 7084324430306089467934) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120885321) (lf 8265105215404137693238) (lf 8120885321) (lf 8120885321)) (node (lf 16712114409) (lf 1130531062973005892) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429905047) (lf 1135007172595253302) (lf 9003074065242245660740) (lf 14429905047)) (node (lf 8389107757) (lf 94569274638376) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 1144037459110920270) (lf 17114587295) (lf 17114587295)) (node (lf 3178761) (lf 7674521149379438624776) (lf 3178761) (lf 3178761))) (node (node (lf 125905692598437) (lf 14362894422) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848834) (lf 9297978762848117375020) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908967) (lf 698139315498287116) (lf 1908967) (lf 1908967)) (node (lf 3342661) (lf 1153035863212032012) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 9002749780780306956310) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 7822284264148849655836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223439) (lf 105565196386356) (lf 6510223439) (lf 6510223439)) (node (lf 136905641320629) (lf 1130511269615927332) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1225023080049508360) (lf 864785697394393132) (lf 7674728331454972461094) (lf 1225023080049508360)) (node (lf 11437260579116744491030) (lf 8264952079822667284510) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584825608356753915930) (lf 954868679756595264) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 1130534361642156102) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1302683) (lf 13087801408) (lf 1153049061915164752) (lf 1302683)) (node (lf 4362592287) (lf 98967321215016) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 9372081013107238862932) (lf 942183) (lf 942183)) (node (lf 3440925) (lf 140746615619592) (lf 3440925) (lf 3440925))) (node (node (lf 127005338443943) (lf 16643981379) (lf 127005338443943) (lf 127005338443943)) (node (lf 40136939708425) (lf 954857684640317484) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757233557544) (lf 1071941932861472780) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3293529) (lf 738668407972724750) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 8560181040999756775438) (lf 1335431)) (node (lf 57728185999399) (lf 9150296715071022415900) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 9372080991117006307372) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 1062934733740933134) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 954852741804097566) (lf 9003056025554968707094) (lf 5033271307)) (node (lf 532527) (lf 9371900838335818137628) (lf 532527) (lf 532527)) (node (lf 102762974726246480931749908) (lf 123157382692916) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114800371) (lf 1130512369261789222) (lf 17114800371) (lf 17114800371))) (node (node (lf 10537312389) (lf 13087653934) (lf 1098986069003108408) (lf 10537312389)) (node (lf 516147) (lf 10603839518) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 9372081002112122585152) (lf 8389369941) (lf 8389369941)) (node (lf 141304359002361) (lf 1099008061853302892) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1302685) (lf 1144024269602144328) (lf 1302685) (lf 1302685)) (node (lf 4362575929) (lf 1144006672785195048) (lf 4362575929) (lf 4362575929)) (node (lf 7852597349) (lf 1130484879457419272) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 1152999579327774732) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 7305649324896429572116) (lf 2483200005)) (node (lf 92919873962120) (lf 7822194192156302082076) (lf 92919873962120) (lf 92919873962120)) (node (lf 13624713357) (lf 9150485876150976970798) (lf 13624713357) (lf 13624713357)) (node (lf 69826438094895) (lf 936833944576983060) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11610988677) (lf 1144003926154002462) (lf 1062939679261130788) (lf 11610988677)) (node (lf 1482805) (lf 6420223629252828135454) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 954863182198456374) (lf 14430134471) (lf 14430134471)) (node (lf 1144050661036179670) (lf 127553751547960) (lf 1144050661036179670) (lf 1144050661036179670))) (node (node (lf 10256777044239291965458) (lf 1144021519816441908) (lf 7674737355146901635140) (lf 10256777044239291965458)) (node (lf 2056363) (lf 136350046027806) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 138551887888456) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 5534662808028219293704) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 963886874261880899) (lf 1400995) (lf 1400995)) (node (lf 11953940559313576148996) (lf 810742496161595436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 1130531058946473992) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 8707610877302113878028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 783715955829489692) (lf 1153035863748902932) (lf 1543577607)) (node (lf 7315234859) (lf 8264952078723155656732) (lf 7315234859) (lf 7315234859)) (node (lf 1062970472298741900) (lf 9150593962542034059310) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16309182643) (lf 1130531059885998102) (lf 16309182643) (lf 16309182643))) (node (node (lf 95668115988614) (lf 963877533915988008) (lf 9002947946860493013028) (lf 95668115988614)) (node (lf 134702322458773) (lf 7895981169550786134046) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120967241) (lf 9298167919530025418806) (lf 8120967241) (lf 8120967241)) (node (lf 2056315) (lf 1130534361507938372) (lf 2056315) (lf 2056315))) (node (node (lf 100615985488007) (lf 1144021519950659638) (lf 8707800060372300988486) (lf 100615985488007)) (node (lf 12953559197) (lf 7084333443002902364200) (lf 12953559197) (lf 12953559197)) (node (lf 6510321745) (lf 1135043453861691470) (lf 6510321745) (lf 6510321745)) (node (lf 3326217) (lf 7674584199774221926408) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 1135024766928781398) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 7896071249239915102252) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 747682759690207244) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 1153055654421626892) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 1144021518205829148) (lf 8560036930209727168534) (lf 11208417415)) (node (lf 7449468967) (lf 9298023790048298139676) (lf 7449468967) (lf 7449468967)) (node (lf 15034097864) (lf 109963242962996) (lf 15034097864) (lf 15034097864)) (node (lf 139104933028069) (lf 936838890701586468) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 954857689941966892) (lf 8560181054193896308774) (lf 12013707411)) (node (lf 12282290327) (lf 9371756724247253647390) (lf 12282290327) (lf 12282290327)) (node (lf 2056413) (lf 7896161332227578953792) (lf 2056413) (lf 2056413)) (node (lf 141304224653501) (lf 1044949473161969744) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10478020865789331144716) (lf 1144019869408149568) (lf 1153055658985029712) (lf 10478020865789331144716)) (node (lf 8523341879) (lf 8264961092519480180776) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 136353804124246) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 1153029265873731592) (lf 3408159) (lf 3408159))) (node (node (lf 127005875364007) (lf 16913031292) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899528713) (lf 1135001672419491884) (lf 4899528713) (lf 4899528713)) (node (lf 136904835899593) (lf 140754333827084) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473755) (lf 8560027918612425900046) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 8560036925811680657422) (lf 155655)) (node (lf 8486322021408760414342) (lf 1144050653250650179) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4899512329) (lf 9298113870836938735660) (lf 4899512329) (lf 4899512329)) (node (lf 1117020816129425576) (lf 738668412469018638) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 4899282953) (lf 878297595452440606) (lf 140747555143702) (lf 4899282953)) (node (lf 131403384938639) (lf 9150485866255372320796) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 1008905279020580916) (lf 14295916691) (lf 14295916691)) (node (lf 136905641074869) (lf 1130533259848810532) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1220629) (lf 13087637548) (lf 8781587019075087368230) (lf 1220629)) (node (lf 35737953558569) (lf 7822284265248361283614) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826971) (lf 9371900858127027437632) (lf 1826971) (lf 1826971)) (node (lf 9445872513899808129212) (lf 1130537660848177232) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914386137229) (lf 963880282359513160) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 9298023796645367906344) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 138553498501216) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 8781587002582412951560) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3285391) (lf 9002947934765865107470) (lf 1335443)) (node (lf 31338833158153) (lf 6715371533333206204444) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044945627757707400) (lf 7822239238048180518958) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726061) (lf 140754333843470) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624270987) (lf 963877533244899358) (lf 747687701855387684) (lf 13624270987)) (node (lf 1466419) (lf 123155772080156) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 139650057355316) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114800311) (lf 1062940781927301158) (lf 17114800311) (lf 17114800311))) (node (node (lf 14295670933) (lf 900818886352863267) (lf 1098987168514752568) (lf 14295670933)) (node (lf 1548459) (lf 116558836432926) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 1135017065582280776) (lf 16980386013) (lf 16980386013)) (node (lf 141304358772929) (lf 140754334679156) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15101075615) (lf 117660831105102) (lf 15101075615) (lf 15101075615)) (node (lf 565315) (lf 123156577386536) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 747682759421771784) (lf 7315693605) (lf 7315693605)) (node (lf 3506485) (lf 6051207673089068548108) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 891794094777892884) (lf 11074084997)) (node (lf 1400875) (lf 9371720694350722990108) (lf 1400875) (lf 1400875)) (node (lf 15906611409) (lf 11677581358) (lf 15906611409) (lf 15906611409)) (node (lf 1144045712696983726) (lf 1130537656821645332) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2080497671) (lf 878297596123529256) (lf 8560172045895129923620) (lf 2080497671)) (node (lf 64324987297813) (lf 8264898036627138740254) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430036119) (lf 1135007169977630774) (lf 14430036119) (lf 14430036119)) (node (lf 1144047361695858870) (lf 138005084799032) (lf 1144047361695858870) (lf 1144047361695858870))) (node (node (lf 12282159251) (lf 954863187500105782) (lf 8560226106682844512324) (lf 12282159251)) (node (lf 4362575917) (lf 9372080983420424912926) (lf 4362575917) (lf 4362575917)) (node (lf 6375989279) (lf 1117009263874179150) (lf 6375989279) (lf 6375989279)) (node (lf 3293443) (lf 7305550239107557474312) (lf 3293443) (lf 3293443))) (node (node (lf 88253503491431971867082756) (lf 14228676692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490495621) (lf 9371756731943835041836) (lf 13490495621) (lf 13490495621)) (node (lf 7449944167) (lf 1098963530357309448) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 1062926485121597452) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764852231) (lf 900827138327379996) (lf 6125057705276382412822) (lf 4764852231)) (node (lf 95119232770189) (lf 7822239228152575868956) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556295) (lf 7379517383576880857140) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528305913909) (lf 140747891458070) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 122889) (lf 1134999476013858856) (lf 1153051257985663012) (lf 122889)) (node (lf 9002857884217955877012) (lf 6641611579735509680158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549304248956272712) (lf 9298276005921082507318) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 2056435) (lf 936857584546742342) (lf 2056435) (lf 2056435))) (node (node (lf 10134659209) (lf 954868685058244672) (lf 9003056051943247773766) (lf 10134659209)) (node (lf 12684992669) (lf 9297942731852075089960) (lf 12684992669) (lf 12684992669)) (node (lf 17248821469) (lf 9371909876321398472788) (lf 17248821469) (lf 17248821469)) (node (lf 3277077) (lf 8560036922513145774088) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 15033983072) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 900814488709169196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 891797947766325260) (lf 1908841) (lf 1908841)) (node (lf 3539279) (lf 8559955861018387841038) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 936826793187803150) (lf 1106053)) (node (lf 31338833174565) (lf 6346391615862070296604) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047028745) (lf 9371909854331165917228) (lf 7047028745) (lf 7047028745)) (node (lf 1117020815994978472) (lf 882790748645785614) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 11342520453) (lf 819741998096760862) (lf 8560181045397803286550) (lf 11342520453)) (node (lf 1071952929991475342) (lf 10469621788) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8929188018558074372242) (lf 1144013269854961716) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134705544077493) (lf 140748495478820) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10182836931262867980292) (lf 819750800632234030) (lf 1153049059096592422) (lf 10182836931262867980292)) (node (lf 66524816023605) (lf 9371810767442782191646) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056395) (lf 9150593972437638709312) (lf 2056395) (lf 2056395)) (node (lf 1720444884832075838) (lf 1130533264412213352) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10551960965571011592206) (lf 13422362691) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 8265042157312772997160) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 139654620758136) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 1153049057083326472) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3277173) (lf 6051207677487115059220) (lf 872488965)) (node (lf 7046897705) (lf 8264898035527627112476) (lf 7046897705) (lf 7046897705)) (node (lf 1925323) (lf 9150404811357684154414) (lf 1925323) (lf 1925323)) (node (lf 16980484269) (lf 747682760227078164) (lf 16980484269) (lf 16980484269))) (node (node (lf 3020136461) (lf 10603749406) (lf 8707610890496253411364) (lf 3020136461)) (node (lf 12282405043) (lf 136349911810076) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364884) (lf 7822284278442500816950) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114751191) (lf 140754334040102) (lf 17114751191) (lf 17114751191))) (node (node (lf 7822230220957683957892) (lf 1008905283517022260) (lf 1098992666072973368) (lf 7822230220957683957892)) (node (lf 1564843) (lf 8265105202209998159902) (lf 1564843) (lf 1564843)) (node (lf 2072797) (lf 9298113886230101524552) (lf 2072797) (lf 2072797)) (node (lf 141303956119745) (lf 630578718380752904) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 123158188507292) (lf 136347495546947) (lf 123158188507292) (lf 123158188507292)) (node (lf 1614019) (lf 139649252048936) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 882790748243132424) (lf 15906709733) (lf 15906709733)) (node (lf 3211577) (lf 738667308461096972) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 1153029266679037972) (lf 13221601413)) (node (lf 11611234443) (lf 8264925057125391384604) (lf 11611234443) (lf 11611234443)) (node (lf 14832672909) (lf 9150539919346505515054) (lf 14832672909) (lf 14832672909)) (node (lf 1144045712696983726) (lf 747682760361295894) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 43433863667727) (lf 878301994170105896) (lf 8560181053094384680996) (lf 43433863667727)) (node (lf 93091568025196665124454420) (lf 9371702681051725103134) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8120885333) (lf 9150539923744552026166) (lf 8120885333) (lf 8120885333)) (node (lf 8121131065) (lf 936856485035114564) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429708439) (lf 1008913531129298998) (lf 1153035866970128452) (lf 14429708439)) (node (lf 4094074909) (lf 7084324435803647606824) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 1144031961552699470) (lf 15101321375) (lf 15101321375)) (node (lf 3514795) (lf 8559955857719852957704) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044026257412) (lf 1144030866671910996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 7896026213243641315372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 140746616168456) (lf 7449927719) (lf 7449927719)) (node (lf 3227973) (lf 7674737324360576057356) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 1008913529384468508) (lf 7674584207470803320854) (lf 9597689991)) (node (lf 1062952877763674276) (lf 9150404801462079504412) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929432590) (lf 100067638165556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434528969722038816768052) (lf 90170355810340) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5435924489) (lf 878297596391964716) (lf 1044926379994841126) (lf 5435924489)) (node (lf 31339772698647) (lf 95668115193886) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007711) (lf 8265042170506912530496) (lf 1007711) (lf 1007711)) (node (lf 14020088513050675347548) (lf 1062958374113345606) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 237595) (lf 1008913531800387648) (lf 1153055658313941062) (lf 237595)) (node (lf 1564735) (lf 810740297138339880) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 139652204838996) (lf 827459) (lf 827459)) (node (lf 3326231) (lf 936823494652919816) (lf 3326231) (lf 3326231))) (node (node (lf 88859811120682653817520134) (lf 1144037461594194016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 9150485875051465343020) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282128667113555558440) (lf 1130531059214909452) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178841) (lf 7674521152677973508110) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 8560172033800502018062) (lf 1597573)) (node (lf 2751782921) (lf 7895918118056491204636) (lf 2751782921) (lf 2751782921)) (node (lf 128107132035271) (lf 139649520484396) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 936833944174329870) (lf 15906726059) (lf 15906726059))) (node (node (lf 900812293645844612) (lf 900827138461597726) (lf 8560226081394077073430) (lf 900812293645844612)) (node (lf 4362461229) (lf 116558702215196) (lf 4362461229) (lf 4362461229)) (node (lf 5704818709) (lf 9371900851529957670964) (lf 5704818709) (lf 5704818709)) (node (lf 9150688575524852891828) (lf 882796796832153638) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14295408787) (lf 963865983540641827) (lf 936856480001851448) (lf 14295408787)) (node (lf 11511308769138242404392) (lf 954849988058923038) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510321749) (lf 139650862661696) (lf 6510321749) (lf 6510321749)) (node (lf 17249067199) (lf 140754334580840) (lf 17249067199) (lf 17249067199))) (node (node (lf 12819095695) (lf 1135017065582231619) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 9371846801737359360040) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 1130480481410842632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260711) (lf 639588116658765836) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 8559964871516177481748) (lf 1409392645)) (node (lf 128104447402149) (lf 6641602571436743295004) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906513099) (lf 900815588220796974) (lf 15906513099) (lf 15906513099)) (node (lf 69826438324271) (lf 882790749048438804) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11610988683) (lf 1134996726899245086) (lf 891802890870915108) (lf 11610988683)) (node (lf 16308953267) (lf 9372062967922403770396) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 9371810780636921724982) (lf 1761367) (lf 1761367)) (node (lf 17114652855) (lf 138001997414456) (lf 17114652855) (lf 17114652855))) (node (node (lf 47832447049751) (lf 1135006073083625524) (lf 140753326932024) (lf 47832447049751)) (node (lf 1466523) (lf 123155906297886) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 9298122893429356281928) (lf 6510338135) (lf 6510338135)) (node (lf 1157564759124213952) (lf 8559919828922833928200) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 417827) (lf 139646433083459) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 9150368781461153497132) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 936833943771676680) (lf 16443613413) (lf 16443613413)) (node (lf 3391803) (lf 8707601870102859120652) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7231862348606289805445) (lf 756694358065217564) (lf 1153030366190682132) (lf 7231862348606289805445)) (node (lf 15771984011) (lf 9371729701549977747484) (lf 15771984011) (lf 15771984011)) (node (lf 1062963874826322060) (lf 9298122879135705120814) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16443662515) (lf 1130511268676403222) (lf 16443662515) (lf 16443662515))) (node (node (lf 86871016292486) (lf 900812295390167080) (lf 8560226089090658467876) (lf 86871016292486)) (node (lf 103915996881045) (lf 7379472335485979164702) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510256201) (lf 117659958689846) (lf 6510256201) (lf 6510256201)) (node (lf 17249018089) (lf 1062957274601717828) (lf 17249018089) (lf 17249018089))) (node (node (lf 100615985488019) (lf 1135007169977540662) (lf 1153052359644790852) (lf 100615985488019)) (node (lf 8389107741) (lf 9150359772062875484200) (lf 8389107741) (lf 8389107741)) (node (lf 1144037465621446814) (lf 16643981390) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3211529) (lf 1153003977105915912) (lf 3211529) (lf 3211529))) (node (node (lf 99517145063557) (lf 1117010363385823299) (lf 99517145063557) (lf 99517145063557)) (node (lf 98530627489893313900199942) (lf 9371765739143089799212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257863) (lf 698140415009931276) (lf 15638257863) (lf 15638257863)) (node (lf 3162439) (lf 1153049057351761932) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134610055) (lf 1116999920441557020) (lf 1153011674626949142) (lf 10134610055)) (node (lf 1062952877763625100) (lf 8265006121918684200988) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223433) (lf 9371810779537410097204) (lf 6510223433) (lf 6510223433)) (node (lf 139104664576213) (lf 891802896575283236) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1204243) (lf 900827139401121836) (lf 8560172046994641551398) (lf 1204243)) (node (lf 12282388647) (lf 98966650126366) (lf 12282388647) (lf 12282388647)) (node (lf 1827037) (lf 12885540928) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 1130537660177088582) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269907) (lf 1116998268757762112) (lf 8781713142954398154832) (lf 1269907)) (node (lf 8523358271) (lf 9150395800859894513704) (lf 8523358271) (lf 8523358271)) (node (lf 942187) (lf 123159664394326) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 7305793433487435923464) (lf 3490077) (lf 3490077))) (node (node (lf 100616656707719) (lf 16644595832) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436416071) (lf 963864884029276204) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915977) (lf 1130534357749841932) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342681) (lf 7231862345302922264590) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1153030365788028942) (lf 1597575)) (node (lf 57727112241161) (lf 9297870667660967264284) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 810743595673223214) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478765) (lf 1071941932995690510) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9597722763) (lf 954849988058832926) (lf 1153049058022850582) (lf 9597722763)) (node (lf 4362444841) (lf 8265105201110486532124) (lf 4362444841) (lf 4362444841)) (node (lf 134704470319301) (lf 9150593965840568942644) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712098007) (lf 936839992360697894) (lf 16712098007) (lf 16712098007))) (node (node (lf 12147990677) (lf 1135002774548742190) (lf 140750642249784) (lf 12147990677)) (node (lf 1007679) (lf 1116979577060179998) (lf 1007679) (lf 1007679)) (node (lf 6241820701) (lf 954873077803106376) (lf 6241820701) (lf 6241820701)) (node (lf 141304359002337) (lf 1130537662727225452) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12953313437) (lf 116559171977294) (lf 12953313437) (lf 12953313437)) (node (lf 1441187619047702584) (lf 7896161319033439420456) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 698140414741495816) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 6051198665889813790732) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 7674584206371291693076) (lf 4630683653)) (node (lf 127554691580068) (lf 7895981168451274506268) (lf 127554691580068) (lf 127554691580068)) (node (lf 15906463885) (lf 9298059828740921819182) (lf 15906463885) (lf 15906463885)) (node (lf 13503584176538450182190) (lf 1130531059751780372) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 11611119757) (lf 1144001175226966046) (lf 1098968476816965668) (lf 11611119757)) (node (lf 64324987412501) (lf 6715371534432717832222) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 963870381587415094) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050661036179638) (lf 138004279394360) (lf 1144050661036179638) (lf 1144050661036179638))) (node (node (lf 10256777044238822162438) (lf 864791194952532022) (lf 8560181070686570725444) (lf 10256777044238822162438)) (node (lf 2056347) (lf 138549069316126) (lf 2056347) (lf 2056347)) (node (lf 6376054863) (lf 139651399532616) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 6051171642093026263048) (lf 3195139) (lf 3195139))) (node (node (lf 1466531) (lf 963886881576763476) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 7896017206044386557996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1062934733338279944) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 1153012773467504652) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 878300893853155356) (lf 8707908119275567382548) (lf 2617319431)) (node (lf 3020201997) (lf 98966515908636) (lf 3020201997) (lf 3020201997)) (node (lf 44535523139655) (lf 9371954891426951331886) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 1062934734277804054) (lf 2007157) (lf 2007157))) (node (node (lf 783713206178758790) (lf 1008898686447255592) (lf 1153035864822644772) (lf 783713206178758790)) (node (lf 846776247694688404) (lf 94568603549726) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12691900407449786155080) (lf 9371954895824997842998) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 1024123) (lf 1130537660042870852) (lf 1024123) (lf 1024123))) (node (node (lf 118208171532423) (lf 900825483422752832) (lf 8781587036667273412678) (lf 118208171532423)) (node (lf 16980123837) (lf 7379481348182792060968) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348688) (lf 1144050653250650190) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195149) (lf 8560027915313891016712) (lf 3195149) (lf 3195149))) (node (node (lf 125906229502117) (lf 1144031966183538774) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 8265006130714777223212) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 85221546852364) (lf 16040911015) (lf 16040911015)) (node (lf 3342663) (lf 6051198666989325418510) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 756694358199435294) (lf 8707610882799672016918) (lf 13355901063)) (node (lf 7449468943) (lf 9371810766343270563868) (lf 7449468943) (lf 7449468943)) (node (lf 1728595) (lf 9150485879449511854132) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 1130517866685792292) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161191059) (lf 963864884028997667) (lf 9002902911963730853926) (lf 14161191059)) (node (lf 855784546461073558) (lf 7084369466302363254814) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810587) (lf 8265096213702441074752) (lf 1810587) (lf 1810587)) (node (lf 139104664527069) (lf 1130531063778312272) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478164980977407000588) (lf 1144019866924638272) (lf 1153055660595642472) (lf 10478164980977407000588)) (node (lf 4228243487) (lf 100066832859176) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 138552827412566) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 7674737322161552801800) (lf 3440927) (lf 3440927))) (node (node (lf 127005338427527) (lf 17046683715) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259986953) (lf 1144008871808450604) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899561) (lf 698139315632504846) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490139) (lf 8781388847497343172622) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155659) (lf 3473761) (lf 1153012773601722382) (lf 155659)) (node (lf 8486322024707295297670) (lf 1144052854756982908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 9371900847131911159852) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 747682759824424974) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9740205152082650513412) (lf 810737553727979550) (lf 8560172038198548529174) (lf 9740205152082650513412)) (node (lf 131404458745999) (lf 9298059818845317169180) (lf 131404458745999) (lf 131404458745999)) (node (lf 16309215443) (lf 12080234548) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461525) (lf 1071946881670430756) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 29139004465157) (lf 1135001675037114412) (lf 1153035864956862502) (lf 29139004465157)) (node (lf 66524816023607) (lf 105563719991326) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728715) (lf 117660629778496) (lf 1728715) (lf 1728715)) (node (lf 9335178535360133824700) (lf 140751448268880) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506572181645) (lf 963880284506996808) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 9371810772940340330536) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 139653010145376) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 9002947931467330224136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3342703) (lf 1153035863346249742) (lf 1597587)) (node (lf 57728185999397) (lf 7084306414808068325404) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044949476249747592) (lf 7896026214343152943150) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16980484325) (lf 698140415546802196) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 1008895937332641822) (lf 7305658340891777351716) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 9150593952646429409308) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 9298276004821570879540) (lf 134704470204565) (lf 134704470204565)) (node (lf 16711999703) (lf 1071947981182058534) (lf 16711999703) (lf 16711999703))) (node (node (lf 99516339626117) (lf 900818892459933748) (lf 140750776483896) (lf 99516339626117)) (node (lf 1548443) (lf 9150539910550412492830) (lf 1548443) (lf 1548443)) (node (lf 1810645) (lf 7896161336625625464904) (lf 1810645) (lf 1810645)) (node (lf 141304224751841) (lf 5239505895649074839560) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1581213) (lf 123158389325902) (lf 1581213) (lf 1581213)) (node (lf 581699) (lf 9150593959243499175976) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1130494775062216712) (lf 7852564549) (lf 7852564549)) (node (lf 3408183) (lf 7674521151578461880332) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 936830091722686484) (lf 13221568645)) (node (lf 3154485291) (lf 6641611578635998052380) (lf 3154485291) (lf 3154485291)) (node (lf 14832771213) (lf 1116988373153202222) (lf 14832771213) (lf 14832771213)) (node (lf 131407344877742) (lf 140754333892628) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3154370575) (lf 810740302842593320) (lf 8707745998485074772004) (lf 3154370575)) (node (lf 93089501971846011145191444) (lf 92369580261406) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 999917328870719638) (lf 1144014369366589494) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 17181925432) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 954863182198366262) (lf 8707800059272789360708) (lf 14429642899)) (node (lf 4362575901) (lf 6420241649148895789096) (lf 4362575901) (lf 4362575901)) (node (lf 8523603999) (lf 1135023662652096590) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 7674485120582419595272) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044227608610) (lf 1117009263874179139) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111478853765) (lf 7084369473998944649260) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 1130537656016338952) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 140746884055052) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 954870333855924252) (lf 738672806019235862) (lf 2617434119)) (node (lf 103915460010125) (lf 7896026204447548293148) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197523471) (lf 819754093462863924) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329300533) (lf 140754333909014) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5435940873) (lf 1135014319756378152) (lf 1153055656032239652) (lf 5435940873)) (node (lf 1098981675319459988) (lf 7379481342685233922078) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1549304248956256328) (lf 9372080996614564446262) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 2056427) (lf 1130517868967493702) (lf 2056427) (lf 2056427))) (node (node (lf 1237129) (lf 954868679756505152) (lf 1153049061244076102) (lf 1237129)) (node (lf 16980091053) (lf 9371729708147047514152) (lf 16980091053) (lf 16980091053)) (node (lf 17248821457) (lf 123159530176596) (lf 17248821457) (lf 17248821457)) (node (lf 3162391) (lf 1153012773199069192) (lf 3162391) (lf 3162391))) (node (node (lf 30239724216359) (lf 1117015865977405536) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 7822320301741961707564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500509225) (lf 1130512367516958732) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178833) (lf 6051207674188580175886) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 140747018272782) (lf 1138821)) (node (lf 22542605918217) (lf 6641539521041959993372) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 123156845821996) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 1130511268139532302) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490004101) (lf 864780749256523806) (lf 8707754997987748134934) (lf 13490004101)) (node (lf 1071961176664260750) (lf 1116978477548552220) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 116560312827956) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 140754334023716) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981059645083369476) (lf 864786796906020910) (lf 1153051258119880742) (lf 10182981059645083369476)) (node (lf 66524279119913) (lf 900806792127774750) (lf 66524279119913) (lf 66524279119913)) (node (lf 1663131) (lf 9371954901322555981888) (lf 1663131) (lf 1663131)) (node (lf 1720444884831944766) (lf 1130534363923857512) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 10551960982613777399830) (lf 13423370312) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325175) (lf 109962437656616) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 139654889193596) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 1153051256106614792) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 6124994653782087483412) (lf 1409359877)) (node (lf 7046766601) (lf 92369446043676) (lf 7046766601) (lf 7046766601)) (node (lf 1663115) (lf 8265006131814288850990) (lf 1663115) (lf 1663115)) (node (lf 1135037413930598572) (lf 1130494775867523092) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9887652997285959254020) (lf 13087522846) (lf 9002758795676143108132) (lf 9887652997285959254020)) (node (lf 12148170899) (lf 138548935098396) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 8265006136212335362102) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114751159) (lf 107762541953080) (lf 17114751159) (lf 17114751159))) (node (node (lf 1237015) (lf 1008913530995081268) (lf 140751447654456) (lf 1237015)) (node (lf 1564827) (lf 117658348077086) (lf 1564827) (lf 1564827)) (node (lf 1810589) (lf 9371900862525073948744) (lf 1810589) (lf 1810589)) (node (lf 1157564759124410592) (lf 7231754255613330292744) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 303139) (lf 136352529055822) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 9372062974519473537064) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1130511267736879112) (lf 16443580645) (lf 16443580645)) (node (lf 3277113) (lf 7305649320498383061004) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 7674737328758622568468) (lf 11074183301)) (node (lf 15772000427) (lf 95667980976156) (lf 15772000427) (lf 15772000427)) (node (lf 15906414733) (lf 9298113871936450363438) (lf 15906414733) (lf 15906414733)) (node (lf 1990771) (lf 1130494776001740822) (lf 1990771) (lf 1990771))) (node (node (lf 96217938911371) (lf 864783491727163427) (lf 8707755005684329529380) (lf 96217938911371)) (node (lf 99517816152213) (lf 6641602572536254922782) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510272585) (lf 9298113876334496874550) (lf 6510272585) (lf 6510272585)) (node (lf 8121032761) (lf 1130517868833275972) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282159239) (lf 12215148598) (lf 9003056050843736145988) (lf 12282159239)) (node (lf 8389107765) (lf 774711500119310376) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 15033172046) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 1153002877594271752) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 1008923977362178134) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 100067101294636) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 140754333794312) (lf 6912794663) (lf 6912794663)) (node (lf 3260741) (lf 1153030365653811212) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 8560027923010472411158) (lf 10134560903)) (node (lf 1062944631225090188) (lf 9297978754052024352796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 864790089736650804) (lf 1712209) (lf 1712209)) (node (lf 139104933028083) (lf 137999715598372) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 663565) (lf 810742501865848876) (lf 1098969576328593446) (lf 663565)) (node (lf 11437260579666835947558) (lf 9150368773764572102686) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 778267) (lf 109964048269376) (lf 778267) (lf 778267)) (node (lf 14020088513050675347516) (lf 1130533262130511942) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 253979) (lf 12886237248) (lf 8781695128555888640080) (lf 253979)) (node (lf 4362592311) (lf 7822230227550390878248) (lf 4362592311) (lf 4362592311)) (node (lf 827427) (lf 9298276022413756923988) (lf 827427) (lf 827427)) (node (lf 3375389) (lf 1044909887320424456) (lf 3375389) (lf 3375389))) (node (node (lf 100617059377319) (lf 1144037463741677664) (lf 100617059377319) (lf 100617059377319)) (node (lf 4899528773) (lf 9298059827641410191404) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 1062934733606715404) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211609) (lf 1153003977508569102) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1153029266276384782) (lf 1138823)) (node (lf 7046766631) (lf 8264852999531353325596) (lf 7046766631) (lf 7046766631)) (node (lf 114912455614601) (lf 9298276000423524368428) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 1044920335231418382) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 89620801503262) (lf 1153035863883120662) (lf 1138699)) (node (lf 385069) (lf 9150539909450900865052) (lf 385069) (lf 385069)) (node (lf 7852433429) (lf 8265105214304626065460) (lf 7852433429) (lf 7852433429)) (node (lf 9298262528114529304756) (lf 1130511269750145062) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99516339626131) (lf 1008901984982138926) (lf 1044942872669356088) (lf 99516339626131)) (node (lf 11511308769138242388008) (lf 963857187447881758) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8389402717) (lf 9298276011418640646208) (lf 8389402717) (lf 8389402717)) (node (lf 17114718399) (lf 1071986464089030764) (lf 17114718399) (lf 17114718399))) (node (node (lf 14966579343) (lf 1135017070347386952) (lf 14966579343) (lf 14966579343)) (node (lf 1581121) (lf 1008898681950814248) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 698136016694919176) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 7305550241306580729868) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 9002686729286012026900) (lf 2483134469)) (node (lf 128104447402121) (lf 6715389547731715719196) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027415693) (lf 7896107279136445759534) (lf 14027415693) (lf 14027415693)) (node (lf 69826438291535) (lf 1130511268542185492) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293049477) (lf 1134993975838007326) (lf 936838887815708708) (lf 95118293049477)) (node (lf 16308920467) (lf 9372080982320913285148) (lf 16308920467) (lf 16308920467)) (node (lf 5839052823) (lf 109963377180726) (lf 5839052823) (lf 5839052823)) (node (lf 17114521783) (lf 114359611818040) (lf 17114521783) (lf 17114521783))) (node (node (lf 10256632915856606773254) (lf 1135006070465912884) (lf 140753461166136) (lf 10256632915856606773254)) (node (lf 2056371) (lf 9150593953745941037086) (lf 2056371) (lf 2056371)) (node (lf 6510338127) (lf 123158724870216) (lf 6510338127) (lf 6510338127)) (node (lf 1157564758855778496) (lf 9002641686692668473352) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1351843) (lf 139651063988302) (lf 1351843) (lf 1351843)) (node (lf 11953940565910847266882) (lf 7084360466799689891884) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676933) (lf 1130517864806744072) (lf 15906676933) (lf 15906676933)) (node (lf 3506491) (lf 1153011673955860492) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 878294296783290396) (lf 8560226080294565445652) (lf 1105927)) (node (lf 1417261) (lf 7084360458003596869660) (lf 1417261) (lf 1417261)) (node (lf 1062970472298791052) (lf 9371909855430677545006) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1990867) (lf 891797948437413910) (lf 1990867) (lf 1990867))) (node (node (lf 95667109314694) (lf 900827139132686376) (lf 8707800041680603316260) (lf 95667109314694)) (node (lf 134702859460773) (lf 774706002561171486) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967253) (lf 123157516910646) (lf 8120967253) (lf 8120967253)) (node (lf 141303956283625) (lf 1130533261996294212) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 118208171532435) (lf 1135014320695902262) (lf 1153055658179723332) (lf 118208171532435)) (node (lf 12953559221) (lf 9297933724652820332584) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 16912449614) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 6125057697579801018376) (lf 3260681) (lf 3260681))) (node (node (lf 125906229469349) (lf 1117010368419266646) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 7379562415175108132908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 738675560435449868) (lf 15638257831) (lf 15638257831)) (node (lf 3211591) (lf 1153051256375050252) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 1135014318951071772) (lf 747680005273993238) (lf 11208351879)) (node (lf 1433647) (lf 105563585773596) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076936) (lf 7822320306140008218676) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104664576181) (lf 1130512369127571492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675923) (lf 94568939372588) (lf 1153029267886997542) (lf 1543675923)) (node (lf 12282388631) (lf 9150395795362336374814) (lf 12282388631) (lf 12282388631)) (node (lf 1810643) (lf 1116998268757852224) (lf 1810643) (lf 1810643)) (node (lf 141304224719085) (lf 140750777180230) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269899) (lf 1135012667535679552) (lf 9003074071839315427408) (lf 1269899)) (node (lf 4228309039) (lf 7379517376979811090472) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 9150593984532266614870) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 7674728314962298044424) (lf 3522845) (lf 3522845))) (node (node (lf 127005875314855) (lf 16912769148) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874311) (lf 11543363628) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915945) (lf 1130537656284774412) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359067) (lf 7305649321597894688782) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204363) (lf 3195245) (lf 8560226076996030562318) (lf 1204363)) (node (lf 3825541157) (lf 9371657643955939688476) (lf 3825541157) (lf 3825541157)) (node (lf 128107132035209) (lf 7822230230848925761582) (lf 128107132035209) (lf 128107132035209)) (node (lf 1639370194860933164) (lf 1130534357884059662) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11476770955) (lf 954870333990141982) (lf 1153051257046138902) (lf 11476770955)) (node (lf 368681) (lf 117658213859356) (lf 368681) (lf 368681)) (node (lf 117112149942421) (lf 9298167918430513791028) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712097975) (lf 1130517866820010022) (lf 16712097975) (lf 16712097975))) (node (node (lf 14295474325) (lf 1144009973803499566) (lf 936857579513495608) (lf 14295474325)) (node (lf 94905178124558540946620442) (lf 1134993975838097438) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 963880277192065096) (lf 8389369885) (lf 8389369885)) (node (lf 141304359002305) (lf 140754334613612) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15100797085) (lf 116553870327875) (lf 15100797085) (lf 15100797085)) (node (lf 17248559295) (lf 116559507521576) (lf 17248559295) (lf 17248559295)) (node (lf 7047258149) (lf 1130485978969063432) (lf 7047258149) (lf 7047258149)) (node (lf 3375413) (lf 666609714423037964) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 8560027921910960783380) (lf 4630814725)) (node (lf 1044928033423917192) (lf 94568469331996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14832771269) (lf 9371846805035894243374) (lf 14832771269) (lf 14832771269)) (node (lf 140203773485231) (lf 1062934734143586324) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 774704907278172292) (lf 1144021518340046878) (lf 140748494667812) (lf 774704907278172292)) (node (lf 31339638464533) (lf 7084306415907579953182) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134423) (lf 1008906378532208694) (lf 14430134423) (lf 14430134423)) (node (lf 1144050661036048566) (lf 129752774836280) (lf 1144050661036048566) (lf 1144050661036048566))) (node (node (lf 10256777044239291965446) (lf 900819991971561526) (lf 8707755023276515573828) (lf 10256777044239291965446)) (node (lf 9224227824150015983770) (lf 139648580960286) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 9298276015816687157320) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 6124958618387998687240) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 1008922877850550356) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 8264952087519248678956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 1130533257969762312) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 882782497342423052) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764803079) (lf 819744752848519196) (lf 9003056024455457079316) (lf 4764803079)) (node (lf 7315234853) (lf 9297969746852769595420) (lf 7315234853) (lf 7315234853)) (node (lf 61028331806791) (lf 136351119769646) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727329415221) (lf 1130533258909286422) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1006739465) (lf 1008913530189774888) (lf 8707908128071660404772) (lf 1006739465)) (node (lf 1098981675319574692) (lf 9150359766565317345310) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1549291054145634376) (lf 136351656640566) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1040507) (lf 140750642962500) (lf 1040507) (lf 1040507))) (node (node (lf 118209782210711) (lf 105564055650368) (lf 9002947965552190685254) (lf 118209782210711)) (node (lf 12685058221) (lf 783718699374067752) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 1144052852273938510) (lf 15101321425) (lf 15101321425)) (node (lf 3408145) (lf 1153011673687425032) (lf 3408145) (lf 3408145))) (node (node (lf 8412490009117514285188) (lf 15033172003) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007083520135) (lf 105564659515436) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892551) (lf 137998104985612) (lf 1892551) (lf 1892551)) (node (lf 3359055) (lf 666610813934665742) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 774708756708950046) (lf 891795194289520662) (lf 13356032135)) (node (lf 61026049777679) (lf 900805692616146972) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 9298059832039456702516) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028021) (lf 1044925283906158628) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013723795) (lf 1008900885470511148) (lf 1153030367398641702) (lf 12013723795)) (node (lf 35737953558581) (lf 8264961087021922041886) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 116561118134336) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131228) (lf 1062963871671484496) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164998020038606868) (lf 109956397858883) (lf 1153055660864077932) (lf 10478164998020038606868)) (node (lf 8523341871) (lf 9371765736944066543656) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 139652339056726) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 8560181037701221892104) (lf 3473695) (lf 3473695))) (node (node (lf 6715398561535624495238) (lf 17047249022) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436416069) (lf 7896161321232462676012) (lf 5436416069) (lf 5436416069)) (node (lf 128108474212521) (lf 698140415144149006) (lf 128108474212521) (lf 128108474212521)) (node (lf 3539291) (lf 9002749776382260445198) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p38575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20cc3a9808700064bcc0728ff92606062c0c992f120d91d8e865805f096a12dc83686c10ca2436c3b1808725e64c2e0728ff903264c0a3b1c5cb00be1d543ad88350f761d8c3ee83d708ce3fe40c9816102c603d481e8497005e0b0c08753099eb60a14983c0e51ff14c1635e863f0b294c0e072930287ab0e9c0c587d90eae0f5404380c925e64c0e9588ff8a5170ebc209928aa60301fc90e52ff8ca216ec2ca52fd82d240f297dc49507794be6977813c8f8b0eb43e252f780b604f40018086a5eb1eec40e85eaa5e700c40168fb0a5e30e9c1ec813925df4b6c3ec52eda5ae017c40d92eb810e4ba64008758a5cf177c03983e6a4f306bc93c52e583624b8a950c1b1043207ac9508086a5c7172403381eca5c30ebc1f052df836203dc17681ed027a4b763ca92db904a1daa173c07907c90b8e173832305c547d603f91f48d33047c29584ac8d271a642be8692a5b311e4291845aa5af171c2f752d58da24372969c5bf03c5127e24f8510a5a3027405f52cf8ca21a42966c6510b761a4208bc3ad0b7e078c08b80b300514b2e1c582fca593164c01452c7a58e4b249639128a5931b348b841c9835e00dc13181c8a58f1b3c364912ca58b194495a52c382520b82960c09d01a54afe37186e10e651b0e32886948d7f1afc2c286c2a57b06e490f52bb870a484295cc84f0f730c7c3e387b8a56f21243d4c8310f514ad62ec87130d794ace35e86bb05f6131a415c83510554ac604e80d4a55f06ec1268028a55b09dc32352ab80361652954c5cf07af0e9c1eb52a7874e01ac1ec482d904a20b2952c2ad067d4a8e0dc85dd0b294a863248752a53f01b493847878f0e4a7641a8754a53717b494cc1eb252f192440a5295a5061f9a949c7d510661d4a948c01924914a3e1258288a51b3b1415f8e448fd320f441887e8a517011c1e652898b2a1b9432b8510a50f174430241cd835e47b40e65285868e0e721ddc3a507754a0e41987d4a50306bc0e4527f8512191a377c6dd069e1bba93ec5d10c05194e3728652a4f7191c125833e8ca7194c2885279857e167c01d81caa4ef167420185eea4eb06c403382ed03d649ce189879110661eaa938c24b0146034a937c68b0e0549b60a68551033149ae2a983950e3149a629383c108a5499e0b7837d019a0642932c6870cea1652931c80910161f0a930c6e10a5219f4383525f87121c6292ec16d092e05fa382c52d0e09496e37087030e0a19442da85948e7f007c00c855101a91cf6005873f0e790fa603e83e8a4b3157438892579086200a1f4c3af098a177c1f452558b6608d430352538b8a17c2251c59f0391127624e84a30a2149460bc924f8aae06b2926c5d70409492e051828101a5492600f80d4a48f0ad419f52458a4e115a3f8d2370f591d0e3a187f109c51ebe41287aea4870eb40db8053005149062408510a47f1044919523d906a1d8a70fc3570359387670f8e1d0a2148ee91b88168fa320043e852398fde48de41a8786a46b1054919c5d524551e3e07d833e8e8f1d1c3c740a782ee029a918c819245f20943f8522d814a03523f5c2c319211de63f5877887c70ebc1f1522b875e0f92914c5e3051548761d7921ca44f0b442de86550d2d48960e88028a42f485c3bc52238c620a3a425c4690e961dfa3a8c7510ef11bb636e86ec8fc7212c3f14a9b89922a6a910c6110c85487e2f08206a43b178c1f2521b8bc2081290cc1b9040d485e4228802a42b04540918028a427162c348521184960a3a907c52709551f7e29b851908d21d443ef520d875e0fa2905d1ef0ab948261d792078bc60fa2902c1b90bc6081a901c52308f2114a3b2c8250ec920864178820a403194434751ff9b0a18b460751fd8a46114a8fdc52506c647e63708704a3ef20d43e551f58bc608128f9c77110091d2e3a587e28ea31d448f8c8030ab947be41c88048fd7211441b47498e921faa8f6c7d110021e328f5c52d08b147a61ac91c2a3cf138c8f2c7cb106a1fba8f1c7a310621dca8f0c7cb106a205a8efc17302ee03528eec663069e1bc28edc6110c5d47663d188311079475e125828aa3ab174c30151d3849618ac0e9826c8c1b15e435e460b8c1615e430651d18b0a162c32151cf8af215ec32151cd84d60cfc0df82a50591472e3a6883ea39302a430d91c2a38f210c41b51b7869a46da8e2c1bb037a0cfa8e1c24b04e147063c888330f9146fe1508beaa37b10bc28851bb8dc20d9c3168706a33f1b748cf51b980da025400780d4a36f1b7428f86630de10bc61b782f0a34f1b7428f866306de469a8dad1a1073946ce3df877190761dc23cdc35f0496073c8d8844904d91cee39d879b049146c60e791af86be09aa3d0c83b0f4146b61d883b30a2146ae082865d095946a615691a4a34f0e748d086f0a34b092c1af833ea34705b428f817ea34320e43df42f1854e0bc28cfc51f0de11f162dd83cc8c971e14324c8330f21036e32485830c95036606c801701b51d3e3a787c4901f1cec4078576909720a4425519d87260e14398519b890212b28ccc1d5047d20e641d8838a32f01b406a51958f7a464e4228778a32321343c0c80b0f01210e4228842a31f02a4138518d86be09b28c5c843108a1ef28c4c5370a762c723a6c74d0ee9461e29b855ca30b05b428c834702fd460e0b7853b06e6063a8c0c42d08a1) (ReplayFast.packedGroup 6 0x12ec260869d0a2210b42ca43e1a5e20ebc86a800907d60f829bdc3eb07c918267ad800921aa18242d8840521851826978937b21aa175400483eb047618229bed2f100120fac91990d4a6f7435497885d5075e00241f5807f07c94c7e29c9258903f20d440f52f1a5e24c7c86a53798b624dde11b8606a6eb09842d1860ea68b007c06e52f1a196002485b92f121520fec7ad93450426173c03584b726a74b7c97e52f1801243541fd83ef1eb64bc486147b3908a1ecc18f47578ed620943ab400980124d4c03c8ff900e603947ad43e18baa0f8299fc5d5267d4d4e004935321a94dce07b9371892a00f40875369892e138a172c35f05c94ca60d8821526514d9632886baa6a7432c9b2807100de015c85485cf216e41b41d39352a6c312dc9b044678b96119c1eb5365a196015c9b2807b00ea05240a8814f21524c7c85b8f5b1ff2174c360865121b61b340b190db0b9e42dc81e82e3005e0b0c57b80c725414d967ad90b72196015c83684b726c24d948545361874e4d829b2d3651eb54d9e81e90b721b60b8c161849916dd4d8610c85cf26c249329b2c077260d4936176932a801343540048f5b26de00247ad90d502ce4932997d0c3207a125485b90db05c612bc3f5524da1964cbc20e90c3012642dc8368069096e49349b286c726d14d9685b90cb265e024c836924d096e01a420e90c3074e4d9497e524d85d20bb492653658f96165c9ae532fa68a42dc034932f012a004c0238043218640f49b886c726ca42a425b85d7040a0ba49b35371a65e0254021903d008e430c0098069074e12dc9b890a90b9e084c96f53718bae081430482e90b2e1f2a997c069265d4dbe1d785d508320f929b6c1b923e9493685484b383724932257c4af09ee12ca9b5c35904d54da697e936781ee125409e84e30edb1db43dd87f4a6cb42dc17685cf00d20e9c25b83d90fb220943b5813d01ee4bf29b1c3ad07994d8640883d8a6bf15ec323535d8ba618129a9c2ed096e0f643ed88010f2e084c995535186660a22997c3a7041208dc85481b10b9e0bb499781eca68b059c8365343864a0a22997c7990f761f74985c4b707b14c0e2be86baa5e3175c11b841d26891f2e01e849501ee0ef409e83d58f9204de41987668013435485b822b26a20024985906c801300241ea932f00b6021c3aa8759106a20043e587970ade04dc854456f8ade15ac2b6c2ed03d904de0728ff907aa4cbc2ea83af0012165c2b68e7d1cf206e409b90c30b46169c86b90db0ca21654978903d092a0ee2978c0e51ff201240c1862525a10f5698f9343216e002486580e51ff203ac7d8809d00be165c2b580830ba60f5485481b926a6081430482fb084641b41d6804d096e4c0c014818b01ea4bc29adc2ed26694d663e58495106a1fbc2734009a63e00229a8c0eb1f61183e307861ea68f03dc09e4009a6860022997c5d5075e4cba99cc19301a94c5e2c385890051204698b87da840f064c958400980121d8c10390cb10224d1a986c755010d204610390cb00121d8c0758fb101ca3fe473e8e79026e2044861420780121d8c103930c8ec703ac7d88033089e430a103d0b70372017c1e780eb1f6203947fc80090b5a174c0418e7d1cf2021c3aa875b106a1eec3e587dd0c7a4ce48618205040e1d8c9a85357889a10ec288533f8b624cfa004d35721960ebc2e98009265f00cc997535589761442004d357219600249a3d0a900ba020c11d9347010e4d54861535780124c3685483d5216d209e39f851087ab03ac7d880e51ff20f542e7805d104e09dc95043d580060f54986906c87ab173c02e82ed096e04f4978876b104a0f52413c09d01ad0026004882721954d563aa88350f9618f2413ce7d1cf203940758ff91f6204dc8618033102318f43e588350eaa021c02d864f87d241b231ec033077504de2d8841126a100260dc90d70ba60e9c02f93550406081417482fb20da00240438003096e04f43b588250fb20f642e580e521b20a147fc400984ee017c1d385d30eaa1d6c3a988350f7620cc40887dd104e1d9c07280eb1ff23ec414290d90c1e172c31e83d90e1212d495886bb0316193c09b80090aed4d5607280eb1ff24d4c7d85351813a06e41d6804d079a00a4226843b090a4d429a9c05f079e174c04193532186108c0198603010e16bc3aa90db106a1f2c9795353813a42dc1e785d30b62180c3b180d6a6a314440cb80d4a69f175c302534d8d36165217ac2f505f20cfa9a5c4110c0d4d260dc8204a68f175420893458b6218229a1c22b216d4d06001813ca67f1044301533d874a00cc1de533b8c22191a99cc5d7074e16b417d906d096e0f642e590d90c224a1c0f78646a66f194437b868ea66b131483653338ee21dea998c253067d4cbe861841107c94a7694e87ca830b0614096532d80664bca995c1b10b9e07b2994c27903d54c9e13b80dca64b1f6c98b81eaa6470a1486c532180a205aa98fc6d521b94bd697a8798a5cb0bb436582c324e64b9298ec5c905da1b3c972929726254c6e4198753010d4c668fb87d6a62f20043cb53158a021142988c5d90e264c4495a53138b3217ba988c58b0c994c3e2f7928310294c36017816320794c2613d81eaa5e70e942d3849307791d8e0f981f103de082421184270c023d6c1f584112612436486585cb00be0e9c3b183d90faa)) (q (ReplayFast.packedGroup 6 0x4b5603182790b9207aa969c59d0bd94ace2048ffaa5534814950c81124a94a6e32886d8a4bb497490252998b361b2c2f95297a4b2173c13c925ca4f3474435d526fa39e49f2936d1d10ead49ae2e892209fff4d8c2dd8ffea4cf0ba4362525f88c2117c7fe525d8fba20cc0f5524d845a084c855521f8bba080a860c3ff07ea43028eec7650015211620483f521990f9e2f183e6907717541f348358a324972418c5d9260920be2f092b290530174950482587fa4bb208bc1b7022d0f362e483cc90271664412476b8b921daa3acc5cb0eb1202e03593609013086c98e480180ba4ca22b7c0670add1ffe1d692fe8ffb01ac92644a3835e128a3fdc6e124dd05fe0b6817e832305bc0c846f58dba1bd20e3c1af038d07160d781c4839706bc0e5418182da06020bdc16d02f505f60b6817c876f0e941db43b9874a0ee21dfc3a5077d0bc617f82f0831f05bc0c7418d82de06320f4c1b103d10f661d383d883d706c40f5470d8dbe1c32387c6df0e1d1c2e36f870a8ff31b748ee46f18dba1bc2379c6dd0de51c4636f87108f8f100c90f43998da20e623c1c7c70f051dde3e387768f6b202c3da47bb901620223adc7bb0eb51d1640087448fe720043f947db90021f6a3b0c8290ec11e8e41887a28f3b20ec3ce474190761d023dbc8450f6d092641782488ebb20d43ae4577902615da279c7ff09e51fde3fd84f28f6f1fdc27947b58ffa13ca3cec7f909e50c7e3db831e8e831ed418f42498f3a0922005c74100151d163a2800aa4b3173c035846107ad119e0328466a4ab01ac995524b875e4b9a173c3af05cd486e0db92d2839316940e4520580d64aa28fac17324d91c163708704a377151493351a9844e49e28cfc6e324bd43762eb9254a1af01dc925410382ea040a38cc6e30e31080e0dc8202840306e4100418982e206220f1c1b703c507860db81e083bf06dc0ef41ff837207fa30cc6e70c311c0e37087028e031b8438046ff8dc21bfa1f3c3af07cd0ae60de82b8891b0ecc246419982e60662383c6e10e0d432e1aa919e9eb701ec7ad407d8bbe01f2861c6e324d542de03f9204a0db14b48dd4ff9a14e43042e482748f3301940358ff087a7171c1d3930f07a5002607e8167001113160a1802884eb100c90d42058e6e19f439a41ed8b9206c486b81ec801303f4004807120da081403490cb0bc648ac836820500d2432c07e841321860fac00480611ff2178c85b80710372024c8fa93230405081607e800900e208143cc85e3098909be137832504e942a6209922aa07b4bcc8f284e6975f019c0d8934725ba4b8a40ec403175d002607e906d2152019c10280090b9242dc3cc821b07d64d4c1d790dd01f91e668368205075e03f400490b70d9e40f485481b10b92086c17692e30f321eec3fa881d24ee17bc861859708264a2c24784e321bb12d4973503da07a03f48d48204a1b301cc915503da16e081407e80930826430c86e91f521b240f48618009216e08b407e86d102d212bc9b351f5801208b436780fd0b8a486c97e503d801242dc367906d040a06e48fa82e92186167486e83a501fa05a481e932f0f96194425a8756a43f00f45d743cd842e0f3290ec5db245546a6039921ca1b70e2c8d447758eea0c7c40587b690671eec3cc4825845a17b22b6c21b0ad9081607e816904091f5621784568ed7085c0d8925304f64a623abc5d90ead0f360d8827b2535081681e80092196171c85b82052152086c92c921e840b432c00490b70d9e0fe481e85c7074e03f40dc807124b241b425b83d90faa1f642f08833104a1fb43b584e3268e123c24b849505d2436c86182050b760eb40238093079949660b380fca43f41b425b92dea43700f493b91e1175d481e10d92e4a1af4a5c2f74f5b83720bec90d4e7b8e7a1f5a3b6c76d02792ebe1d2859d25f51ec60198086894b0e9c985449f894a127a3c8c1b104fe07aa1dec3a507791d9e0d881ec8adb06c42e4856c8ec70d8c19f47598362119c13f93248eaf1c4c35d464f80f606e417d921e873316d499b40fd9eb6193c25a9207219600242f290b704864cd425a920721960024206822f00b603f485481b10b924d6c98e81ed21ae1e443b1931a81fb016c25a920721960024206822f037247d41748757207a0e6404380fd0066430a1ccc2e900b6002436784b5081a08bc73d875b0eb21d4c3dd880110661fd440e87b10ece138c2729253062a04fc28a83990a76496435586b7175d1d5e02d8fb10eae4d1a903c009081a0e9c2e3805f25e20f627d8c02f010d193e96a80091eb6179485b93070852193c1d78fb1215201fc9034fb180121034117931d21ae03ac2278fb0a60f3d6c96a83af0bbe0f9c03c9306a5ab3d6c86580090bca109c206822f216e090c3678b91171612dc8368163207a00bc976859b25aa436a984c1b1261139f603c920c9cf316742e285ec904f18443898642889b01fc90440fd80a20eb40dc8e7d1cf203940758ff91f6201dc04e8029089a10ec07e8826a5e300241fe85c7045e1f6c3ea88011066206c3a980870ec6435c2cc85eca1ab13049aa46098baa13161d7937a80fb0ebc03e84c507cd0f9603392de87c3149c2564009a5e243542ea800907d60ebc1f0807307c90f869be801b001a18247ad90d525e217541d7800907d639f473c8405218616c41e6852707c2) (q (ReplayFast.packedGroup 6 0x494256540d83ca0bba8ecc34f23b21bc2a05c4850205502613594078b720782a02c3550a3e186c3795403839e4ffca00c6f704d94ffe0e782dea7fb120426353fba56e0bba9fcc65d05c14fde03b802898ef19843318c76a567176495953f587021c3c9f9d19103214fc62ef92e0a7df02a40df826aa7db02a430d8270a7d718ec38851d9a3b20b2a9f4c7110fc611aa9f3c33304d94f9624084a8a7c70cb413653e1815209ba9efc51b0cc21bc29eec66121954f6e8e386f0a7b31ed442653d7870a0a3a9eac37b0e1d4f4e8e79304a7a3177c86c53cf83de0a229e6c74b08d103360668b60a7971d843bf529380ba0fec2e7808725260f629c5c5ab2715479e24a803d23ce0ef29e4c5b3278f01140ef53c5843e4e2a97ec41925f94d2e2d8934aa7874e6416087f0a78300fc9cc91ed25e5061e024812d02e2061c28853bf8b9e07aa3b1c6950d1e0ab43b153bd81f60ae29a2c075268a05829ddc079243920760178fb1253a20727d2c4991f4920ee25a82e910754ee694184a49f2701dc7c953b78096077a0e2c2bf03894e962df93a4a76b1e1c0e553b38caa0ae20c2c04903094ec62df805326a54ebe10190db26914eb602785bd05b607829d5c59f27154ea63df839ca74f162c2bd8694a6df167c2e2936f27154e960299362a3c347841dd5209a412072a9d1c265067d4ce603a9338a5db01449765355846a4d52984c5cd26114e860c192d0a73f12d4906523f80fe48fa9ccc2c127314e762d786d70c054e6e2d583baa72717549c953998b52072a9cbc12505c14e5621686188fe31fc41895209a412043a9c9c41505cd4e4603d9354a71f178c10143ed87da43029c6d1e10bd94e2e01b825d25014e2601e82bf03954e1e3d783168ecf019c1768766a70b01149c1c5bd03c14e0601f83f1039648ec96b537f86be470a9bec12523354dee0a38102a6f308e4022807126a94dbe91b88170bd94d9e01f85ab26c20afc3e9874703954d8624a83bca6b712dc1fa83d8a6b316ac94091ed07794d562eb85b326a74d2410181e121b6077a99bc5bf03c14cd61968270a65f011c20d8094a65716fc0ef526d80e64dba3a1c4a5096e1d0c3ec4e7b81ee026401a83a71cf6129292ec03d074a03dc8ee9372a43f01cc91952098eca1e2a7fec047083a02527fbc56708f5116e2e4821d03d5115622a84f908b53f9e389926c9fbb173c035827b08be49727c9c285243d1f2e362879989161964081409b8f3201c47c9809b24123fda04dcf930f32026c1f580930f963ff42e581671fce01a425b84a50fb24b6c03881691fba4d1c1748ff58bc24d223e5c093074e01c41f585dd26920ba40b481671fba3f9c03484b7268e4b6c3ec84a50ad6171c3e58ffb083a3fd2252c06909494ca63378594a0cf12dc8335325855a0b72991c5e104054c760c182e2a637094c2ca52d3820600a27f9d1e10bd11e667c981671fce3fc404d92d31fee173c3cc83eb096e0f643ee88331fe64c4e10987fca4f3176493c52d387d610642098ffb1fea172410b92d3102e47dc3e381691fb94c3e8e79286a6171744832c5ad0c09139e25b90648773139c8f283b8a5df16bc2e986d30c094b961c7833ea5bf48bc3ec52b3a3a21b12954c5250dfd4a5e2ed920c8adb019c2b6525f8f6e1dba92cd3590f8d493629084aaa183018c94b47578ca21b443ab50698a4611427ffc59d0d9e07b27fcc11902053ebe2cd86cb0bdd3e962d383bc90771d9c40883d88ab309e40f5409ba49620ec04d804102ce15647c98fe71fee12dc03481691fba38147f98ff105da173c9a392ef07b11566925883b013601040b3855900e23e4c7f38ffb1fee171c25b806907b24a0c40a80951fe6082468fc6cf0be11566925883b0136059c0b485591fce3f747f98ffb1fe24c3c7fb4809896e0f922acc0091012419c2ac90b490133e9468f8461219a40ec853821b1011347e68f8faf096e429a7d7c06105da3ebc10d90cd207e496425b87d925b64d1a7d7c2ed2552433481d88098d9e202496f8ff89f4b41ac816906f20ca1b3c10d85c924b209d49419069102a113c9899070907700247c9930b00e620ec9594f9381d20022702c23700e20252700c5d30da64d924c1c1b90bba4d2401485f38566040a175d24d2172085c852409b8136059c00482eb0be63fd47f3924b1fee12dc0b48fdd092a349c29388458956141c229455988c212dc68f42eba18201cc41d92e48137059c2f98fe71f262114004809b1ff64bf47fb84b702d23f747f98d1f24be17449bc8ff10273173c10983e481373f9c7008e05008e492c7fb83a700d212dc2e3898307b21f5c3ec92db245e3e942ac855b02d23f747f980f7006a4d1c36781390e7a0bac271809b032212443c184f29f4b139426f86c9091e3ffa2f9d24b108a059c0048fa508c23eba2f8c5f30ad617c27d2cd1f1f5e038c25b8fa4a61f086c17684b7175d4bb625387c49a6734cc09a8cb8908b002442292ed25fa4c2e1fa8ff6a5fb01cc41d52eda5fa01cc976530782d212b2982c5d10c0d4bfe2e98606a5fb211441d92eca5f71b0435d838d25e3154c0cc52ed80120fd47d7c0e31f5d211600492ed00e62112053c42f014d39d673a8e770a214bb600483e310894b9e2d68606a5cb10241ff90c4a5c74b4c2ce803d102e47dc1de52df889e433a96ec5c707ad) (ReplayFast.packedGroup 6 0x141419783350a1605cc0b38e2905fa131c47a8865112a25044c280ad026a37526ebcdd711da52a42208a2b041203846f08e171bd6529a70bd1df1c0537ae01f85ab29624e2a6f0cdd701c223b4a54844123be383420183ef1c2e48d47084dd791da0374a548441145637846eb8deb1bc208240b48ddd26ce374a6f5c40307de37ac91a8de49c5338d42018e289c6b3b241fc8ed09c530fbc7744b5181c23842515d48706720c9c51581b7037209aca4088c116a209748ef81b91bb60cbc0ae8dd104f2230a5a8c17110aa06dc0568dd6945739b4193833901ba52dc022826b296628ac021802b16a2374c71a8dc508061e343e8939a96a3142c27e8043095601145a88e71080612540478b8896a30c9c0b8833516a2288408582dd169128ae0218045010605c427e850b2916375c71484ab092a2d440568a2a9cdb0374a5b8045296608b41118e6ca96f52cc06e817502ee00a4471822d075e141427e850b02d2059c2558e31098e39447578eb3092a52d625b89bca967521c6f591df01c2385aa43d4a901ba23b419c8327065e16b420f86070ba2175c98b828b008a521c135948916c20ce4197828b053e2ecaa58d1ed077551e602294789ce339c46f054af82ea05dc1d68047005152b638d8702a95352a48ef94ad01d23742a56c0ef295151fe19c832f28fd39c612e8e70a95706dc0228028a95337a407091df1c29529e8ef8e0ca94b08ec30354a3837208eaa50c40508163b32a49c569074606b2a41c15302d551fe1459486805b00b40198de081bb05dc0b9947f01b9484e909862ea8e708841158e6c81bb03746c98339065e520ca439492a453192c0f540dd91da184406e922928e6364c070948f1b2d037606e8deb01d636e2a4fc22b1d7551fe06a949ea4531744a3f4d99880a0fec76440dd91da366406e922908820fac90e840d1b620fc46d652299b3210342048db481bb36642068d9907d6364c0708d9701ba0fe46d840dd86720cbc0bb817301ba48a4173549f81ca03ac6e853ab8bb2209a6e2c22327553666476833902ea0c9c0bb8d9928e6364c6d685b7248609ac6d0822327564dbc91b8dc1102e1844a4f86c91b8a372c37b862ea93f05dc0ba92431b42088c2f84d9991da36643678da911da3664367949e9be7017c1ec4d999be63664a4fc0eb1bb937ce6d48d998b3a05d40b8822d1be617bc13a881723ee48dca398d931b3200e49c583bd25e636842478dc5009e527616d812c9be7170c2e28df328e652726f9cdf31b8152764138dcaa93718449515499875a0ebc2125497896e261a4c2c17502ee26144c38028a59305d40bb85912591525602f8225010d524610c8086a62f05d40bb9316a64f477c70d52d584563afa400c17702e6173c400932691db23b428784fd25aa23b4a39949123be524e0708d96a923143c27e92d51b2551ce0759472a91f05dc0b9947d850a0372411d47d1045523610f8da8a917522c02980471b41522e6d680451ce1520e8ef828ea5ab011c22c4df381d637ca476c8ed02ee05d427e850f24861162476d2d5064e0ce4138850f02ea0cbc27e817708b20eb401481b90516521ca4488ed2916520c6f7548b84ba09847415489a91209f413c8ea6a913143c28284fd0a16381c13d8e1ca90f05dc0b980dca907376c6e88dd704f2097c476547982ea05dca4352d5a5aa51e40ba81772906097c1308dd7036e00a48ef858d0b0e49fe19c832f24fd521e0ef81b70afe00a2a41d48309fa143c22c548586e60e72a41c327067209c40ba8177075a240c0145481a902088c10b8e68a90339fc1058ea0a8ff0ce4197864728eb477c14452d582ea05dc6f792d5005206dc741825d064e0ce41388902a5ab0c9c19c827128f23a946f7817702e60eb41d78ed51dda00e42e7806b25aa3a0c12e85ab04164a04a3f8784a5ab15fc0ef92d51e1608e4a3a547f8c92156499352d584123a941d78eed075a3b5401c83f10b3a4b54a3ec7d107754b5603585cf02ee05cc3cb92d5264f07ac9938e1aa8f7179412054798a1e05d427e8177037200a4a3bc3ad08b151d60758dbc91db05d40bb88ed11d600a2a39c17702e6039406a8dd08ff714a41b187faa8e3178c03f93b0a8df04940b5546d87660ebc26347c18f521f0230bc6e70c2e14420aec1bb03720a220abc15702ba00a2a35c5390dbe05b428c879ca8d312042555467875a0ec422854658cee1a242ca54638b0a15e434a54618852108c2ea920ca8bf1464a28542d86f650b2a2ec4730a6e516e28c945128b347cc2ae545783124bb422a54558b764bb49b1945381720622a28c351015a0602a27c3690e0550ae298942aa89b0474171544b8b7a078a65cc1f104750a460fa823a851b0a44196828c98fb32e463e830718c932e618682ff1971512608f84aaa88f152c390944587261c62a21c6630cca34b2a20c5e1040150fe28b87f8a87b1224081543b86ba47e2a1cc07703fd50de1c085470e214fe608293f8a5731b7c15392b90e1d50d632c93bca4470304911543383de0a2aa18c2a706060b22a17c5bd0b721c1aa16c5390e1d50ae1b491f8a3b319a48ec54298e4e509e33f8702a84b07e4965542386ea508629f870ea83f0dd4387541d90824f72a0dc34f0cd21bc2a0cc24b07260a3aa0bc2ad05c150562db9362a82712b4a08c50708ad4ade95b870ea81f)))) (q (q (ReplayFast.packedGroup 6 0x38146938e909bbb38c472881750a0a13f42858177083a10642558eaf098e3acc4dcc495096e26f44dc808b0051349e7288067036238c4282850b012a01b40398e09098e3acc25b85cf1a4e11042278eb71bba0fd473d4d279c6213f428584ab1d5e12541f78d26930b26146dec00d0082037261bc061268d261661b8ebb041226141098ea0986f08244c2822d042e3a424c2c17502ee06e403894af005203741d7844908420252476c26928f1207674e82171df520062ec8646830f37bc77f8c3710023a0c0c38dbd083e3c2c40e82271d7d207661b8def1dfe061c6de84171dda107c7858ee91daa200474185ab07d620748fb8817243a4b5a40ecc371bde3bfc0c38dbd082e3bb420f8f0b1dd23b544008e830b5600fc1f5817502e20ef49b0848f1c7e010c09682bb1d7e1b3c9c04187830e3bb402f8ee91daa2004741803f186e0fac282850b103a397426388ed0442021a476cc370106061c77484251dda3b544008e830b5600fc1f5832709fa1d543a991f725064cb41de84a51e36123c2e585af0ca21b4c7008f170d1e1c4c8fc481da5aa061c776805f1dd23b544008e830b5600fc61b83eb02c638fc9b0929d1f61061e7748ed510023a0c01f8c3707d637bc77f84151e1608a44768087103a38fc4008e831bde3bfc61b84151e1608a47748ed50b5600fc1f5833d0a1e05d40b885050a161d548fb9237077a072c24782bb025a061c73648ed903a38fc1d7805700ba3a948ee804911d920764008e831bde3bfc61b84151e1608a47748ed507d6207402b8059264d2006400800d009623b2400cee91daa30dc1f58def1dfe385c785841f082a36f4776803300be386c4c293ad041208d44008086930b37bc77f8c371c2e3c2c20f8dbd082a3bb402f8ee91daa00cc1f58e3f1ce2082411a8fb110033a943a989850c922002738ce171e16386c36985b326b9386e70b8f0b186e37bc77f84151dda107c6de83eb1dd23b5478d932d0fa61d6c3e7922f0926017c0198ebf0d9a524404384e31d4a082425b8e709c2f06dc7748ed5186e37bc77f81750a0a13f428581771c2e36f420b8eed1c363c6c25484932716022c0b280291cba51b4a5a538b9bde3bfc61b8e171b7a386c78d86c91dd23b5420b8eed0b8e16740db83eb02ea0c9c19a81771c7e00f49b082750f92082494184a51cba01bc014857f05c2078270dcc371bde3bfc70b8dbd082e3bb42e38ee91daa16741f58ebf0d9e386c71f827523ce082410d84b71d4a39c67ad8e5c9c37024c9d64e179dd23b542ce85e5036e30dc1f5817502e205dc0198e1b1dda0ebc8ee80291c2e015c40e8e3f010e1d548fb83bd265a123ca4e8f1a9c3708bc2e38ee91daa167402f8ee91daa00cc61b83eb02e6039470d91df00ee0eec06c8ea50f9209dc7385229894e527290ec6cf1d7d48262d482c5241130de61b8ed51dd337bc77f8443027139c632481ea986f39c461b80711b7a01dc9c54c379ce230dc6de80331dd23a946de89851dd93ba661b8dbd1ce201e49c54985842a261472e8075271530de7528ee91ce20ce4282832f0a1601b4039806f1c360a247768e5d098e09e425b8c369dd33ba42028dbc9dd339c403983ef1dd939c647692291e1637bc77f84431daa16747388eed243a3c5c774802b0082012c6de8e83080e08a41dd8def1dfe110c76a91f7102e39e2774d2291e1637bc77f8e711dda487478b85c5075e110c76a859d02ea05c40bb9317017e477401482e704ae3a940db8e1b1d06018c13f803f04223ba2738d2291e1637bc77f84431daa0fc41e78339064e05c4282850b02ee4e3c6de8041017e059c1368e5d098e525c7385229a45236f49c7d1df2717039470d5229a45223b499dc041012948a619c832702e205dc11c80dd04da010405f51dd82ea05dc0dc807f00513ba691492809bdf47747748def08de0ce4193929384da143c0b884fd02ee02fc0268450a3bb11bc287817509fa05dc8ee929301d2386a949c06d01e236f28eed24308a13ba677480ed1b793ba60718e1b015201b44764e7182ea05dca554e6d801a23b271ac07901a9389e2a381909c2f3a9410e8f0a9bff3c049848e9c9bd7147c1aa86f29bd346541ce4de580fe4e3a6e8c51f0de5364e6e88d9301be038c6da4d939b26039c6f44dd19b2e37440768e149bc305c40b981ac9bb708541178ea09baf1ddc42086f29bab0e5c0d64827904e496a6e9c27b18552d6617e821305da2d625a8d1dd021d23d62ed933a827304e447a80e101ca364a47ac13901ba23d46c98dd100f201dc03a8de51bb637546ee880b87f6202a4c2c4b7252523d609c80eb1b2e03ac09c80dd00f236c403b80750a0a142c26380eb0272367425b8da50b9e03bc6da80dd00ae0ce41938171065e0cd46d482fd05da4c4c5338797015a1f6c5e683d904e20fbc2208dac82730374037807100e601b447a8985096e05a45a880e11c12381c09c8dfc96a337746ed81391ba528ae2e783e4930b2d446f248f59baa03846ff40dda952037447a88ed0882024c51548f591da0374a54844114560c9c19c88f504d6074498b81d3036e4b243128595075e08e411981cf02e2141419783350a1605cc0b38169241e38a417e84c71302219444a89291282261408581351c4d23d647680dd29521104515817502ee375c0db8045046608e401483af02e2) (q (ReplayFast.packedGroup 6 0x477603593bea38301b48ef50c18a36506a7ffc5d526953e96202932c9c6300f47d24e078b7238c2169c2d31c0d3c6e1d791dc9e2f014c9954f0b8a62513a780c23927910f9e03f83e69dff014c90d4ef18dc205c41b487070c4e188428884870b293bb64218ed98a8e3b62774c3930c8207cc8eb4ee5855a4b0a76cc3810e1d3b561aa851f0ee220e40bf93f921953b461b181250d160b82764c1ef25953afe29794549d771474a284eb78a8e210c3874eb382523abe34284ac9d4f0abc73f4b51813200d45a84ea5a4ae1c3a750c38b279d3a7627a84ff1d331a14a074e95a4c61572748c14b071a0bf2743c67f0e013a0e1998323039e09b273fc28b051e02749fb4e7b86be4f9c16f4e7186924f7a736c51f030139a631687049cbb19cc2ca4e518d424d32726cc39053633ba71fc39525e138c6025826903c5112e21c844b0a2138b62da949a9c5300cc412c59d0b8e021c41287550ea647dc94183bd099a37ca70ec54510960632708c0310b3e2092706c497058a043a703c0fb2765116e02e845a9c07167499686c91fe537f620b933a9bb7107490f4dc18bae4dda6dec21b1ffd369625288110ecd367603885e1276123d60ba817711e9365e2ed864291db0b140e54827801a48aa1e6c64303db1a8c9f8418785da07b202cc67d0e0500b601683cd00b236d40c380e91b2d061e09c8187089200b41e691df00f236c403a8d9d00ee36942e7805711da061c6da83f51fba4d6c6e087dd106617649df82771bb6372a1f6c3ed1dca0ffc76443ed87de0fd476643cd9c0603740b992b11c0603746de8187104e0fb41f5844f02ee05c405f8257089223b46fe84670799380e04583ed827236f40c381710a0a142c0bb8449017e209c22782571c064c5c02b807300e201b403784c70136381c71485d107d9381e0bb8171017e095c47684671c0d380e0c38dbd089e209c2248e0d1c22025470183af23ba08f2701c18702ee05c405f8257104e23b47148e031cfe3b44233c5ab08cd38466de818702ee05c405f862504ae112402b807300e201b493f83ec9c1b061c6de844902ee05c405f862b0c061b5419381710a0a0cbc27e81732925382636a86029c0f3b247668e9521823832701c17102ee02fc12b8e030b3a119c8ef83cc9c07477c6fe4467807e119a3acc06b0eb137fe2e7806b0c924ab40f543ed91da0fb40c3817102ee02fc1348dfe87db143c28284fd0a163a9c76c8f011de20fb470e4dff879a37f407e87850c924c246ff80e91c0d37f676680e91c190f3600480e91c0503f601f85ab250100b609c802d030e113c72894a0805b00b402cce51027100b6016805901e23b9202cc13900b238b46fe405980f237f2016c139030e0164016803101fa061c1e6882782e205dc13480be805b1104224802c80b3061c09c844900b204e44138dfd02e637be03b92b0904f0ce41978173051603646fe40598272061c02c85ad0c22209c317844904d203f40c384490ba2184432382771bde0a146fec0f11cb937be0c3844900be23b40788e9d1bde4efc8e0939a81fb020c07880fc904f061c09c83cd02e205dc31680be894700749554467877647b494043cd801a0374025804d005623b425188271c7e38c4708805f1c1237f41e680871c9a1d4c94184669bfb003406e80491bf938260728e089c9b38ec975878c9c2303947084e3f801a03740268d98904f016471f85d7001a03740c385ad0c22209a71fce4d001a03740c380590b5a38fc006947f01ca381a726c4a3001a0374026805911da061c0f2805d1b323934a3f94891cd21d4c324930903d6173c7784e698056021a726c00d01ba16b471fc6110ba2209e30486110026005419384fd104d182605d862e8947016400692350946003406e804b0092013447680f10c1138ee2d593888c133b3471d800926ce3ada251c00d0c12016602c840d094523d60db804b0051016602c84a38272061c07884491df5016609c80f100b2128a1e6c0e51c19016607880590272061c1e68079089239721e6ce4d00b20f340c38339065e51d447a43cd9c9a16748ef80e51c0e38fc02e83cc9c9b03c402c83af027247740258e6900fe020c19c832f23be3932734c07f291e394472ec0e51c29394622481869bfb03946fe4e4d851e39261218de49c7f143c28284fd0a16477c70e4e2d82e64ac202cc1391c5a016401980f1094737bc0c34059810623b40c3817102ee01640788449017e38fc12b82690fa6128c07e4e3f9bba37ba02cc18711da003402c91f71bba03c46f74059a61a05dc0b9805f00ba016474c947d1c21128e3a384a29c5b04e40c380f11c5a11247804e31801a477a716c1871bde23b470dc0331c2f39e4700c59d23c137be224844f1d9937762ce83ba9bb71844389864488cf380c2338e869b43482c37948ed91da061a693c22f293d23b610488ed02722616025898491db23b4a39948d1b4126e66ed8db91b4a086c6d449858b7209a40ef48ed82ce05a44c28dbd041214142858d271bde107420c84c7137238046ee80710412037410f88ed1c91380603882090a1e141427e850b01ba087c4768e749bbb05dc0ba8071037200a425b89d29373141428584c71bba084c28584fd095605d40bb8e2d1d3226e474a4def841236f46938e05042616b4104821f1cd2077c13481389bbb084c7264d279bba) (ReplayFast.packedGroup 6 0x1fa60e7835f074654fc12185d72432073c1af87e924fe0b74ab486d7024a48023f4c2b11d0616b431284a28ddb1fa437655779b5608b46dd55758c0a55a61af9568aa930d7c1d195712a67073c11d9533047953f60e7835f06aa53f493f82dd0cba041486591cb234553f628f835506663a0c8d8861b29f954cea9981cf06be0224049816905ba0b8c0de8333055e1b5c2d791b10c06161caa45573855a0d7c36894b69527147c1aa835f0ede20dc8d18e6d15261bcc08280a905c2186c1998270a4e349c49608270aae33164ab7c299174955b60d080d8aad71dc47365533839e0d7c02180412a6554c6a988f66aad307742d782deaaab0ab4aaa502996323d2c8148231201d037e06f8fc6aaa70e042a3955283cf079c62c55678ba61af20f3c1e721e20c246c1541d86aa468c3bb941caacb123428841e783ce335aa87c5410702486c09a950eaac70dfca1055618afa1812aafc63b1a9d5576167833eaab704140b55559a1e23d9c11290b0aaaf1d347365555a9e21a7aaa9c70f1daa211aaa8c601047d4fb61aa93ecaa9f0104135554da1b653640bb8139017600a2a9dc24b0512475c06086312a76389aaa5c5d705154c8e0389322aa870a3c14485dd2a7b01c49a44ea782d20b7272ec385049646c40e78ea71cba550a753c1cf06be092c136861b005a08f48eb85fd0bee1844a9e86e5294d397612591b10082073c1af826d03e605a416e8e5d0c223a9aaa4c0b50051551e3b8817caa8b0fac2f7554384861b5c93f82e305620abc024953d1cfd5506121823d2a7f01c495e553d839e17f42fb86d70b2a184473d553ba32250daa9cd4f30d3d549e1c99526aa6f124c88e5535816e09aaa99d1b106660b729fac52b27e954c67af82111f1954b615694f12a59504e2939412a9ff0d243784d51a81e35429fbd3ff29fe18b49fb44e989d20602a97c5430e1d54b686d86e70d3d54ae3429529824a0b8a72ed4e51cba0b8a06fc0df1ee5549e320863f294d549634181d705c5548e1c5817302963a4419f82811c7d54868d6925aaa3f4ccca07551d83aa0b72a8dc1d505c554661c986410bc20a2aa7fd4ff1b09545e345934aaa2b07bc74853eb8a864faaa7fd4ff27fd13a6274870eaa270dcca074d53a326503c6a94ea786560ccc75355119db2543e8c8818eaa1b13dc2838458aa170e448fa5509824a0abca73550782ce38faa82c1671c7e06b2a81c1bd295553be1ba94eeaa03059411d5223a86e488c71354ff86be53d4a60824b06924f3c9fb8aa52362186c28f94fd815253ee37991cb1cd953e641c87710a3e39b437980a90c364dfa9f6c8390ee20d7c28f8ed51cda1bcc19993eca9ef197437890cb09d24f5453454f5823a525aa79c6e7049e0cfaa78c35f03ba1a0c16f54798a8e51e2a77ceb7106d13160a484c4a9db01b404a54eb981e4d345525497817a525aa74c16905c553960ee868305c513c6a7283d1097313c425c54e78286502aa72c47107a211a2a71c1cf047953862408698a9bf02a492254dd854a1ecaa6dc37d032153660ba82af2349535e28f8355299e05faa5dc0d1297553560ed812105c55276883909705da44baa29c12728a52f76a4e8bdca9a7031c1be938ea9a301dc06b54cfa396432a617c299185d5336039816aa8d30f04a3454cb8d1e0b82545d40f1515506e293941aa9930b8c78b84aea98f0d7c19982cf04d5531629391aca987193c95e80771c7d530614d8c58a6bf15e49af54bf86660c9419c931aa97b0ccc19282dea977033c01454b9822600a2a5bc16305c152d630086d8a9670b7c170804f03bd52c64f089e50b292a4e32e86850de2432c28d8a92a9570abc01454a9929a0c1446f54a786be46948e282b10b29528629383c126b612a2a4fd49f0edd375e1a9851f1bae4d32a4fd1930321527614f8b80a92f14bc0c453c98d6a4f22a4ac1f101a20a32a49c28b290e0a3aa48c2510525523e1c986e30d6a1abc98dd1c526360cfaa46c04b25a1522e78b8424a91301e4212548780ee4d22a40c24504e551fe6178299170151f6158833ea8f3031c0c84c438afa15e43604b199632310c0648aeaa8eb316c6a891bb166d2c6606380cb163151ce32b8594a8af01b471f545588521084039920c83ff01c40ff544f817a2a92a0dc3c108a1192e32581c6a81f03242a28190a7ff0a8460753f99002430a9fbc35f05364f3c62c81cf263d4fd60948188a7cf19042ca53cf85462e929e4c6af0b294efe1279394a7630dbc8da539b8e9e0e729c8d0cb020a1974257538f8a8206429c5c63f27294e261b280bd23854e061c6833ea6ef093c30c536f826a15040c7536187824d629adc50708a14d6609284aea69b147ca28534b878212ba996c2cf04e51a7e34f86a90b294cae08e836103114c9e0e78242a63f092c136530d8a5e515a978c6df263d38a61f88e289c1b00ec7064e03881a380a6e0c41f1b8136962e78da49b3b08cc6ce52eb80ba524296ac3fb29294b0e2d59380a55b08d49c85259880649626dec4031b79045e02881169dcb1a147724eb38a563aca476c5a911d90a460448290a5571204a24529d8a8e4fd293fc35f27fd071601d81c4a4af088c9b7521f80d24d6a90ec03f26b1156603185588e7706cc39d42498366092290dc37b28413a1e1b18e869cdb0d547364dfd80e637f28f6c03f2735))) (q (ReplayFast.packedGroup 6 0x5244014559984363d9aacbc3db084d56569ae95938b6616bc1715591a7fe342a9eac3750a860e748c593d4ab1f0a2c1468251232d563631880c10519562e2c585830d81562624095878782483aac2c4711a6d560e86186d10e7156062da862e83cf079c555557f81924a720f3c1a703cd55f60dd81b9051555ce1b093f502524eda9f9d4370702151c9f94def851e37bc145415d81aa0572ab7c2dd2a6a077aab4c06d256154062dc862ea9d718c438553318dce4cc2a6ec281259552de2408527078212a26ebc5830c5d24069a6876f23261ad6aba8d4e82b7056c0aa80288d5f555403d828883cf079c555425b855a54520f3d51b03ce0d5c12d82ad2ac23b2435795690cba52da357c385055a07bc7648357074624046eb872f0dc61c4c35786b5051652fc0eb95012a69375e1c282ad03de3b241ab83a30da21b5417081650481096e0f3956f2ae655a46c28cd7154a360ca75865d0cc21b741a9816d1bae1dbc6b3825b06ae06840928b3505c20de4a6e557586f2503aab9c1e7181d55be1ab951b070a0e8c39181e71b0a361c66b94eb06f61dbc421952f1a9d51f6372947caad336149fb8aa4aac32e9414f8c0eaaab0a3c14485dd269152b61b1867f29594906293924083ef14c40b8942b03ee184486155538cfe1c6c78554538a5e0d84a29554d8ca21834347551d89121442093c361024e5472a9dc1b7037a0b7aa99c6850a5654ca9dbd535276e0b72a9ac2dd0b7a0b829c0c2ad270154ce094919aa9670b7c2dc94b2aa37079ca01d40318b15446090951aa9fb15440cc54f9801a4b42a7bd1a1219553d62938450a99f15440af8198a8ff177c35e54398bc21af2a01c297181d4fdea67934ca7d31ddcab44b3986fa0dfc59c53e39ec23d5c1138f64a63b13d425551c18a1213ec2555029a7d6353a741c553235939768d9839c9c5b4f3c6854d538a864fa24dcc06d00e20a220a7c14f2849079e9fb81e71a150b4619982d104d907de37090c30aa61764a9041e783ce0d7c4dc81cf03ee349e125862d04d907de1af81e71372073c69383a31aa60ab493f82dd280619dc344824f02c655e40fb94b09aa7079c4dc862d039e0d7c741826d1cf60b7412786770d1205a411d82430bae128c90c4d2786be0cac19694031cd131769f183a296330d7c0ed9534958b161c2c6864293732e940f3957104960d7c1c283a30e521b8456290db005a186c13681b703ba26e40fc8d52937331744dc4ac583ce55c4125835f070a0e8c0d0871f0e521b8458c8d27056238b42ee9349003a2b14a4d826d05a241b2716cb352576030494e8d869a4f2cd466e8d869a1f0d7c0ed954e9633092c1af833f005a04e430d826d0176077468789b91632349a4dcd1d7250e26e2687cc5d00e24c5c9a44c5d849647041444c2f8e3e0e8a58cc5d72ae92a4e09795108fd3174cab086bc83cf4fdc3f481e7070a342a53ac22b045e085487641e78fd20cac1af8b19039e49fc16e865d27ee1fa40f38389065a36141af8125023a2a4c67e8a750eee146c1aa88410dea186c1364b19a7ee1fa40f3838917024fdc3f481e7071230ba0f3d3f703ce343c3f4832b1b0a0d7c58c81cf24fe0b7408e8a9314ea06b43b7877706aa0e34421884129ed2c669fb81e728fd2a4e082811d14ea08061aa91a283cf1fa41c1832d06560d7c0f38201039e46c493f826d05ba16d40e790b70c4a112422781690486108c2eb92190c0619cc25142018fd20e0c0f38387174a0804a1c81ff0bae0e7c81441e78fd20cac0f3835f039e3a9c11d4a4d8dae1cba0f3c7e9070e2c640f3956f18b9079e6c287e9070e0e0c5d28cd706da0e7c0d381e72ade2bac5268a931c4d2aae9fb8d0a945b0d7ca7a47e9a7ee1fa468548a99f1a088c7af47e995561fa46c281a11152092c1af81cf04da186c01681f1074653f48d881b9034e21b472e872f0dc64ac48d29211056238b4a9382e30b5a05a412148a98fd22aac51681f911520d7c1d181b90e5e1b8c6a9c9e52a9928b60d38a2c972f1dec0c84a2d9b0a1fa40d0835f074628b44548aab04961cbc3718b972692524c00e8071158a549c9438d279a4e36e41168da8972f178455548a986be1fa41d1872303422aac0dc8d85034e2e5c0fc88a90dce1634aa648a9855a0d7caaa88a910da554c4f74b978fd20d7c1d187231556092c9b68b97051e17749a4801d00f601c456291d10c86526c373826d0d8a05ac167931b0a1614142634b9795562dee2f094869527464c5494aab86be0e8ca99835f0fd20e8c0d08d8515561fa48eb824b0512354c00e8d8506be1cbc371863f0c822dec0b8952703ba09b413585b526392dee125828900ea55e4036801d23ae28b456292871372529a562c35f03ba18ac1364a2d958a2dec5168b9706f20d54a0794f90ef5354e397824b06be1b8c06a91df2562008c13581dd2a4d33761c0953a95570d7c1d18cdd0e46069c5554cddaae655e2555d57d1672337455583791aa62a4aabed1d70c6255f45498843286e2cd2abeca69142e0de4a9d557b86aa53e2abcc2ad05f9515e0379456aaaf02a4aab54fb86aa147ca7d556990821bd2aa4c84324351fa69fb87e91a1554fe0b3823a8fd336141af83a32a9255c40e794fd0fd20ab40fa927f05ba54fc0c18129073209baa9fc35f055a0b744368121024a044c957839904d9) (q (ReplayFast.packedGroup 6 0x240412589a70dc20cfc8e28cc9238609ac31181d119fa4ea490893e705114ea60f381730722092c370833f004e18a431191c52976488c2ca81f30bb2475a67ec391049607bc75082b32752475a664c1e70722092cb238cc924220a240f98cfd0c46190a67ec24b07220a240b986e1067e4c7c1198cfd20d9349e32c82b899fb4ecc16980ff02d53326b2381730722092c370833f054a079c0608d271cd218b4836931f24c2197436b81bf0482326c04180a901265614079875f0ee21e84a27834d2bae0b2467e82ff1991349e0f381730722092c370833f004e4714b228d26ac8f05cc1c886e1238a092c19f81ef1d420acc8eb953927532b14a5d49a792022ce427481e7134e25b49d489011672092c8e183912c8e56cead99210ac8f240459c824b04d6470c1258173072206dc0e894bb2446074cad5862523ae56b62ec8594a753240459c84e9134e56b24b6c86d125e25b44f5894d069a0dd48e482ff2751591606880cf072205cc12581d303a200a491195aaab5b27844f28b39072205cc480824b23a602ec05a964524220a248e8949b03e256b498f8029266208cc07f80fb02d5591659c8901049602ec8e9839102e652ec91195ab23ae590407f810101f62ce41c8890123ae1764b21c6c50aa205ac2638093277559061c88173266257ce2ec8642ab57092c0f982850b2a18949ca52238dca0adc19f49a78722092c0f381ef23ae18c44d39223238609ac30881b703a61a7a4d3c9a7125e25b44f5854306ea1c44b1a886ca447092c75080d1019e0e440f791d702e654e48e98ac527f6488aa9cc1d1008208ea9fdc5890b1e190a911c029056654e2013c591004e0ae2274cb391202079c1c281a12be613a452d8a17154e580c1c08cdd14d20794153830327f63b62274d5f306b257140f396410e5e13a464d47a5a326210c91144e98c5a41b48e1931f0cba02a40df95ab069a2bfc59b837b054e0c0c164879f0f4a210c3a684e8abe70e141ac962d2be63612b20d603166958fe24184acac63186c0df931e96732ce46c35029868658aa59ccc592c6258fc59c94790f022134814563fac622cd209fc61b0cba1bd209dc13f000a04eab1ec52d02e6154424086b90a2210b4932563b8cfa41b2afcd1a321960414afc5639abae472c860563586aa58d2b1bc1d1011a090ab1ac847109e4e6eae3939aac6706dc0dc823cac630684b17d4c11a1501662948058aabf557c6c3562d8e520e8a8f1c10b23c5557eaaf8c58ac570dd4b14c30d0739589e3de88432841589617f83071939588e1868cd8a807464c4218e27286e0304a015621812605aab0fd6111ca158761fd85cf1051586e1f5847aac33112c25456118a5a5842b0bc2ff19ad56bea01871092032404ac8540d864a37baa01c63105254ae61bd8303054e05bc2a38ed9253a4ae442480c1048a1ea4a06828892032404a0181a10e3e56bab0ac6510d79500ea0189012c270d74ae256118c4e19ec37f53298a5a1c1438186210c4e4ca2b07c383074558362ea8594ac1719f436c56098cfa1bfaa67c38d299d518e32894630d7924066c289011549580eb0196078f02213476c56038702151c713818f0182580609795fdac063a82afcc65d2335240660795fd2bf22cd44808cd6abf357e4b0056058516580e1998ec8abf34d343bb88410d4a57e2b00d5fd269a1dbc59a8eed1b0d571e1aa95c6abff0acc76455fd83425642afdc48509060ae212cc2590f6557e6afc95e8a42716d490955f9a36e360a35acba503421ad2af7c5b92bdd57de0fc82888d6b1ad46c255db8496470c136804b2ae316cc0f046b5aac2576c1d095710d6a0e0c12595f70dc61c8c0f38c9b154a360c1a7830f236e198c41e883f0f461d3473680a902724732afbd5712bb60e8435a83832be557d60b48428abe72a9459a95eb1b0d57c68c98e26abb71ad41c195db074557be02281e0abdb4ccc71355eb84964724423877b244557a60f38c9a863f0d5428f816d0dba1dec3c088390de6432c30d82bd04e2091418f55e78b6609baaf2d5870a0e49a2af1c777108246daaf0c6810ce22aaaaefc1bf04dd1ad635a8e2cabbb01140b546b58d6a576e1ac9560a90f175ca434c85aaea3212aecc2c52195575e1a6851d021605faaeac69b1ca20ae41e480fb095d476628f810b23b11ad635a8e2caba71dc4ae8c7bf2b9f0dbc1ce51c986aa147c3b8883923911ad66c286b519ad488e1c092228d6b55c40d08aa52ac257348c986b516694dbe1bc936eab9b0d5428f876f106e472673691c90de5572e3319138ab93174c362533780a64cdaae3c7711072468c16190caab8b0e141d151e3a3c60b2aae1c6810b294fa628f835527d239b2ae0c27104da012c9c155bd85d656f4adfc22304423dbaadec21f05d556ee2808452ab7319fc29694b2ab6f012c02482dcab6b3bb43de55b3851218449f3c1f30c852aae31f93e683cf079c55554b386c652cc38355b185c2013c16f55af966a56ac6c355ad85120a3c56292a2aa37060c9db41e7aa360e140f38363185e361c0d08b352b5755fc6a755a98046005405f55a79dda1dbaad2c5470702063aad1c3630d1614a438354f9a9f24ac2ad0c1692b39389e1c08e2682570f2c095920eab3f149c22c850709615616ac28d4eab3b55bc02282dca3db0fac8f6559b8b0a1812a48c5870bb2) (ReplayFast.packedGroup 6 0x24040aa8aff15e61b8c1c9817319b2430c31f837713ca336a1bbc1e71202055457f8af30dc60e4c0b98cd906ee0d9c6c2437782e60e4c12586e306ed336ea8a93c90646474a66cd1c506ce27a265fc9eb004e327e1b3833e95e757a455281552c72154c0b986e31faa27844808155063e2bfc579834903ce430c64f8173197e0c8ca8a819719ae469c6c14c9fa18618fc774869b193e52c265fc39304961b8c19f91d30cb22aaa64fc1d30bfa08f412182852a0d32161f08c6b8a0e25b262dd5d9234525b6293845912da115a59bc5bb0d292bfea608af3863e342a553c34d154d1d8e2dd8762955306fca404aa7a3c6575a545c0b504e529a6836862d0e261acc9df926481a7008400d80d294b7007c00c80d6942f149c37195fb2baa10b4288496d878211ea18fc15512020c7c38f86ef87122baa1bbcaff067d0c7e4808155063e06845d2835903ce2ce462d837714b62a9c5548a69142e198c153830306f21bbc8c98a8a8f3f474cad546ef869e1e7c41b82c92c621bba1bbcc5b06b2079c4b68c9f15e631ac1bb95cc92db316c1c48359167225b459b8d890606336a59bd5cd23262cdc1818cd692db361412586e3190a198c8db883f0e9a39b4054813912d93216ae69193166f2cdc66c83791aa1316e1c48aeb18531c4c0ad4aff804e092ca8c90c30c7e19648e98594863f05541c48901063e1c7c575c35907450c7e0aa890119fa0c7c552496d869e473413887a30c3620f4377431f9b0a0c7caf44377a326321218fc3550dba06840b6835916720c7c62d8aeb1852198c8db82a706f20c0c41b883d107e1ecc3d1874d048a25b218fc3550dba05b41c483590dc63f2c73691a3015204e418f8663236e20dc41e91930f462bfc1bb82a706061ecc12291cc95ff2bfc1be940f197d0c7e59b831f28e93f2e3b7877723263f2a903c61b04dd3f6632a869099fb2a9467e95e89fab53144df4fcb908246dca3a4dc58b6a116218fc37d063d33f60aa8901034236141ac8b3918b22cd46c191b7106e464ca6986b71ae932be05d826a96730e2439183a282ab05546c349a78cb6122415c496d9cda4fbc16444e986ce18b4ae0906c87730e141ac95ea82ab2e9427481550359065e0cb8c712c4a31aa0cbc1972c4a588a0cbcd0d060632ba0afc1ef071633720adc1ef0716475a0aac90112da0d9c1918b3909d205540ad82670722092c0af92111d420a240f991d10d79057e0e992070722057c0cb89a723ad065e0af81d1240e1cd40f98285046a08cc67e944f2976122c0a181970d7e5854263930107d6119c2078dc501d63dcc7c88f7b0d9a124c01c83b89b8b3f647ea8f391fb63f2c2e28e0288cf52649d4415b92022ce40aa93e702b609bc1c8846723ae49ac11e446796722404274896d06ce05549f3832302be056c13792070e6a095c0f98cfd032e064c6e2823729324cfca5d85ad0c060fac35f86bd090e05ac26380512726119a99fd4990b5a180c1f586bf0912131c9c9933f08cd526607780f11e7137160f3828512023714b1b82432976024c0b494e708f6561434992c682bf0e440f78ec923ae057c93c53e7a40e0e4412592111d42473c4d3cac527cd056e480815516720e440ad91d7239e08f411d85d10ebf024c301415b967207cc274890112da0c8c1b3873502aa056c06080a90652079c3af8cfd0176269a67ec5910d79269e14292070722092c73f8143046e07cc06880cf240e05cc12b8197134e33f430195ab07d6122c08192150d261afc263933f08ce03c47b98f911ef64f047af44678012119c8a64cfd8afa1af24d3c47b088e10dc2ff8511091656aa0adc0cf240e0e440f791d7158a07bca9c815b1d91055659c890112da0c8c1c8824b2b6607440aa8cfd16722404274896d06ce0c8cad981d102aa269ca4c8b391202481c0e8839123ae2b14a5d8cd70e6a064cb20860108f65614a4e56418326474412081690bb21b142449642a9330d9c39a82332c8208cc11a94b529321944a274155a40e0e4412581ef1d423b248eb8ac502aa52eaad9c901167213a44b689a70722092c13795b312022ce4274896d134e09bc1b38735072259148eb86110c8617dc11e56458d8e0a146e28601046e590623d958527513716121809308f6561498080091fa645848bc91730b96167c6e2923b0bd5269e1b3832304ce54544d35207872216242c786432af9269e1c8824b134e33f6908828903e647448fa86c49993409c0728f88934f02a439a8cd70182079c3af860108f656148978c9b05fe342a3afc24303ce020c049847b2b0a44bc079875f19362a94ae38d8492db240459c8cfd238618b44808b39049633f48e183912b66079c4808b3909d2269c1258cfd04d607440db8cc912da074c1c88173240d513e0e981b72b554ea67e980eb1f1133f64808cfd134e13a439b8e6899fb13a459c83911202092c4f08cfd27524c7cad9931f03ce25b40b9839113c2092c8e980bb0c4a52ec91195ab0b2a475c2e8823ca753079c4808b3909d2269c1c889e119fa25b40e993a924224f9e8e88830a75324040e881d303ce2ce427489a702e60e444f08cfd12da092c903d6452976475c91196410d2203fc07d84e90e66481c11c816aa40f0904049847b2b0a44bc883909722e645ec903905a99fb02ec664c39103de475c67e9640934f2ce41c8817309d2))))) (q (q (q (ReplayFast.packedGroup 6 0x14848cd568f8a725a362ae88032d17210ca0f5689855a4e5ab43c67f2cb1587e38d8af30c42587a1bbc72906ed5a162ea92e0a72b18849ca568387025082b14c3432c515a061a6817eaa2f0494a8b54498a565122714c05f1c5138461148e10a5ab00c496a467b86ce19ea962c6d12589539e08a94e6a717094c9c553eb86fe4faa772c3611dc923b601d88ecacff0ce4016861b064e09c2778c5311de139feabe8e7e9b43145c6d04e5d868e3972b3ec22304164402911c175244559ee16f92ed05b959e61a986f0acef145c28c8876aceb14e429d8acc9a6b59d469a84c91a5959d626784d51ac559ceb38898709922602b38c4cf09aa26f272ece5d03014dee089937a966714e429d85351665463e76a8e6d0666463a942c3732509536e06394da9e67039407080e91e6559be402855c9e4f03c40778f26acdb005c00680bea3e33bb48f855b3ab661572b35c5e30b29315662784c918a959a65e3950f17b5599e07780e901e23c9ab32c53b0ede1dc48c99663900a59860c880e90ab9597e114820f2201597612a8618971759745c484c91715597626a84cf1739596e28384f9095959661b187069d4b3a942ae56578a72507ab2ac32b06420b7aa4ac1b72929594e2988706aca30dd4978564f8a2e1464543564d86660ab4a49564b80220abc08c956ea7eb0d849fa4ff9890a3fe2b24c48502c14e060b99380aaef09a4a2648d3aaee08ac1178ebc918b234c14d88c4ac8f1d447135645868e0602a4ac1bb04d92ae6a4a82a31571590e28b85151395590630d802ca6f712249bd4a3190ca136c43a4a299452136c518563182a655e2b17c5af0b660b7ab12c5b126c54ade28b85151a052c9e95b82f296472c9c26884d716452c9e59384c916613cb679680ef1ed90b461af82d0ac47230415088d09b03360426884d71ac936066c084c91ae1585e1b194650e0d29d653a9617042e08b47b0561794ea3d941098f6eac1314b42285565855e0cdc1589564abff14bc22852bf82e21ccc95f85310a21528e0db94a2831b14ec3a8818c80ab075402a4d0985420a6c4754ceb99d6136c6844d33899e13446994969a6de25a27fcc2af1ff157ee2dc93c6a6f70abc9bd55eb9eb60a32af4c68d05bd576617182e106be077aaeac5170a32145454c54b98ee20602a40c04929712bf657e948115920c1c55e55cd82420152905c53b2415570e0398045012956ce90b818eab570bb49e15591808a53b2972c6e3055a4b929f1d5910462086c9f15591ab2256ac106822527c556ae876820f1edd564685c90ab04323d72ac2c19302d551ce2dd868e99f751cc68484d719f5495e92b8008ab0716e417154ab829a131a5adc07500ee55e255cc2a115712d1e5a38b5a97634714a55833e96b72d6c14c829716992d6e5d8829f16b555862c285790d1d54e603a806d02d5541e5a084d71651532e73883492369531629d8373292f157490b8190a92b2afc14f8ad2a8eb51d468084d519e15206188830516052bf655f8b0906122bf2a3ccad1060e2b7aa3ac4db09ae33a2a39c4d109923402a27c2e10ca24cfea9a94ca968f0a8414d82a3168d481e999936e9c5b0064006812c9ba319c4ae14af38a525822553c173267e066217bc07b098d0bbe1aa8771107239b46e880a9240d0b1e3328aa6856b1ea41774027804e4924716402783ce0b1c924815505ee0ad4371962f072605c4ac8836504960cfc013815d0cb2349c9488af328310ad616386e3071e05540b8944f2b220d94b17824b067e0ad40ad863f1d423ba417b947303a652c2a39c291256209aaa27c35b07454fbe08f8188a7cf0e241d153a98b7a1a42955c52b25551e1e0438787250140ae80786cd20554cfe07f833ea493069c0aa4af3955602f457949018a5612aa0fbc39502e21b8c1b491c503ed0bde0cd815481ff0bdc07f40df81be403a377c075249205820aac155041238b448086ef058d4a26007800d01a94846a798800a3c746b4a398510a39b0c2c1878d0c8cf718a433d8700a34f109423d475f847a1d7c11d40ff81fe349a8d1c52909513f560a295fe9f971a149cb46b586ca525a163c2c70d6a38b26a8c34d25711ad66a8831f058e069c35a4e6984223e0a6c4c37f28f13546163956099fb2e940e08c0e99b30d741c1962c86ef0d7402c42c784120b1a165c34305950b1e6c38cd906ee079c6a8837719b233f40aa81e71936335c1a195cf054e1efc3d081e719360d0c9ff824b06ca02f4a4b826b020a06fc163434586860d145df4cd999fa0ddc0aa838b03de0e5cac88cdd19b13546b0b8c9a99fb53041bb4cd983362cd265fc3490de52bfe2ef92889527091c1a587408deb0d3c37a4a178ef61e84165437786ee342a3cfc3810a8e2a4c7644377834e055218fc3671cd105560aa831f1c59055618f81ad06ee2bfc4808155063e285c0f38c290dc6092c1c98173197e33f466c873906ce0cfc6a8817304961b8c1c98367067e50648eb86590f3d35461b3906d23a619545554cfd8e36361250bc377063e1ba450b87388f830a9c1b795cf0f820bba50bc90102aa0c7c57f83770e2657a455289e50dd2079cb1c83932afa285c6b34caf83a232ba50bc7130d4a154c0b994192b06525436a80cf142e58dc90a94e700510dde18f83770359336e1b3866f0e050576010801b02b92bce0e9826a86ef) (q (ReplayFast.packedGroup 6 0x3e943e7922f01d603940788fc7201e44bc04e9393224e37fc99c90849bff12dc27141c38daa4dd489781c301de3f1a3e6c5cf254d19ae0b3908483871b549ba912f2d261b4c89c911d0b4e3da40e085d30d8e01040e191350ae242fc01f92f30f921f3c3e98649105a1d1c3e682090c0208dc90e90f104ae19ac89b8fdd2612449c033807d207919ae324861123b637fc37491270cd64eec2b98559201d1f3689c8571217e00fc97987d30e8e1f3c3b285a70f9a072c10590f11eb605a4842937320911f3689c85712d5a42fa2b8c2391309070e36a96930da644e488e85a71ed21b1c1db87cd0f9e208441696970c3e15d433682bb038642fc11c957083871b543698f69227244742d3969326ea44bc1db87cd10425a5c30f85710f924a0c2e9921d0412082c8788f5b2a7a4214355921f03855a5e12b825f1e0242fa9bac1c10ba6107cb4b8606904700e44119374ad2f5a4c36a86d31ed244741048239217e487412f825d226a11247e356938daa44742e983eb2d2d54de89383ef223953a68a683ef22c1492688e91572192422492490f6a07b428c842903d20e9492617682c10625446e33685730ecd40f601f93989ee30b048a54dfd801244b4375c2c5208d14fe039923483874bf489341c1838217f42d985fb0da61b54b08924903860b8c08286eb1bfa2e3c6778305196e513435586a5150634c429f8d3c9bfb1b5436985b30b6217f42fd81c30dd637f4a7496a5207a2e8c2658f70a07b1aac5be8f7b07f6450c03e936d21120bb487b4dfd9bfa1b4c2d981c305c61b5420284932d5537f60e185fd0b6637f47b8d52b173d37f62d981c103861bac6fe83051ee254ac6654f718daa1bac355821f2d3937f6a958cfe8dd737f436a86d30b6217ec3758d291ed354dc89c4dfd8daa17ec2d896be8dd716cca9581c38daa1b4c2d885fd0382584492481c318e62dcc3758dfd095e04141828c6d023e1aac3528a5d1932329429fc53f283e211c3b882009bfb1b4c2d886eb2d6a17ec0e18c7b0daa16b42fe911d07fe0fbc202912f224e3dcc6fe852708b11bae2fe81c316e6070463986d50bf616c464786eb2a6e323c7b48c7a8dd717ec0e18c7b0bfa2dcc0e08c730dd63da61828c6d0d56132c64c46eb8bf6070cb498c7a83871b5436985fb0b6616b42d885fd038258449248f69171e33bc18581c31a5219a489c41c3861644e4b5a848f0616446c7b886eb2d7642fc0e192f30f9e48bc81e86c72d7a5a3c26e503d895e041481e8535023e2a0ca2c9184a07b1b1c81e4f71861644d27b4c6d50da617ec2d985ad0b6217f40e08f692d365b047b886d50b6616c42fd911b0ba65a5c36a81c106020b0465886ab2d39446e88e82c121913dc62578f71060232c4355911b02d25a9288dc4af080a05a4b5c4f71ad6a446c1f784050a4e53d48928f711bfa1162b60c6d50bf616c4b4d830b2d7f174cb5f569b8b621b542fd85fd0382174c5c1969b2d822df417f96bead831b542fd85b10ba61aacb4e82c12d7f5a5c88e569d8b6216cc8649695080a4bf47af569b8bfa07045c185b10da612bc36a961124925a4c17f8b7d0d561a9408f8ba3175a28bc29f90cb238e507ab49c5b10da65a6a7b4c6d50da616c42fe81c12c2249247b48b83173e19a4b498b7d05fe5a6e88d83ef080a5a6ab49c6ab09962e8a7b4c6d50da617ec2d881c12c2249242e996932d3a33fc3348f69060232c435584cb1a0d3da61f78405224a43647b4569d8daa1b4c2d881c10bf6584492496930ba60c2cb4bc3ef080a5a5ab4dc6d30bf6174c89290d91ee15a5e7b990d9224d5a4eb498cff06164472b49c6692236132c18583011a0e1aac6584cfd99fa326a7b4cf6909263dc2924c5fd0382344c1518baa83835a5c36985ad0daa5a4c2fd8d3b0b665a6c0e0969d1afa1aac6708301194654ac0d58d6b09aa49220e0d6970da616b436a85fb2d3616cc2d885fd03815a7626781ab1b090706b498d3b010a069c62e81c11ed20ffcb4e8f6c838353a46518aaf2676304c0e080ad1f595ade29084a8ad5f43fc1f790f6ad5311ec89751f18a7647c2b4bd6a90daa5a5c26a96b6ad531b5436985fb0b6616c4b4d96972d525abca74866918f55abe36a86d30bf616cc2d8969b2d2e5aa4a748c7b035649242648d3122721aac1808cb6ad535a942498f9121ce089489c5697ad3616c42d685b30bf61b4c36a96af2d2d5a96b528f7aad2f5aa425796b5020a54ac0d381ab2492145cb4b8c7b15060d3c0bf8771100a5aec2ae85390a6a5af669e86a31a615aee23794f4ad2f0214b4b96b9ad723d7c1068f72ad7355647bd83e707de3e02b54cd29035649242678d610d561a8cb5456b783564922b5ac50709f212a2b57d69b0bfa16b42d985fb0da61b54a7481a72d5e323c62e8a9518024cec0e080ad1f6d5ace2a493fcad6313fc2b456a99a5211d428b8d6d2d52332ab57c5b10da605a4257533bacda4ceab56c2c502d24122b55c1691f215aa61bd8ea58a723a92b53c52709515a968648225223907360e683bead4700248bd82c1225d080e0388202ad430f9cb4fc6ab26d940f6249903cad3b06ac23d569b83565a6a62ec35918b95a6e36985fb0b6217f45c78ba509aa133c5cf969717455a6689a90e5058245fa98ac523262a15a2b4bc52727c95a5686983ef21915a4e1ae8700ad23) (ReplayFast.packedGroup 6 0x2bc7b4903d1f0102be36a83eb000e00ac7e3939302764c047b3402b8d8e1b5436980ed2ab2001c0e1802b229a02bc80b8279079a10fe0728f7a879b455c11c90c9058208241e6853f22850f362e7927502ce4222057d15704124e4c8a18f6904725a541608167015e0bb484441c38daa1b4c0769559000e08241f5840507de070c03e8f8122da08e42d384932d2a0c5e01f93990f1a1f441df41c38daa03b4aac800707de101410483eb062e169c24981c304723f1c7aa8f8127260bb40338f4b04f207a43c9879523ee4b6c9f884b5027a000c1df43178d8e1b5436980ed2ab2001c01583ef080a45b48bd853f1f21070e36386d501da556400383ef0412124c0e1969521260bce160831483871b1c36a86d301da5564003802b0926169c2028209038600fc1609399062a1e143c590970c9220b49c9866d1fde15cc2ac41c38daa0fac2e990d91ebd04ee072900e805708241f5846f1f8e234411c823725fa01f425a802b07fe455c864924921121eac1768067026e4d049e1402b87fe43da003d5590daa001c015813b07ea070ca74823721fd070e6ed840b247e3d9a09dd107046e48fca74402b800e556410483eb01da070436986d5005653a4023823926c604ecb51917b091e1b1c18a8167212d04ee00386d5005653a40e095590472082407686d30d8e0fd41f590d322da0b042d4813b0f0a1924a74804726c6123c3c5882d0cda15cc3b38167212504ee0e393c504be3f3c227916a8057001caac86d30daa0c5c015813b1e0e3a3420582391b9504ee36a86d3000e04ec18b802b07d601f41799559041203b40e085d30d8e0f342058009036e4e9424783150586416c97083ad03850f3609d8ddb0daa1b4c003831700560fac03e82f3075a556410480ed0382174c3638f5f036e4e94247831505863d3c97081c38d3a13040e18594862b0bb418987ab062a19242b74317a2f6102c6ed8f90805703b436a800707d601f417982ed2ab208240e086c7058216a40159363091e0c4c18ac7ad0f5620ac324911a85e7425c2058ddb1ea90aa619a832f05f9070e216849e805700ac9e1413b800e0eb41f580ed03821b4c2e986d506521b943738f251e12165420583f5036e06e4a9d8dcf1df23a3c75692fd00fa0b043558e67006f0bb44914007875a0fac0e085d30daa110c0039393027600dc19883290dca0cec3738e25079a165479181b7037211041398e8f1d5a0a4c78f826304fe23aa01bc0072726110c36a80371c4603946e5807301b900de1f58007006e001c1f585d3104d04ee00384430daa04ec91f8fbc8277110c36a80ed07d6001c03e8fab1bf21b4c7ed8dfb2ab2082436382ed006e00ac02993c31f6d00de01b81c10da6174c9b1843f0866127c89b403789824fc2003c4432ab2082407681c10da61b5436382a9027608e422080071fb63f3c7db8fd71f7a0b042d4825f038e1e1432487fd02ce3eaa003c1c107d604ec0239363091e1104aac82390d8e1b5436980ed0552082400391112162443c16085a905e5001e0e083eb0276011c9b1848f0882556411c846f041203b436a86c7000e00dc0e1400783820fac09d804726c6123c22095590d8e1b5436980ed055211bc1048315062e45b48bf8263000e059c85143178d8e0b049cc878b0f5e1e14324831702ce44d218bc3170536477218ac1c107d6011c9b1848f0882556411c846f041203b436a86c70387070c8728261000e059c83a413b82761b54221857482771b5436995ab0d8e070407695590552110c2e98f811ece3ce46e58dcf08de08241f586c70476528c22093a51f1e123c21f843304c2001c7aa81631e9e0f848cd82c309fe120c8f180af05d21b149c580e11e9656149a240afa4e64952003c06b096e1ff417687930f2a1d7496d87af245e04ec09e831509c2000c00380e1015e1464a62439b85d24952154c44304120fac11b90dd26ea56ac154805126c61104247839b0aeb0fecb49439b858216a479c8f8f05e7072412e87890f162084416866d0aea187a154d06305e63d3c79c803511da4f0c3c582a9270d0bce018969727310aa61b7878b105a1d943c285a903ca5a5c6e48dcd1e9e3ce41cd84971c1a0974336800701ee0aa42ba8f5505e6193c3d382770e761d02b4bc78d25d24b54b49c0eb1f9d56ae7c883fb22d955661f592ff83824bfaa74d4e907f6102c8b054e99f120fd47c053759ebe0fec86952a7aab208641068f5e91a323448b083ff2285418e15f82c120c548761609139892e2dba89ad16d21fe56ac849503d880a450a807c405202d3f1e7e38f7b07fe3e227e3c40b080a45327b4c3ef07f63dea468c3cf07ea53a2463c42d08ad19ae46588d105fe231a0e1cddb21a503b60e085d30cd60fac303866b03861b540e08f69009a011c7b983fb01da449a7b4c3eb26c63da47b9840b07f644bc893844301d93da61048ddb047208dc89390bf21e20fd403585cf225e11042218433226a3f1c0e487850c9207ac2ac8277201e25b40d180d88cd71b547b48f730cd61b540e18f691ee6376c89381c10da644e420e903d0ba61b1c303823721e2173c3a14f698daa3da40758fc69ed31b547b481c281db020c7e380df01da4e4c8975137a3364b8281ec48f092e4d8c02890489ed3110c078912e9bff082404341c38da61b5489c86c7223a3da4b4981c31ee6))) (q (ReplayFast.packedGroup 6 0x47842f841c387fa0edc0f5823504120cdc28481b7075e01fc32685bd03a607646ef81c301d603946f68e0b1c31070e1d780eb01ca37dc6ff81c29bef0cdc2848df71c42382e968809d03064b4a703c05b0f61377e6ef80eb01ca37b41038e189bbf03ac0728e011bfe377c1038e0a9c0337dc1038e209bff1b2c2f8881723ee3e920e1cec503861b242f843fd87fa0edc04381eb036e3b2c03f864d03a607641d783370a1203ac0728de31c1e4b4404e818300524ce408143fd87fa07aa326c6e70dca0ebcb3543b7810e07ac11a81e90dce1b940db8dbb1b660ebc2f18ddb0b2a165c2de82091b56371c36585f1102e47dc1db8dae810f07ac0f480870c9a0ff46d7464d83d607a4043864d046a0f3c27d8509076a10946ff85bd1b8e12a42498d289bff07a40f58235079e0ed4212864d0dce1b940db898f102717842ca47db8a2e5a3a3aac6e70dc254041348d9500723772326c1eb046a07a404383f91b75021e1fd81eb07fa017c04381eb046a3b4c0198dff0eaa47dc3268fa51e221b4478a464d8ea64a0c37386e50dc617847c886bd096a07bc6f985cb0c9a3c3a043c1eb010e0ff62f08dda810f08240438e291d61070e0198e00810f021c1fe805f0385021e7d78edd07fa171c02f8209010e3f1c6f940878fba1f6c3ad881b010e03ac409802f1bc63b5c71b82db1c0d3f1e25a81eb096e39547dec6e50dc6178417d86c49f5f0ff42e381eb04121b943718fbd1d623ebc40a92831be612d40758de301ca383c03b809d01ae07bc0f986c49f7b08247144f918dca1b8c2f086ba9f1f1b94371947e9ed310246db4f4f8d923b72791c59d080e4cf26e9c6e706760cc437185db27760a24326483b81d637b422180f11df907ae0f481eb04811f3637286e30d761af425a82e90f9907ae2e981ea90231b8c39781ab0e6107ae0db85b31d1a20ec0f581e90dce1b946ed859510221b943718dd30daa3be2408c81107e613ec2848f230daa1b4c30084a91302124c7924f238dca1b8c6e9c6bb02a61af23e6d2a10f99204610486e50dc63a5c2e78dd30d761af425a82e90f9249544088df29ba71b54771483b9ba607a40db8dbb0b66174c6ed8e8d1b66369c3e485cf00d6082437286e31e0e1aec41d86bc9e0f1b546e74e8d8dce1b941d7960c9cc31b9c286833d0a0613ec7658e25875e2bfa706c053245137e62ea82409ba707a4a3d48ed8dce1b8c6cb47b1880e1ec2413c3fd080e3b2a2f5c5990bd507ae19b833105fa07a40db82410b6607aa404cee307e6373a3e4c7c91b5e0fec76547c987de10146d941eb8dce1b9428186e30ba61b14a36859483d308cc0f483eb03d6059c9e8833706620bf419d86e50a061b8c28484c70d8a1764145876707f23a6c72c8ef305da374a3b3c3f91d691d661fc84031d9519162208f1c83d7059c11c82331d463af472d820903d63bac2e78169101238f20f5c239046607a410481671d463af472d83eb03d64eec32241eb9d463af472d833107d60cec14481eb0c8b3c3c0b48e3d0b9a0f9425a924a83d71b9c37187c883d308e411981eb04121d643248ebd1d4607a4271c1671cb507a637386e300ce1d9c17693090b8607a46e48f0e83d71d64324823304121b9c19886e3066e209c40b91f702ce0bf427185c903d61b9428186e30a12191472c84c700d61b1498485d91cc11916373850d067a140c27d81b7075e177c57f8ddb0b7216f472a8e5f1b9a398a0f5c0670ece07ac9848ec304ee1912271c23302ce1d649418e4f09c623b42528e9a89c7059c1198e93066e0cc417e8209104e206491785df075e1b9c37281b71bb6165474b85bd1d521b2c37286e30d8a12d424984e29b433a7c0358ee68f93176c3264759847208cc1048815104e3a8c3e48da11dd6173c0358df903d61e5c3ed87cd096a1d642ec8ddb1c1a3b4a3accea30b9e01ac0f587970fb61f3419d833105163c3c3ac8e1901b2064c25b8e5a9c1b1f2437283310dc60cdc35d86c505fa3c543688f111c62059471e4df9847208cc75186e70dc609dc13d86451e1d376e37386e5036e0eb42df85949b9b16841db4da184721b9c286833d0a0613ec0db83af1b423b4c57f85970b7a3c441dbc493076d372613b864c9b430ebc373850d067a140c27d81b71b41209e373850d067a140c27d81b7104e0ebc4918da18b7e2bfa491c6e70dc6248c7588e791b2e3b0a491c3af0dce143419e850309f606dc4918afe9a3f3c6473c8ed6924716e42de89230b924a64754492390263ebc78e48278dce1b8caf9882691db171c2e48e9a8c8b1764322482d8dce1b940db83ad0b7e56b2415ceef08823b9a413c8271d6a3bcc3679252904f209c68f8ec2904f171c9298e790bda166441386cf1d61209e4138fdd0d9e3b042208eb8904f1b3c74948259dd63b4c1f98dba8ffb16742cd8edc8f5b11e49d247ab80e2011411980948f4f16741f892d68f2b17242f747878da64b3a3aec6e32a4d1cee29d8517292d19b629d8da08c3f0d648e44575819211cca624559a5fe182a29fc3630a4a50a2270c771107220d4865449f860e573a1e6c0330b460ef20e6c5ab03990c5e12f82210f0d070e0198231104904ee1068da4815f1d0c25b857309c600ae336882b0fdd001e07686d30daa55641048007005602bc11c823721ee444485885a709260c5a057c6d5000e) (q (ReplayFast.packedGroup 6 0x6dc1e68daf045e17b440a88191036192409b922f25d2116c74b8de50bc64db403f864d05d248342de84b51dba3d3c9b48e3701d64bdc0278de31caa03e473f445b84f6116a1e6c75503b217944698e79102e47dc41385c50072021c27d8509079a4b8c6cd93ad09522e7a3aac1d90bca234c73c881723ee021c3aa87c70926366c9d68dc68eab076470d42358c9a38ba0e1c00303b23b2c11a8e79102e206c8fb92e90eaa36cc0ec8e071cb21e5477a8e3103851e5604387948eab000c76581d9010e1d543cac7c7275a38e23aacecb1dea38c42cec1691c7108d6001859c8073000c11a8ecb1dde1d5477580390b3b08b475a4039810e26146f380390eaa3bac2ce8ef303b2385a2cec0870f5e36cc4c28de700721d54775859d03b21b843718ddd23ee205c0708e131f263a6cac882170f2a11e4363872f1df11ebe043898501d6379a3aac087130a379c2dc875501d636ca3aac1d9010e107c6e08e9b171e084c75a4235810e043411a8f0d130a37b407587531b7508d637386e31b2e08d231ed3011ba508d60db863d0eaa19342dc9301082e08d23aac087042e08bc6d38753882e570a31ec63d000606dc76b85b91cc118f60ec81b70c7a347c2dc864d124518f640b91f703b2021c31e8f19130a37d401c87c725e636da31ec81723ee16740ec80870b8a2e3c20b87530c7a1d523a9c0871b7e1f1c7018b588bdf09ec62240038006209a271c06508c24b72189c493173d02be01c83ba8007021c00184e30b8e0c4c9d68d630d8e02bc13a86d11c8d02be18985bd0dca021c00183cf03b21b9c2818509036e3ac405784c71caa12dc6d288db10263a5a057c3130b7a021c9d681b703b202bc0018e3702ce0f3c2128daf00be3ec446b87528627138c2e38003015e0f3c0ec80870dca13ec37086e30a1206dc25487fd173a3d3c76e85ef102a206494187af094a39545c484971c6e05942128daf0eb637cc15d84b51d62235c189857924cd2e2676e850909f612a40ec808706520cdc5c4842502ca38dc6b28eb0973b138c0018e290b8e07645ce8493092a3b146e38e450d9e059493b8e63277220525cec50909f612a40018087173d138e00180af079e0764043850309f6142476984e309523c442498b89084a377c0b284c71cb612dc5ce4ddf9d7a3c4419483371c7a359617082c316dd138e0578ed300060f3c0ec8087275a358c8e08e3d092a2e2427184249ac716f46ef4003815e234c05781d9010e000c2de93ad1bbe138c6b28d63045a38ca6b2c08703b202bc00193ad0b7a377c6fb84e29ac7021c0ec80af00064eb42de8ddf09c6171c363859d1fe61f1a271c6c71da638f424a81671cb612dc3a1856b23cd000e05781d900063b4c78884e31d7a1b342d384b723ce13760b48e3c8007000c1168ec48007000c26e81d90b8e1b2410b8e9709261d0a26ec00302ce393c10d8e528007142427d84a90b8e07640438f5b000612946b14003810e1784a9e82e90a120f3c2818f5b098e1b2423781d90dc21b8c3eb87d923ee4b6c9178d6500d237dc24992f3000613726fbc22d1d6135960438f5b1ac708b472944dd896e359426e8d6302822e5628b91f091c71b84371872e91af4a0c32486e70dca1b8c46b8b950b2a17842ec8e971db6481431d91dc8eb72e4c5c4866916d508d676082311b7d02be3ad82350b66076404386e70dca06dc6fb85f50b2a0054ab880af1bfe3ac2057c2bb0d8e1b4c0578f5b11c637fc10a8e92815f02bc6ffc22b11c502be7628e530b4e124c0574df78b66021c9ae4ddf810e1b9437093ad23821a3a6dbcf21275a390a5acce41275a3c7241dcd210c7634f2251c27b16b908d611a85b3010e1b9c3728045083e02542e984a28eb7021c2ac42358b66021c783935c83b308d40ec83eb0eb64e943e44827810e143427d8453130a11423adc8270eb6021c02781252ae1209e3ad83eb010e182c11a81d9010e209c99b87c8904f13ec2848eae8eb71d6c11a81d90f9f36ec1fd8eea8eb708d40ec840d07f236ca1fec8271b660fc46d74235846a00740ec86e70dca06dc1fe875b1dd616cc2e985948eb708d403781d91cb201c474d806d1c26021c2818331066e1d6c0cc821b05da0bf455e80c916f10ff61fc83fc8eb707643b343fd846a01b40378071010e0ff42e9833106760a2470c8ea304f2396c7518331066e2d6475e43fd846a007437386e5036e376c2ca85b307de3b4a11ac087008a0fac04a41e983d20ffc1f78ee683d33b2c1fa8ece83b30fac0ec81e904690ede043810d06760cc40db8ed30b7e376c32685db1d463c3c145827b16c2084c75e41d983b204342068ed3021a20ea11ac1d91b5e04346dd84091b6e07ae0438f1706760ca4220844304e1076620181d883d3021cae141d9810e04342028dbb07d6570a086c1b70b663a32043c1eb021a0fac980810d010e07ac11a81e91b66103477541c382c638e2086c1c3010e07ac1db82351dd63ad41fe81e904121b9437081d9021a4c9c3ad85f1102e206c8fb92e91e46381c2478e590d2e058c77a84991c711d6e37286e10d8e1b2c9d48ef4821b070c04383b703d603ac6f3804b01ca384c1fe82351dd61674019820903c64b4415d8179030638e41dd87cf0fa61d943ad810d000a1ec20ecc1c3010e0edc0f583fd046a3bac2ce8eb5006608242de8ef50d96) (ReplayFast.packedGroup 6 0xfd41f783f9228a08e411b9115001243cc03585a52292001c93e45a58dd216342bf83ad26121e4c91b85a51bd6451c41f874d0c5e080412b81c48b4b4c243c9881f0b4a097c30743d587aa0ebc1d686da8d53037c1f5801d002a025422d80df075e0eb435486db8db63dd41fa8f768db70ffc1f78f7c8d53116c06f83d5880a0f5223fc6db0401116eb0d80df81be11fc22d44998192389a22dc9c50d52209c22d851f0eaa037c1d688050ee220e424c82011cda432c6f581050152197430d959f13891d562ae85330a7614d429b83af076620b206fc0df08b6117428f83ad11ae1d544028829104d235e46b89c4905320a42ae48ed875e0eb430080930849235e06f845b0a3e235c414855d100a1dc441c8201092e432a46bc45b08ba209a414c5350a6e14e44d286a3136d037e22d845d06aa147c1d883ad104e037c4148e6d0ee21ddc40288410aba37ac29b861b29ea26bc9ef89a0905302a406f845b08ba209c4c786e90afe0ec42c883ad11da235c934868f1052268246bc45b08ba209c06f80a9075a147c46b48ed8a3e0eb44d788d788aa14dc30d855d23de37aa06fc0df08b61174413851f075e0ecc7368771100a1574299853b0a6a14dc416c8992956269206fc0a908b6117441380df105a116c28f86e90c3637ac397883f088a1b8c3dd855d0a6614ec29b91ad02e62262416c45b08ba209c416852713ea147c46b855d09ae14dc4d048d786aa201441c93df138920b61d8947681bf116c22e88270a3e0ec41d68edf1dc6037c8d685330aba20143b888391cda37ac054861b08b1037e4fa845b08ba209c3748527075a135c27a857f0b22008c347879522ae111ca3686cd02ce4ce406f445d905a159c2b1845c905b0eb48a68ecf1d9a1ff2414c6612295116e22d898e8ed70dd41ce45ef8126181222dc46f0ed617bc29188232c72116c4df48278b1a161c2bf85912961208e0f3892e8ffb15842b291ac8ed711bc3b5845b0f63274c3d7c4c913891e564de84d113911dae23783ad075e108c2f784f502ce51b23aac77110724e4410047538aa252aa36dd1cb1bd512663b888390402126486546a9875a0ecc29086a909561b2e32e810529ad1aa61d683b32d6d17be1d883ad28ce114c2f6c61b0bcf02a4a7d447f89261254a6b445d875a3b7c771855f2359116e1d883ad0766149c25494f508a6197430d80a927d10f561d783ad08160fec89d43178b4a0c5a1e6c481263a4ff21dbc68b2d110c4e36885b50dee4b3a07cc5a501f10a4e36593c284ff087c89441eb9b062e942f38d3683b300fc1de40f984be087c94040af8bbe1ffa01cc05300063c6ca384003836e076400185bf1bb600e405780f903d63bf42f083ad0dce143419e850309f62bfc74f8da10ed6176478141eb8006174c6ed40f9807202bc0018ddb1d721b3c2e98efc81eb3b1c3678f14815f07ac0014087894a394a01cc0f90006376c2f0810d01ea021c00193370dc609fc01c86bf0a1213ec74c40398006376c2f086a90bbe02bc01c427f8006376c2f085d90bbe03e40ec827f0d9e3a4c75a8fdd1d8509fe0018ddb0d4e03d404381d907822e4211ac355236a37aa0e1c413249503d60018ddb0bc203d20a0c299188903d600185bf00724a2c07c8ddb010e0cec19880f50516070c37086e3175a2e645b081410c761a9c9008ba90d923c820e1c10d01f1050636d86e10dc62e7c5d68bab17322d845d1851b0a8618ec1bf847f1de63644388845d27b1043610b822d1d2503e601c80030282107407c8eeb1bb60764086414181f2000c6ed8087266e07649d281410ba63baa0a0c12506520cdc17086850c16043675e810d0bc23a8a086c2131fba176478740f980060ed41db40398072000c2df83ad0dce143419e850309f606dc0788aff1b6500e61e7846f0006376c07c85d7007103e60018ddb01f203c419d83311b4e36ec2e8828b1b86117c2f740f983b203d40788da71b86085c7ee40f5905a000a057c50306621b8c19b850902ce0bf402bc4c70d7d00e621381d9010e234c5c74033a75a12a2001c003104e015c01980391dd6070c6dd4039810e16cc0868db3083e4c1413f8ef28067015c00180331dd6174c0018eb50b66021c37386e5036e37fc2ca4033821a015c4768f0f1da600cc41380390b460ebc0ec808706760cc40db88231bda012c0578de50bc64db403f864d051e39fc90682e90b7a4ac407a84b502b23c440c58e5b00b605041ea8fa4815f3af47878ea30b9a09ec4144057800603e402b8ecb11da3b6a02bc0f9104e015c00181d9010e13ec28480af1d6a1b3c11685f1102e47dc3e38e39275a3bd42548312815f1b9c37181c31b2e370a02bc0570006020c2f281d9010e3ad41188425171d015e1d780830bca209c0ec86e70dca06dc46980af0b8616542de829323ee08d402b85f08527179404188d303b2205c2f882358d921b3c76240af8bca020c46980390b3207649c685e50106234c01c859903b217b402bc81b25d2076401c8599015e00cc7d287c70526381c97580e50f6208d402b8e011cc508d604381b70b7a4eb411a4293810e3ac476287c7275a38ca13fc0450c620764043833b0a060cc43d594ed012a3a6c709829300de09fc61a819901922b9a0e1c0870ea503e6413808703861d4c41381c3075e171401c86310b320764043833b0662)))) (q (q (ReplayFast.packedGroup 6 0x464c42183b10b1a007401180d5257622144db8921237622fa442c88511323624488488589324fac44248f98e3e467a440c5172cf121eea98820f045244321d8c1ab13ca069c4e983b1035627940d381a11102214ca2e88988763069c1d8846f0356279429d855d100a1dc4482945110e5164606488f885d70bac10f8223041643b22bfc57f0b220eb443d47958f2a135c26489d693a7146443943b1834e0ec24e7c37f0c76032c6a949cd834203524abc33b12ad272e110820b04463d924e4d0a5042a3d624dfc25f1f6d1c2e29c870a937b0dec97844918e3e12424d5d4b91009255e001826c904b0d8ca1343fd87fa20922c6c58d0b0e190c4ab89ab092312444fd49ab9356255c06f89bc86a30d441308180937b06b4296893a9357255c43983ed13f6037c4f28ac50e3e0c7c4d5945d1209255e2c6858712ae190a4d7c5390a7622fa4d2c00306760ca41364957834e037c4f287af0dc60eb41d989570a9e154ca248b2319f61e5428a84d70aea26ba491c5ef1245266e1ae8c2e8bdf0ebc1d685ee876316342bf83b1075a56a422984550a5a18ba2f7c4230b0e15fc1d783ad0bde10824cbc35707451ebe351801513a627ec40f87ae90cf146428a886693131c6c18f493b82e624ea13fc22304fd22e645c885292f3464c9b7495baa7e0bf24abc1710a5e46b245cc3ed1171253600193528963149c09284b092771b8c7414901823e2402499c3af07661d4a497c11f0d6924a68d09484918b0dd44624901875a0ecc48048e986d2062246fc357282d233633f88c986c60b82462c3432c4e58aa44ac737004d21ee257869110db0eb41d985290955219637081710a6246b242bd1b302fd208e1c182fc8f63073c1714015802a25cc1f681a710e51a661ab93e688cb11cc4d54015802a24cc3d8846511da0d241f6869910ae0c2cae7839d10c20dd4352887a88cb037c0f483ad076626241f6846510ca5124b3947b18692005434c882308ca0eb41d994490f61208e06f81e9131224bc47688df0616573c1ce894d06ea1a944f74699802a037c1d683b30f7e20e42488699125e512486089be8d3312443df883908ca0ecc28b94ff0cba1a643d8449187da21ca00ac46507da037c1d6849110da21a428b80150f7e20e4a7f865d09924d64433401589220fb40f4886511da215c1a48015060a573a248c46509220ecc75988232ce6132447682a311b1208e0f4898711da0a8c46d44918576037c411401587da124444a88ed10e60ab41cb801502e20d8408e82dd2ade000c86d82a31189225623283ed01be07a41d9898910ca3accb39449183d21242232c1e90d561194248c94111da0a8c46644658d561a8c1a483ed03d215fc00a83ad0766225428b8465133621ec476944911d2273418295cf0f7e20e4a7f90c10cba124449d489586920fb406f81e9075a0ecc4c4886d11da5124a5489bf2b9e1efc41c90c1104511960f48465112a0bfc182892911da232244ac53906922252232c5390692119444ad5cf2d161ef2232c51706920fb423286f30c3653fc32e853906de07a41d883ad060a255c47688650336225475b88030aba11bcaff49578afe005442b8491823a513435a81de88cb1aac35181e9106e21043a7846509220c14473899b11da23a2473c8432cad124642186ab0d46595c4ad4465ab9e0e741ba895a88b725e422d89cb08ca21dc0cd88b90a2a15d44d9446589ae280c26489db0d4628241ba85390dbe0ebc355895703d2265c47688e7060a14541d6816d068e573c3de87bf10861dc43889185092212543db911308ca26ca22dc3ad08b6280c4d0c68526b1116e1d783ad09a2276c9558125079a05340a98877025e22e44ab83472306465424f40df81be11e449140df8762037c29283ad08a6008c00a845b0c5a06a405f498f8a4a152c38e856881bf07a44fd80df035221ca491c1e9131d235e4cb83ed10c91d568e38e708d2f1a5c36c46db915e031c48d46a98a92131a1eac385251d07a61f585870afe0f5435481e91c12235a354c3ef07fe1d540f4c1e92c350f561ea83eb003a005404a86a90db608241ea83af075a07a44d091430806059c0b491672126415411c8237092a5a54b578923057e38ec17684db0fe1268610483af075a0fbc1fc915102ce05a411b9089209a28acb5746db875e0eb4a9b46a9899e134c25a83d5075a0ecc0f486db13ce05a440f84ab13d614ac1f686a892470ebc1d689bf079a273a46bc3af075a235c89e84092275235e1fc83f52289169636890c287ab0fac2d283d4905b0fec2068405227920a62a78510904f0fbc1fc8f78903f19f43e441cd807e07323e4c3ad0766468a36dd671139e132c4df45a588f60eb41d787c907aa1b6c1f783fb1b5a16923fec4031efd1b6e1ea83ad075e1f2436d8db10b491b6e1ea83ad075e1f246cc85a587620ecc2d246a9875a0ecc26784cb10da4934433445d8a760de4ad9445b8a46519a1f6c0df08b607a622e83af075a07a435483ed0ace0fbc77b41e988ba0ebc1d681e90ace0fbc77c46a9875e0ec41d683b30ffa23442d2c5630abe144222ec3af07620eb41d9845d08de23442b2856103d20fb4288445b81be0fac2c3857f075e0eb422d86a90b4a1d541ff84090db644f23aac3af075a44ec201915907d6161c2bf86db800e180a2d2c0df07aa0eb410483eb0afe) (q (ReplayFast.packedGroup 6 0x3d60018e811d7a087c194833709ba59ec07a44dd80063a0416082bf1e224bb471e405f80be0fbc775405f80ba000c7408ebd062e017c1fec2bf09b90c5e0018329066e3a9a02fc0031d023af410f86e506621b8c19b80f5260201f42ef82fd0d7a1b4476984fb0a123c44254849316dd01760018e811d7a087c19483371b76090c018805f05be3c44160939916d61e14324805d01ea4c041fe40f580063a041f38b4904be09742bf405d9b76000c7408ebd043e1b9c3718ea300ba4c2478785910bb23bac6e491dc80bf17bc0018e811b76090c75e821f1dd61f3c02f88d501ea00540018e8100621b9c37285e10b2a16d418b8f0c81eb000c7408ebd043e0cec1988ea30da21f342ec80f51e1d17be6dd93010b233a8c0018e8100623af411286e506621b8c19b807d0bbe396c17e82ed0d7a1b1c36893c31e2116362dd88128aff37b42278f0c8947000c10e82291cd5101e2068f6885f7000c20382fb1d09101e12f825d1be10f9e001833b065209ac227895685f709846ec4187907630e209dc5d30d7503d614584a280b7000c7478ec70276373c11282fb01ea0f9c78a859f080e3be47c7807d1cce103402d81871d5a090cb5044078006384474743e7802a0bec76380031d1e1b9c3728329066e174c0e481c10da6001c2ca8f2505be0b0449340f58d8e072407a42fb8276373c2c68f1505f606e42bf8ef90c9a000c7478ec70062089417482931e4a16ec77184070b6a3c7c1f381531cce016c18b458d85f606e42bf8ef90c9a3b1c0018e8f0276373c11280310b5e16c47928ee327321e343e88fa48aff005417d81b902763b1c0018e8f0dce0cec3728329066e15fc78a85d70b2a16bc2d885ad2c5e3c944048f1f04da0b0412f8bb88aff0f3c17d80031d1e04ec6e786e50a061b8c2848e1108cb1b1c41742fb85d23b1c0018e8f0276373c1128331066e3ab417e807d1df249543cb92e925a9072637286e32acd04ee09d8ead260200540dc80031d1e3b1c10f832906620e8c373833b0dca140c37185091df2072423285e11eb620bc17d8595046e1b1c36c85b50b763c5478f826d1dc6097c9618bc905fe2f5a232cef91d8e000c74783290a060cdc2848e67098e12dc0b48e4705ba0afc63c41c9802a06e437386e507f20fbc78a8ee30bae16c42ca413b80063a3c763821f02ce399c2328ef9262604ec3c992370391119600a8e6700ce3b1c1768331066e079417e86e70dca3e3c2ef8465000e070449f859488cb07940018e8f1d8e087c3738f15047a1b646de88cb0ffe3b8a0e4c0031d1e0fd41f78f091dc6110c2208dfb03923c7a22dd44318ee31fa1f6c473230d0ece1b983470a3259940c043af802a09c4136809d24490eb600a838b04960ab486d94d902ee59fcadb802916b657da1c7c333064a0b72178c1c10c0d07a62278b370e0d037e00a85b92935007600a88f501b9005606f89e5002a1ebc23283af075a0ecc00e88b309a2135c452889f0a9e4aac26388b902c621b200ec0df13ca00543d781e90f2a007448082f0803b037c4f280150f5e07a43ca853b071e14641f6801d020a46143b888050aba11bc491401d81be279400a87af003a15fc436845a85e3037c4f280150f5e21a4268887483d3037c4f2853b002a1ebc1c783af07661adc2a784c7025e460c8c987bd10060bc42c681e90bde11bc2ae96772a2e219a0f4c1e901be279400a87af071e264c4a085871461163600a854f01be27941d6859085e3037c4f2838f07660ebc00a854f098e04bc8c1919310061df43d486b70a760eb42c682f10b234aac4329643117d163606f89e5071e0ecc1d780150a9e131c09791832326200c3de86b70a760dcc0f487af0a320d1c2ae839d08de17bc63e42f1871e21741788860802b037c4f28465071e0eb44d789ff002a16342c881e91326135cb4589810ede4aac3b58a310afe1f2608291848ed716442c683ad255604940f4886d11ad1b6e9f59191237516462c8858d002a037c4f284cf09a2264a2c8c0df13ca163400a898709b6275a2c6c38f13fe037c4f2858d0f022134b2b458d81be279436d85910a2e007400a87370b1a27fa2c8c0df13ca145428c8465075a0ecc44f944910a5163671387c9063e16342c846db871e037c4f289ff08ca26bc36d846f2d191b6e2f7801581be279423289af0db6200c00a8519117d005606f89e5103e14544e28015075a0ecca24876a903f1b6c40180df13ca11944d788be8f9312644d946db871e037c4f288e713fd1636150838e88cb119406f89e488cb066c2c684650db621d400a876b903e21da36dc46503360ebc1d984d10ea621a2232c58d0aae11940b9838f068e0fb43b586db10e61b8429487c910da46b434581050aa224ac8c2874d0f8658ac4ee46db87da1b6c439c93313b51dae1f684d113f61b6e2c6881f13e916361c781a313ca24ccb39879511da0a8c46d84c911b1161e1a3849e89231cdc18f446593ca00742c690c312761ebc294873887630d1c3b5438f803a25ca011c38f0e3100760d383b10b0e007436d81a1004648641c18aeb092206ac4f289af13a6119444246db834216341d88899123606ac4f28873115e1b6c28c853b06fa06448c98803120924461c4899a920b06ac4f288af0a7622fe232855c91330e148eb40238762163400e8023139a4aea442c55d1006) (ReplayFast.packedGroup 6 0x1744210486783560d5c19b800305ba0b7c373833b0dca1b8437183850746219c02d828f05120594341872e90cf0cdc1ab800305be197416e86e70dc21b8c1c283a30e5e2934ac0868305f621a40d3886690d3000c37386e5047a58cc0f9808690cf0414370886702d2234a433cb5729ae2882432c28f2afa1672430cde9031d2176156942490af14841e092030a0e12aa429c2332a7920ee29e847107a211b2418c347108e21343b8878103020384713425384a64e52417c53102220622408c82f0352335c0d38cb10a2e2044670482f834e32c40cd8b010352335c2ba8cc090570a845e7481f8b5e480240bc499242e0fb240ac6b30d5a021a409c53b29b5204614d82a118562f3c407c62d2711037e12582892386037c1354809868e215c1d847cf8ee220e4afc47cd8a4a15242b48af30cfa11049f247af8ee220e410091ab0de11ea62a5852501ea1c6232cc5d30cb2021a3cac5d329491e4e047808b00511e2e38184fd238a101a3b5c4f52b751d9e1fb8477252a4b723b2c2e31e2e567a3aec36719b619ec8fc8623010d03d62ec91f90c2203d21f1c07907c51d6e30885db010d1d661008b511cd91aee36092e50d75005600a961e8d3f0054b0b464f802a540a326c0151761191600a94808c3b00546e845ef802a29a22f5c0152c79131600a84c48bcb005499445c5802a2aaa2cfc0152bc1167600a94ba8b2b00543ae4591802a529a2c6c015263515fe00a94be89f70054a9644dd802a4f22252c015291d119600a8e7e880f005472843e7802a23d21e9c01529350b1600a8ef08557005434f4157802a055a13ac0152429098e00a9464847f00544c141d9802a20c20e2c015255d059600a92a2821b005493240f5802a496a043c0150b2900a600a802880fb1cbc013405d80e642a202dc0492741010e021805d000608b41118e6e8087010c980801500b601f402181b900ba000c373850d0dca140c27d850904c6021c73a85c7021a07142f085950ffe165c07a92d7102a4a0c2528df31c9605946d141c5802a010c04385090a1a000c28184fb1cea043402e85c7074e098c02d807d0372079437386e506521b8437183370bc220bc2ca87ff0b2e16dc16f92d707a63a144928c7f190231e440a8543098e1aac097864f18ca4c7c1bd8bb9164e1874155880e821b000c25a84b71f7a392a043c0150086016c0dc86e70dca163400a804300b606e437386e5010e16dc409408780ba167c021826300fa021c7608eef1e3a171c96b82c1102e205491b9283039612940008e5f07b212d47de408780ba167c021826300fa021c0e280f50b8e4b5c40a881b25064ba4252810d02c6394a086c2c125aa398c0b28dc6810f000c19b832905be01f412f89571771016e03e804300ba016c086823f0b3e098c0438eb11d96089c2e392d7102e205440d923725064ba48d484a525aa38dc72a81651b5d021e13181d91d6a088c2e3859f1c524b5c13a8dab102a38cc0b29283010d098e37285030dc6142423241d98dca140c37185090d9e089c9e0826303b238a41f38ef483b3167c3708db31b8e4b0c96b82bb102e47dc0ec848f0da21a4a131c22704c60b121f3c6d1105d0b169b3859c84c7089c9b393c10d9e13ec370850925860aec0b483171c8908fe001850d0a0613ec2848e731cea171c0018e6f0d9e08b471482751b4605a4715410da602010a03ec04300ba01f402e8043021a1974001833706520b7c1fc8409260239dc1628ee708823bbc0018e7707ce097c5e0410d837204343b38ec5080619342dd8eb0821b06e41fc8409080608fc0868263080e19344158758880f16ec2da8ed684c73c143228edc847f100c1fc81b9047e193413185bb0c7a3c82131c63d1db508fe00a86e70dca1d6477a8ef30b764a8a086c6cf07f2000c2e293010eb23bd473b92ed044e38e42f5923b235101f69808758808701742f2800306760ca419b810d008608fc26e84070afe164403e840d1b46371c2018daf25da110422182dd1b3636fc6ca8273057e098c5a44591881a36aa2bfc40d1b4d01f600183370652197416f85e5047e0434198840d1b460b041fc8db300fa0bf46cf82ed16d1137602e85e50006010c11f810d171d0ff63a7810f85fe573a02bc5030dc6142402b404380ba016c021804706620cdc0b382fd0006179411e85030a120ff408784c700e60252087c337008e0cc417e86e509f61b8c28486c50af2043a021c331066e016c0b382fd00860ff628186e30a121b4402bcf8f00ad010e198833700ba059c17e80030bca08f4086832909f61b8428482df0952010c5bb875b1d8a3aa41768e628087000c02e85e5047a04343ac807307fa010c04a43fd80060cdc19482df01ea2dca18bc6d10d264b3425542c587f2071677a82c11d69043e983936280bb017402d86d50dc2204402d40f5800603d47378e89058638aa07ad28d05820b14719405f8bae08dca9e405d80b6000c19483371d7a017402f9633047a01c407a831705ba00540018e811c7a00ec10f833b06520cdc2848167011a396c08180f700520ff46f6826b04ba07145dc878b01de1d9477e810f0ace13545df43fd812e38f40018e81035e027470c806124ba3b4c22180e91df90c5e0b4805c81eb01740018e8107fa3af202fc05d00063a0475e821f01ea3b4c02f831707fa2daa18bc31700b9))) (q (ReplayFast.packedGroup 6 0x98612e81550a2e1b7400d838507060e241c3836d037206dc43f88871176222c44183530a720a9c1238261106e1bcc17d8711108e2a4c12f8e8a85f718ec44b426190861ecc388827b1d5509761cf801a82ab09640aa830100360e141c18389070e0db447f89ed114e252c48b892d13d2091c153834f02de1b7c3d9876f269a069c43542598cba0554394801b064214b438142178ede09647ce415d854e05bc36f8a930ef636220aac59300360e241c185890d79006e00d8903034e1604370858f0026008405f862f05f5006e0dd81bd00360d740aa401b920605741d0835b0036085c0db8261137d085e0098021017d05760dd81bd02ab223c19f4037842e3d7200dc02d238a006ca5180370342187a01bc8c1052e230c0d0815c80370d6c1ab81b9036e055400d82eb11c1006e009801b012a008405f841f02d2059c0d581a10f2a187c308885511ca232c46e887d006e39b41bc853b01d2527a0aac85f06b60d5c1a081b707420554077800904ba06ac0d0866c82ab004c01080bf037206f40db809312b606ac0b38169006e055423a898a806f06e40db80091f723f047d380371f41217e1ad8013004202fc1ab8341037206f40db846f1122059c0b4895b0356068442f8fb51f763f147d480371f45217e0dc81b70cda097405690ad217641c4176885e8cdb241c47f866d10fd22462c785810c5d00de15f8036911f004c00d802102e202fc06e4885837606f41ac94952c820cfa43cc93113e2198c4fb48778c5a0d9ca4a48638542240a180c1ab060227dc4b781a912620a8414d82a311c20d3c0dc81bd036e528c0b38903123221bc965894f10b30bfc17795d09047068c45547cd813605aa3cac1b9037a208a335c37306ea22ea180c1a90601191e23c856886031c9c0d183010356223c18f82a110fd0c2e0098021063e02fa180c01b00421c9c0d180d512620c041858013063e02fc323866b05422162323c01b00421c9c0d180d50b1e16242c081b90376164c0de805915e621dc190816305fa1f34362854b0e320f4c323466b80260094096866b0192267447b810b015a3e7a335cf951fbe02b408588fa8a8f0d9c135430b8356068c393801b004203544af80c9063e218c0098021017e23cc0568f94860324c439381b9036e0c042a3832100b2226c0d5888f05fe0c2c445887d0d5622842658891012655422a3c1ab111e0bfc185888b10fa06f40dc82fd02ce528a180c9310356151c35286a3060219ac3ca88af05fe0dcc43c47958e4e1a940d58581037206dc3bd8771114a19f443b960b296a05a43ca4547910a24c4393831f035606e40dd889f1166151c1c088bf10c623cc1a680ad11721dbc8c988431c4e362406095af121d22fe459834305fe23c442f80ad11721dbc8c98499128522e6452817b020a21da459c97b05fe2562180c301061624f244fc1ab037206f417e81672946004c01080bf037206dc44f93e32c45227e2c485810036008430380d508f209a2442c9310e4e0c8402c836d035622144c788b3113e547c4af48b38036008406a87270b1e16240dc8643051a0c7c68448858e4e0c8402c8593004a2214246852523f20cbc370855f086a1442457c96912792216393832100b206ac35588a50ede464c44248a5913e0bfc42f95d71289227e43195d712c9221635581ab06da21e417f940f12bd21e6a07894290ef1c9c2928af30cfa12bc25684412d611fc615f87f1235121d645d918313d921ce39b91f890d31b54302464d86420bf230fc29f05460a6447988eb070a0572308c8c1015a21522cac68b26f90f9e2ea8e7c84d33ccc7938f4701d63e6208cc47317ed0126134967f02320e14a6c824b06ae0cd4adb84650746012417082dd036e0eb4962426982320e14a6c824b234a436c43480a910e609a48c682d103ba012c23286310b2a02f483683e70342187c55885390c21187e28c861f0a724bc42ae83191355187e28c8875100a193430f8ce690eb157429d83ed1641193640188052326187c5a295751abd184630885190a2e2aba308c55d100a1dc43088d8f0c3e2ac2308d2f106320dec0c08a6a87cf06842398d59151a2c6c1dc8d5684d30e141ab83a3009221a413482e3049651f42da811907a618441f381a12561184604e826905c616d437b824b0c221824a9c864c87a70a3c1e9828890e706ac0f3486d8c5a1cba434c385023246941ab824b07464dfc8d88385275622642f0964c8b2311cc58d44fd953e134455643e7a57601dc44c4049849604641ab83850092531cb3f833e809304641c294d904960d5c1d1804908ca16448c681dd039e0f9c36a928687cf0e141258591231a0d5c08c82cf067e0f9c43489b9074613f42b38443234d21a603c807f051113f61258591231a0d5c1c28119059e0cfc1f384fd0a1e11444dc81dd0092109c09293628b2318ac2c84867904e3dd236bc6d710ce08b41158f5c90cf1b5c85c822f1eb11b5e10f95be8b230e1408c861b005a092c02494d908ca18442ec859082330e141ab83a3066e1b84372833b0006010c16f82dd10ce255c13585b502321a3c22786d7089257d208cc357066e000c16e83850676219c13581832b6e0b7c4ab85b5020a19741d180430dce1b9437086e30d0a129c08c846502ca1cbc0d2856710d221b4a6b88b519ba281a436c85119ba21e2434c0870eb6) (q (ReplayFast.packedGroup 6 0x4432477c38b03de0a2c199879e90ef21dc50748c9855a232246bc8d709d6273a476c1cf2a8123ae1d483ab0f39211629394d72196041441f9557108923a6310808691cb149438348e1acaa55e246ec285013a5342361c5bb0d850e0e1c18ec903de0ccca75828a91b70dd41a48517073a1b349ed965691b3157429c853b1686135c59548d786fe11cc31d92f091ab4f84736401386ba14b400948d3a66e1a149d248cba0da1cd2461c5d31c11187e2da8613010d004e009861e8cdb004c336474180261d023c9c0130f251d6e009875a902b004c40a40f5802603d23aec0130eb9006e009801a875b004c1d643af80260eba057c013015d005600980149183004c746469f80261a7a45fc01323c5191600986448c3b004c30e48bb802638922f7c0130bdd17ae00985ea898b004c26245e58026179229ec0130a79171600985c48b3f004c2cf459d8026167227dc01309f5137600984dc9047004c41144078026101a162c01305890aae00982aa9173004ca5741578026055a13ac01304e9098e009826283b3004c0ec47ff80261ffa086c0130219021e00980868053004c01448b58426087c7ab4883892e00ec44140218a924832009c02104ae004a459c3630d2922be95390f1217e083c7b948ab841a4432453d13321e2084485f487b90f654c4858821d21c5229693183ec91430414256489f8cc6439a44dc51707d9163e1c9858e912f1b5435e489182d20092447c1d3263d222e240969f098d221e2968706910b01c402285bd1299196611989848b530acca1e422580fe1962018c5a900624b5416082252769220e07b9208910305c42a7848126ae4aaa43fc0070db121f61b4965290f3099c13282f490ef28748608a12847f051411f427f84fe00223e0c3430f81209e1fd882690eb0ffc6e6486f80063672435c00325591966001935482ab14840aa41bd837a1962431c3592b89138e29093e4876f0d8c1db43f787ee138a3c3c5af0f0d15fe196857e90bf000c9bc485b902229aa42cc625277d21560018da290a3000c74048238dc254822f5c6e10bd514f62f0949089e314f42784809896a34ca2f7c5ef063d1f0617f87c08f9b0d84a8d47a98dc6548a3cac3352ac91d7e195964c8aff0cec2bf474184a62052336c54f06ba187a335c475171d187e38f80f511f1184608f802480b31c6c02c45898b1214545cf45898a3216240d38a2e8b1314641ad892f145d16062398b9886b72e0c1508b52861719f41b4811f24c212bc180c44f004906ee28b85151742146451981a7023e2e1435a82a116ad06dea958f171341006e38e87a88027240c00d8013034e27dc0dd81b706b209ac05494950c3653ec437401b8036187a0dcc6e1193d006e00d896f120606e444c830b0dc64fea00dc01b12050b961c9833e80370a8c3088397003627dc43781b706b624c433582e50b1216040dc81b711c227844a783010ebd19ae1a388588c2306ec0db8365017a09aa105c9c9041608847b043a18a725162185c3851109004e1d086e100420d9c00991c5110a3782009c611073e004c0d3830a8c2318441c8861e8c230e840d686110041187e4b7829b123118461b381bb036e18b405e82728b271474085830d1011151e28a855c874306a42a3830b0741163e2a587188a8f1cac00dc87700350e860dd81b70026151c00d4013837606dc1ae826b00250e1e1aa830507390c0635586a5060221bc28c893105ca0d1c3358b33070e22ec1d0839d2b8e1decb3143a191762ccc3358519068e06dc3de87bf0f86464c3b888390f7621d40c8918518b6157409780c1020a11bc3e64387926221bc180866b2c6a595a180c1b9037a3a42069c65d01a50b9618089f705ca21ba1b6c2ef0ef50b961cb801b06da27c4172837310450b961a394cb042e270432e8879024a0b921b6c9f106220db21adc35f06b50db647085890b0206e40db875e85cb06f40db82e4860321bc4fb830106b60d7c431435b837a06dc16fc2df0d960b721a5c2111b4d0bee17f826186924ec4378425d8a2e0d2418689290ff1096628b94fe842f53dc1ce415d9c4e5634a1b41558a9215a2069c1052d21009629888e88043004c00dc86312dd004e0de81b700360c8400982dd0042006c1c283870c3e230c14b88c0804305a4a51401380360e0c4a7801b07060e242c485930d7a00840b7801301a6006c1b6830102aa240c012893082ab006c1c28918804b0a9c1a786dd0b1e16242c08593048e1ee442088812961008600d8385070e21fc14b88828027006c1c38013070a220c43f8887048e0d2c1c1888b06da0a9c1c488bb0dbe06ac0d388a710a205b43ba945e8027006c1c283890026242414b891e8027006c0b7838306da004c0d58021004a362415386df0ef61e04549884d285a23fa012c29711e1008614b88ee8027006c1c280210dbe0e0c1b68013004a06dc475891d121624341a582a702aa0ddc0d38913025a216c05f8ebb015a042c10b415587060e242c485930d79034e00d838507060e241c3836d04b2034c4838a07126a22d44a9815d1239034e0aa801b070a0e0c1c4836d0dba09840b780d3127224244ac891f069e091c15387410ef6204a069c26102aa145c00d838506da034c47581a710b659949a640d384c2097400d8385070e06e417d943701a609f413d900685f7098442687811b11) (ReplayFast.packedGroup 6 0x1ed441f879d0e1e197486589f88f3b01640b6893b0a7614641d483ab09e61ddc0c581050eb65a0409289368e1f016449d85190a760ea41d5816d09e61e0c487818b095e1c3c18c8347069a0d544858977126e04bc46f895526de2764240854f02d623ec263470f895e01640b683a9075624ec28c853b0f6a20fc0c5870f0c3637ac1e083e1132a120426789d88e1f016449d85190a760ea41d5816d09e61ddc0c080a92cb623ac402855d08de491218ec70f13f9062e18e818b00b205e43ce81ad121e14b4336431d927621c418e882e911319fc4644871911221c44f9488983160ddc02c81790f3a06b2438c93b09a2268c18ec059127614640b6847306391c3e02c893b0a321b7c29c8957111a22dc294870f11e2016449d851910e21ddc45181a10b2a22c444484db2d02224c082946891471c3c47888a3034222c2451c8f1127613440d088a2916f23c448681a1111a1c3c49d853900b214641d583a902da1b7c3da883f116222dc26d875b2196224c08289058cba4d2a44ec8471db1223638788f1127614e402c851907560ea4a3588050aba1dec42381a1113a50dc7138463135a135c4cf470f91e2068448283ab075224ec02c946b108e14e476c870f12a60dec446490591e224ec29c80590a320eac1d4946b100a157423786df02da1ed441f88710eee0ddc48d817f03020414054890521961bcc491c65d0c36504a482c923116e0e044824923834223c2482c0591276146429c83ab075251ac402855d0dbe241248dc05912760eac1d4853928d6211c18c870e91e324ec02c851907560ea4a35880511e20fb44b048f1927614e402c851907560ea4a3588050aba21c43bb88bd81de5912448c68511bd21c602c893b0a3205b41d583a90dbe14e4279484ba41a0fa403c8e3e8fef1a9c34e80868eb701640b683ab075224ca309c347026a1504430455b8c2647e21d2c2a706060b1a0ccc739004d016602c893a82af15440ab819883ef1a149b0405990e201640cd89391235016602c81a7033625f44da8473117901664a7805913f222441d2893d0fee256438d81f71e1650ac4a985b50cde05bc29d875b0d4a20bc425855b1dc245544a888eb08c60de45cb484b91e2251c1bc884a91e305bc28a831c905f268c264899e8fef1fdc313862110291fde298866d127a50ac38d8929033620bc3fb892509b6248a417c54f0a621b840b883db07ba20bc4a58458905f066c9168507285614c4336842d085e20bc0c18437017a02e40a381030d6e1c5440a8333123a10a4049953d11e120be1b48025105e046c014493d86d222041e2840f127a50ac38d89590a9e0f744ae842f087620bc014495d8a621b840b884571297144424480b8927b220421c893d0e361bdc4ac854f07b60b1249ec621015e3c2a448c369112225642f2c71b0d421792448c891127a22061b4894b1d7e2204012493d927a22441d283a70fee44ea49ec8910f3a11ea448c8910a9e12240a384c691231a8c2a7889112b6131c283893c92b7054405c8163004924f637081710a9e14c428884870d6612fc162893d030605aa49ec025023a1a5431385bb2a1922460458891017302cc05c802881eb1c4c07a489d92b62272494c97509ae259a48ec5af0b5a21f202cc94f1252247402c81a712ee066c49e88b680b30da402c89fc923b24a44a7830b034e25dc1ba819b123924a64a7896512ba069c0cd92ab12ea0f04494899092bb253c4b2852b09b6069c08f819b255625a41e0895d124625fc2ad857492d351a4449496592ca25a429c86df034e066c4ba88b112ae156c492496592ca27cc4b4c4d113a125964b2852b023e51a24b2c96509b628043088a0492cb26543088998929f069c4a789710a761b7428b816f11d61dec1d483ab0f6e200c4afc53b0a2e0dccb30495b89ae22c24acc95913aa135c4dd495989a213244e3495787560ea40b793d91db1254e45184c91139253e0cd88ac92970144976941510f92206227887c8c231b844408610928b14dc4d149438dc2120433e961924c125061a4849e927f0e548fa493d86e624764d88473123924ee3ce89e2927311cc4d449078e6a009a3fbc98d08e226a218ec3ab074e0ea442580c90a8a0c743fb479d8f3a241a48dc8ad123626a249ac42d010d24ce100851f24bd246e1c0884a81a720e43b8820101a6432a3cec79d131a068c456891b135124c613a8029079612aa496c68b20d924ae02687c4923711c448d4929935a11c449249278e4e0c7a492c8b1123626b2491c893123625fa490d22b098d247e3a79028923b22dc42589b0917b22f44da891b86e6212a48cc5df05cd212e064884a922f0e4c00d488d8d5622323cec79d034622b2422c3c1108a1974a5096b50c36179c9344913860e532a3cec79d121e11e44c7484b874e0ea42a2884b0321243e4fe890daafe26a2485c16f07560ea42798783031d1e764fc89070352242c43883730dba05bc1d583a90a3e1edc3ce876f0ef659140708190921715144d449098f022134a0f46478a46191a483c1ab12e124160b783ab075213cc3c187770322038c0c047f7a79a1fda481c54b0e4215a2480c55127f923fe47f80cb018e2c6a47fcc4501922bb247dc5df00b923de5c28299186523d6a6792fa91e716740cc4129a7ea04a41b0957304ca0b72478c289168d08668998f8d0432)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25be1ba9629285a319a087c343021d0ad60a882b492d757c441b4969901e35aa4b3c31f0da241b205bc93b0aae02dc05e86b502d2259c4078735293247c24b3c8170f2f0a6c62240b79276066c3cb80b71635259657487b716291e5e57687b7163502de23983ed101a1d3c3cb40b1831202c405b496199ee135c679493b925e24ec4a3851519fd251e40b8cf49277066c58341b9856606e249cc0b100512456125826a916f0caca1e4849960a135c584479795ea0dd4978863106860e7415182ff158e056c408475785362bb239dc4810a4e3a6215ac147005104f64098c52820f030c18f8130818b068409940c3826204cc3958d75018604c409987df0e3e2a7c28c81a1181235fc597945107025992061c13102661ca438f872b0fbe0e7c061824b009206840628c97165a35e46bb8a9d069a4ae4669815f09d10316024824b0e521c7c062906d09d21d5c0ad40c5818a2cbc6bf8c991af6354466a40c5942a2a845338aa314b20de4a168303054e337442481e50569030e09981310e521c7c39587df034235d45998939153e146445b8b2f05d21cec28c8803100a464c3b8879710260314061891518ae3084ad2968101ee04f4083800a916f35d45998b2f116e200c39dc73b0ab924e63168d752b4635ec464c4d71ac122de8c988431026315ca168c2690e30e3ca0082e28fbf069c09947979026389c62b473b8fbe35d2099c9390262341c3cb8b2f06e622dc8c987bd127635ec4a3873b153e2cbc18f871d10e2161c6bf88c9026524ee393831f127525765798621055525661b4831f20da02f431685672619255e0fd858c8f2f068c49c47458e8a1e5a4aac67b080d254e26b8bfe92a32164043494fa3e60fb249cc9391ae902de05b8028929714c408e867f2d0e55dc0124939928e24e46838a9f12963024a2e8d4a929704c41b385191a960fb440287710c5a1464b2280a92385251e4a3873a8bcb0da42f249478262203c49c49458e361a843ae400ba5b6002a49dc2a1181124a615682f5259523c634d85c491ab18a431180868597197408282ca826304c46be43fdab6a161a1b6c80d06860ff2098c13106da06ac39d479d8bc21b1239dc93b18110db609881ab06d91c3e8e882b889df147c39d436d927204c409981a30e1e341c6bd8b2f06e606a454f88b70a3e1dec1b68839039e13ba387c1a30266341c597837303522a7c28f870f1afe1cee4188ed88e1f1c8445b858f0ef618fc3b884070c56074c46a413391e2341a098cd750e1e1e744a28947034e04c40d38a9f1296145c4a78b390fbe352c191945d15b624a439d818d06f204bc7648132929f2cbc4a48d7e92972e8c14f8c08928f0684387494598a61e7e14b8c088f3b35d44a2870f128e068402483590f3e1e740778a9f193235ecaf18e6c928f251438781a10a2e0d643ef8a9f165e251c4a4853b1afe157459c8803100a35ec8c9883905de536c3fc81cf1841252629d85170702599473680ef01c2591a4a3cc5305322e8a4a2c1a70e1d24f61a495c729091c3e3878d071aea2cbc28b85751a950ec6ae383b08e1f24e449d8c090336341c1518d75153e2e8c3878349100a20348e4874f06460d7ca8a8c9919aa571cae7493b8542341a49ccc530536341a49bc34d030124ce30d950c92532b6c0648bf4921b0f2c25748fd8f760fb2099ccbd28ba2f32098c7df0342243428b8b2f0aba2a7c40283551af6516c3b888390de2135c3fc88fd040219745de810511be2f341bc845d026204cc02c873a921b14ec486479d8a2e1e748e488051136157429d8b168f3b145c50a920b0f391e7e43181a1034e1c8c597879f1afd24961f692172ae9248e3b8918e923755ac3bd490f88ea516a486c537162d15de99b8458849309242bb490ba666517a118c2312b311d4629d8751102522c64588ada91e30a8c5d148eb8dca491a464c15f19a922de6a5940f165d1d6641085768bdb17b49b1405980b21d62005c059001515de02c85768e8b01643a2473d80b21cf2458cc0d09322fd237ac51b0cd21bd2456c52308f2240a451ce2711274f2c079488d8842177ca2a48718536314a425c0a912d91aeea3e86ba906b53cc5538a5b057120be23788448fbf11cc6a5479d8f3a2a823dbc47311ad0ece1d980e101de53123cfc3b9153d1e763fc8a588eb70ab476a470f9136352a277c7f91931006e1b3801a89db13bc27687b315520b222f6c01109190b7e1af81cf055a0b7a279c1cf05dd0eae18f820520d90ea62f6931e874f1ef441b839d0d9a09621a8c2ad0f3d0c7628f876f106e0d446f5418b878a518202cc93b075613441d489a300b203041d34059875224ec1d584d113460164279896b068e0c740c585191c7e052c4a4875b07d90ea618e870f03150e9e49d8059074e0ea43ce43ab875627ca3dac5df10951e7623987de8eb7498c24f43ab863a062c1d5870f872a24ec02c83a7075247d406089a912721f7a1d5c3ab1276274426489c287570eac00a89f887571a8c49d870f00b20d5436e893b0a3205b41d583a90f6e1d6c3b78803106e0414736855d21961bcc054846f12451c3e29a89448317062c45644f383160684456418b927614ec02c851902da0eac1d4870f03161b741aa84f30f6a1ddc41f90cb106a270a387c70f0dba062e0c589f88e1f062c49d853b00b214640b683ab0752) (ReplayFast.packedGroup 6 0x11b418687c90ee61dc43d187bf2c520c6ca5b82cb2b1113b60829588858f11cc236830d09da1dc43df962906360b1c6a144edabae350a236c4731aa90ec64f082fb8162155c17d81ac874317143a042fb800e11b428c82fb07da20143b89185020a5624236851905f60fb4402880d0e9e0e742ab83a10ab612443b895d7107214641d884ed236e35ca1d8c7712bae35bc1d88d708ab714641f6880d0e9e043c40287712bae1adc66543a188da146417d83ed100a1dc4b2280a9101a1d3c1ce83a10ab6328426b8367192a235c31691c3183d156e65084d7192a236c64943a188da146417d83ed101a1d3c1ce8ca10b0e1adc63642fb88da15440b9839d000e155c3a982fb074212042ad83a10a32208c27689431abd0e8628c83a109da135c6a444ed8a723a5481443a18a3235146ae83a12bad0bee17d85ef05f61d4c236839d0d6e247c27684d7197513b61868367068e14641b782a70b0e39743de87bf0f8602a43d087bb0c5a41b42ae865d09d9247e6a289c319850bee3a9846d0a320e7400382fb0d6e208c4a18cc50b0e1efc3b887c98f925622411c9431ab50bee41186b705f6351c1d28cc485f758e433182fb1975208e6a296391ab51d4e2368519073a32243a98c8d0a7259442ae829b054618c4401880d183a2db4421874f02b625ba3a9c39d191211b40038753191617bc4b88c888ea7135c4a18c8288db15440b9839d000e02c42ab89e313ba27ac240846d123e156e37083670a5214443a985df0e6e156c411491f890214dc3a983cf0bbe27b4a6780c113de13ac28b846915662adc48f87e493df0fb44018805108620e4b2b8ab70ff22ad24f6d615296d11b64f585ef0aae02c44f586b7090227744f18537073a27b439c893f0182430c236875293db1f943a5874f100e043c44d8a6e93d70e7405889e9952a279e26b8aac93c702c4546439d800e02c41ce84730aae2a344f188cb063d278e4f0847308de278c4228d5693cb58e46ab49e188e6321a1cec0b10aae0e740d64943a96e1b2cac4439d93c2001c4a189670a3227941f688050ee2461408295890a320fb44028771230a0414406874f021e575c1a1814d0d46279c1ba839d02d60a8cae380931741279e3558cd093cb1464b47851913c61aac3518d5f198e0bec32e94b693c7355cb1c8d42928715440b980b113c6144c28a89e506ce250c54a49e58a2615440b995d50902185c4c049e38162278454683ed101a1d3c08786ab10b527864b386a319461f6c65249dd81622972236c631079e11b24edcaf115f6235c57249d9963a2d0c46b8aee93af2c7426d8b0e876714641d949af87da26bc2ae49cd8a2e146453d40078162155c00381ac93031a9c4c049c99a0a31d4aeb8a7c92f7141cb0441879eda039480640078aae11ec4e98007029a25ec480848127a2177c4ea893f139247d439b857d07223e243018187081a45ca4bdc557000e25ec4e6849093ab05342a88919098d2736003897b0aae11ec4e6893e93a3180c2d9823a939b0d9c0a685510d5a1acc17388d5098e13dc2838707274e1ffcb04497b93a6155c23d87390d2645ec4e684db09aa35a2003c9d30aae11ec4e8897b0d46053448086a7000e0b9ca85818693a3274418f8557119527464e889d388e611d469049d18162155c23d86a30e6a05342a889d10d3a131c353899b09ee141c244845108ae02ec47987c510fe061a4e8c14d13a238b4a6648d1a9d2011c46849d18d4e48aa1e3c3c70849001e0039173080610348a688fb1f1125ee351873506ce25ea4e7c14702a20ad40e28a8a939b34e463d86651a51272649f94cf0d79271e1909334938b05d4a8e48cb8d461b444654445888a14424e1c3432bae0bfcae9497d92fa270605a8028937f4e94a0a827285cb1b8c12582e493770dccb1449b79eda085487549b58af215f42bd82b924f502de29d9496816302dc351892f01611ad615b943c81631ad405880b7017a26c435686b3102a235443e85bd136902c635a80b70a6202c40a8801726f604742a783650d5a1acc07a88d50d3e093c30c850702d6131c3c993d0936b1ab435989b391aa09ba4d8c623274e21f24d7c53b2312135c58a49ad89ae312a35ac0b70aae1ce435a49ab89ae2e7a38cc8010e311ad62a7836502e202f435a8a2d1356511431f93890c5620524d5c6b70a9e26ac19686b30d5a266c13849ab8e3250d490849a98536317a130c65d04c125d629886a712ea1d724d1c2b90b0a4d22058c365023a4dec058499f8c32021a4cec3332659266e3158625010d25f64be80288aef501c2bb4231846208624ccc67f20d92656625899389ae317a0c3c0db030e45e24c8c0032ab926362fa85fb010d25d634e86d112e923ce1c888f292f725ec930498b8d3a23524c3c3ed19f1260e21a82688c2f185c42c4981890218743fb897f87925a9a4bec1c5014d25ee31486230fed25de98093bb23ad25d646a887c816f28b405b4973856a05aa4b4c2a3158d24e612591b112122c6449c4909839e022465c40b7816e242449785150a2e35cc682829b101e3142484c0b7121234524b2c29b18c524ee49d90c09213242405b85751ab124ee41b883f23261eec4af4909816e066c59f40b7925e02dc28a85171276066c4b2853912d20a6c62089090931259628a851706ca2ca405e862d238625924b8c4d71905)) (q (ReplayFast.packedGroup 6 0x37c003835907460cac2ab85fb1f960684b0786a308f6274c0b294411116237445386d9270a0baa0b2c0db06361b6435381648bf7001c06f835903421a8c06d960f0d2e22aca20888b10b21c3c2fd87f68e1f1c3c1754697800e037c46589d30d2e229c40e4697800e037c1ac86a301b6583c34b831b8bfa0c6a46ec9b704562772455c6010d2d20761ac960f03421a8c94d86a71336317438788590c62575440e8299123e135448a469791da1b6434b85bd2a811c064c587008e1f1c3c36c4231846240e2453c6a705e108c624a90b281e7229c079821b044e42c210cc21904623dcc10e90f0900f52dc0b2c8590c3903ce45590e281bf001c351835902ca03cc1258049070a15dc06f8807251223746f791cf03c24eac13648dd84960d64a0491e8900f037c1ac860123a6024c12082850635037e1c2804904961a8c1ac92bb07aa17748e891cf0c860f4c06f86e704da02ec05a81e1056a07c4049816b0f1e25f2079c0f30ec315dc06c45c3967a37ac50c45778342001a079c5c302ca001c39488cb0d4623740d086ab0116023ca20897d09124dec0a386d51116020c175940727064cdca5b95d512e2258c20b84c709ea140429985770aba02a4403876101e5258e22a80a912c525c623985911ab223fc94e4963853223fc57688a318c503ce47f80f291bb001c2e1872903421aac44594410daa29d2222c96315d90cee135826f0676260c222488b8b0223722e1c1650c02024c12181d30d46036c18dc8590fed05963558164831b142c4b74165800e232c02185c306360d641c2888b02ca0684024824b0d460634948897100ee268c8ef833e92e322649e98a74831b001c46580430b860c6c1ac83851116059406081a10092092c39486a30cd606ecb3a855d100a4a444bb818d1293349c19f42ef8afa1614303418d82ee142c2828139098e06ec09782b5031a012c56582ef1415222e12589b9012a0114aa741658d560f541c2804904961a8caaa815102d638b40b2850511150c6e003956d06351386270877a8637155c23d831a923f30944de8c50922b2b9c8f88c3e903b5754563875114462d944a48b6686371b544e98007073e1a8c46587290b860684355944100860d6406d8859063605a446e827f103a011404a80190d4e1a743fb899b0b7e539422a8d27274523760dd8ac70ea22d8218dd44104d229d405480bb016a59d40dd82b52ab60c6a2e1c0070b860e1448a81a1123e02ec05a92910496119401488dd01121b54120491f86b2474c4b891e8922b0e14125804306b24aec1ea85dd03e2245405d80b512fa0ad43c7922302d6266c3d5931e922b092c48a80df014e074491180288b87001c1ac891f0b8601b40d0929f24e24b044d389718c4a1fda2e1c6d5123e0234044897d028e122400381a104121a8c25a855702d2040c15b82b3257a08f40e980db08f6274c1f2c859010e170c47f8fed201a3f8c1f29002923f001cab680071196155c36a891e86371574401880523261dc40be831a923f010c1ac932704860904b1b81d312e202d413282b502d60e7c3c7897d025a07d403f93fd0a0a247a3c7c1750f1d27ae0e794bd23611a5e94d8696806f00dc7ab49e393c63d2c0758f9a93c703940708f3893bb084c7b149c9a96a1804aa0870f8b7a1fda0b2c38506b24aec1ea870f23a2473c99881648e1f0e1412595552576006438749c384263d9a4d3c2710b7209aa4c9c319059925fe724842492e311ec13448eb91d6266a4b7c509134e0cfa4b1cb1b0f6e2cfa48fc7f71a4e53ca465c1a7000d185e06580c7163913b61a7834d14f5124620684031eed001e30b84ed000e02c668884d719fd001e24880b1000d1d4e1aa88ca8923155c00386a301b621643a940b18162155c24881ac91b715440a688f291af341426b8d189197138442345958a521652411c3c52b991f262398cf48f8718a440a479789ee4d6a3b9c1252b111d4e46587f70d06070436c46df81b62162333c5df0ba6109a31bc08f02d5092638982488c671a344bf44ed89da185e0588557035a001c293848102e6154430b8481024a053490783e1015e24022f7c29b05462d822add46f09e7024c9e844ed8162155c0d6855b09e613b428c85ef07da20343a7829b0aae18dc39b831f132618ca31bc4f309da0d1c28c85ef07da20343a7829b0d6e26a424f8c2a89e713b428c85ef07da2014003829b05462d844cc84f28c67313c62888db189917be3cb855b8922001a279c4f318c113b60588557035a001c05883b109230e44125937b029a47d42ce81211a1e05aa236c46d09ae284c4098a4a88db29444098a1a87630a6c527439d943e204c52a431b9432204c52742fb8a5a1a7a165ca8909ae2a3a164c2c909aa136c54b42c99502135c542424990b22052055cab309b62a1a003c00701560b2c12482fb0a320b1e1f688050ee20af6276968084930b1c67a40ab85960b1c2ab8cf501560bec28c834d07da20143b887a11072575c0c08d01015246dc681906d0c5a124432e86b7195a0a9c18195df059102ae05882c7059633d4239825705f605b428c834d07da200c402877110725a04aeb818112c602ac35189671392340c46b86f10cbe199c15e82490d5632b2124c6df06f626f43d986330c6e092217dc0b1058e29da165cc73058f02c4003839d05f611cc54683b1058e) (q (ReplayFast.packedGroup 6 0x1c040886282cb149c1e484aa8283110c2e040df800e068406c80df000e02040b28359011e022c0b3816912fa22dc1d140df82ca0b3400383590102583c0ff855701be0684305847b13a605020b2c57701b215dc1668081063e037c00383590aae278c0b280a9017602d405e8437088e11bcb0782b508f651040fa897d02ea12249bd864505ee0454ac443198586125c63442cd8102037c00382cd034203641ac83a30712024c0d381a1063e278c0b280a9089211bc62e81d3039e0bdc96794b6859b001c1ac8081034203641d1832b065a32bc166831885ef57544d7880305ee201218cc0d90aae11ec0b242cd82ce05a4044943d12f90ade6aa8c5f0c7636320e8d1791fa6495c8b941c58c2e311c0648aee82cb332407880e91e9505068839173225e086c2c486cf02c903ee16086ea8103155c00380df010203ec0d0824b06b2050444c8077256247a44d3824910d905062ab800701be020407d80c1034e01240d0838504960d6431882850e261cbc43686e120da13a48f4826d0cba16f465780a9016a06fc15a91d125621a54044807909020c6c26395390782108c2828533256a0414237833f054a05042758519038a33745308a9108d61f843f287a10f060b3418c8190838b284450f846b0fc60e0a0a0c55d1006201442187710f420e0c0be8a1f14c2264c05b40fba5760f542ee804904960d6407d872f239e21b48e8906d09d247a413686951d4232bc0f880b510a609d44b940fb8e264aea040c141056e03ec06f80070aae07440d080d90102105c0b481670116023c4be848926f6131c0e2854f09d21cba040c1a101b20d64040872f20da105436b8a75275a520ca204415a5de41b2040c0810d6e5102040c54f0dc629d420a85d30c0a18ac2d9833b08da111c05d89c512fa273c04046458dc620a2236c435086e09ba0e8c0072ada03ec00381a10b120adc0a080df08da153c0e8841702ce022c04784c7091225f20e8c1a10b1211b42ab86452b121adc08a812302c625f41ee81d08c8b068423789ab02c905063b08140867716b4af341c58666040c0e241418cde0cec2398140867719140b38169056e022c0478007034219bc07d80df0aae25f4244937b287a0ccc274872f0a9e131c20c833a8cdf191415b80fb01be001c2c081a102d216240b29589135511b62c0846c8c8b001c15b80fb01be09a40548645034e02ec05a81a1056a05ac082866f08e616446228a8d10261464999817c8cdf061c46e822d1bca0f9421185b1269d191600380fb01be16040c381a10b12059436786cd07ca4d742d78f8701ca4092306c427084616c494345f5890e112a15bc0072ada0ada27cc57d0c190ade34b82b685ef464c3b8883905ed0ade15b800701f6068406f81a709f2182c4e9833a89f319ac514851908db13e43a88ac6856f001c4e980fb01be182c38f81a1056e0cee47f901f045a403215bc1bb056e136c0b242f7abaa0cec32282f708da12647368c488b535434b5344f996be2d9c40b8aba87cb3e0c072901e856f2d743a88ac082cb2d8c3a88ac881f7001cab680fa82af121c35e40fb82ca024c0b2815702ca03ec24080070412037c25a855703420234044816702d225f495e920f07c24deca1e82b707923f6423d89d30e3e036c1f2446d8cde29421cfc06f00e64ff20b2c0fb01be155c0b286b70e5e41b435c86df0219059607d800701be155c0b2433b902627644ed943f04cb2c7c3db8b4482cb12041cf835904ca09a409c847b296e0f04ac382d329e6059408683db0bf210920b2c13904d21cbc2a78165067609040e7878684cb02ec05a82b502d609d40e883dd04c907469fe80810a9e1784b0a85f481f703ec0e8815782a602340ab41d181f61a9c35b80db10b21ac435c80870bfe13e207dc0fb01261a9a07dc0fb000e037c35381a703a205ac082846d0e3e41b4296862d01b62164a3193270bf21a7a236c007034211bc06f95d5135e200c40291930ee25754236817f04020c64a83940f102631220e8c151028e16a40e8897c8d4f03ec34bc55708f519be52987f9148d191643b8e6d126e2be22fdc6b1010d16a6121823b0bf2486227cc1d304850e760e7887084cb42dc1ce41f587ba02020abc08909f103ee003839f01be0d642ab81570b5202ec05a8093056a099407d83dd03ea020207dc265012602d405d82b502d625f4322817501f61adca7982fd0e5e199c35886e10a5a021c0f488790bfe25fa132c093016a02ec15a816b017a09941ee8e2d0846199c98881cf089e21643ff8e7a84cb02ec4be92bd0476000c132878e8b53055c049826882b305642d44157800e0e7c06f855713a6055c2fd80410112059c0b4897d09124deca1e82b327a2131c2a7872f28c641b22fdc35927a20234044816702d225f4244943d098e0ccc27a8501137e114a2fad06d0e5d055e06f8269015202ec05a80bd0592055c28c82b5135e05ac40281052a8d0e766fc839c89f305a42d4897c873b2744120431b848208ec2d9927c85ef0e747368181069a32a20b2c54f257a42dc17b40df800e0d6406f95c5000e059406f835907460cb435180db0d4e19ec3ae84f90e0219bc37e899e82cb037c00383592c1e1a8c1d181a10656036c2fd8fcb02ca0c6ca20888b0d2e17d440346978db229d4175808f27050c6e1ac86a301b6583c42c89c882cb) (ReplayFast.packedGroup 6 0x13c29b81a7000e1a8c13e45378a6e1c2400381a704f914de59f81a70a9e004c4e889d9137e274c4eb8537139e157440284810a4e1ebc50c49d98ee6273a4e8c0070f6f2744570427d84fa2b5c3db8ae293a32874a2e8b1e84fb09f42c8945b14221edc50f49cf9676135c59249c9a7da211a4aacbf909ae2fca06fc35f01bd13861aa84e089ab25546b884d51a81270e60c84d7180d26fe28b8519143926f656f84d715b126be28b85151ad526b66a186db1ad9252e1b0867f110e189c3d0c6210fed1af655684d70b2a2a5234cc7a1160d11ae611830588d6013c182869915da318c4d686bd06ae041c4a589af113b1d6c44e49afaa1e30aa4a5c10706ae13240d3894b14960ab47e546bd95da1af45d9853b12de516a4d6c8f718c11af60d38a4e8d330c1423583498e461a62182c6bd08d60e0c18289b706be1ba400385570e6a248c6254305809e11ac35e838315da30c408384c91896049434287b10d4a30ac1a4853b026a0c142234995824205aa4a5ca552a1e2922182c30516c11af6027855707061af40d6846b0d0a04943d8894b18660a8c5b246bd809e493c1c1800708d6252c62a446b88d6265402789ad15de0d5c35e8c4d034e29444de8bb5020e14ec28b89af099e15744178c3a937b14eca2d846f08ea211461d46bd8d7a26de2648106935f200c40291931daa4dbc1568c2c8d7b069c35e49ad932a26b437484db135e134409849af8ee630e24d5c04f249d0166030805902fd268e0838382932b318462f84d1132a165406187fa932715d4623446b9346317c2688c52809f11ac02781a1186123de296870e8d7b294435e8c4688d711ac02781a118e5196e32d82b8906b1b8c0b993f9049e20d2400d45d191911ae0d089af009e11ac4c9439d86be0e72235c9ab02661344400846b1a2120064db819b135604cc29a855710021f2453b85190aba23dc402480186be1ce440048f7824a1a149f687b111ed26de4d5813309a234444d58133033611ac95b8535099229cc6798d0308e64fb4b3749af83420e0a4d5c1a11347001c1c1499d83ae57a2499ce6d1bd602a44994801872a05cc86188010bb2093c35d499999d613442678cf09327013c0d089771a29264626b8cb2931713246a141f783ee33ba4c1c4c909a22a5a4bfc1931ff125de3db8cf48ecb20e43b883551cda080437980a9020a186c3b2497386be248a126c52d0c5a21820f1c24d014d013e14d804f03c6041c4b8c4d118bd25be2398c4492c71344083495d8a2e146452f495b88e62a324aac4db09ae34ba4a2c2a1180124d62678519150924c660184d517d91bae29c86ea9203146428a8a968ab705342ad8900917b305ca2f8ab2809f078c027829b1332308a027c29b009e308a3a9c7711179013e02782ab0336001c083875329860a8c5b094e3099e180461c475386be0e5c2ab8c61149e318c39a8c2b1246486c3a98c4a92471a147e596890db20ac4ae4491f88e6355a235c39508d524562bf828a91db149c498421d843a3fc2465c61b29bd22de22a9245079224d2455c011001a0582453d3bd023e201e1b5833e8923229c2488806914f0ffc204840b1ef1222e7c183f91ef922162ec808690f31afcb0a85df12012076294881c8c9b0c8c32642b385660454a054877855a21ceb17935c90e31f8c086486186c65a1c4394583ac2225720dac39703690e8638d961107421a6c2e28253010d0e862c18406836b21840da8c9c81eb0da429886ad0d6603d41d0825310db189c17d404b86d214c4a17804a87a70ccc15883d290cf094426248658bae1092414c71b105121868e6830d174d19be08981210051188e38d8e870c4619ba414c94509ea511431f866e8f671de49b74613860e184a0dac31116e106ce0d981b50f65076e0ed80288eab0dd43aa9420904b148425647af86aa1eba365c1cf236227ac365838e87c70f8c970481f8ace44a240ec3670e0e568cae042d185a25702314c3670c5216bc3834807a28a10147c147e586ce18a444743e387c61f920dcc24b071606e23f8c82d10cd1f962ed930105191f8e21485d50845016607b8058842f198c18682168fc3145c65f47cf84a200a23d0c29515b919ee9b78bc688d70d7c371871b0cfe3a1c33d862308d51c06128870085570ab41c6817306be53cc155478f86660c94170478b991e0ddc650478383f622623bad54910050aaea7882aa8ec3486c58144fb8a6a14dc6a6433d89f60cf41d643a786920dd447383a68e1f1ca4412470187164a9237ec9c500511bae29b8bfc8dbf05b43ba94508d4f34b4aeb8c7e84fb14dc29c8b2084f71a9c13e827b20051af6a2e8bb48d4f441413c90228c270de4309438383c60e0a34bc8a70c150b5616a89908cdf1c6c4aa463b86be267230bc14712b504a619981288b8316b48ea42338466221220ac6cf082913b61a184ec820f001c083457784963a82275c6d3103d089678d8224840f01d4103446d86aa1f3a235c71b0f15085e1a38216888f0dcc430438786de0e1a20ac2270fe10f561c888648527089c14943ad86be0eb21c1cc31052e2f7a18dc4312cb9078e14d804f85422eca025c1e3009e012c01242f7856a01e426342cd92de191206fc8051072037a10ac2cd21e208547b942cd8456270a0ffd37b0f2507d6b3e800881bf50144914081845e0884871400781be)))) (q (q (ReplayFast.packedGroup 6 0xe440b984c50a7a094435d41bd86c6174c0de89ec8ab738fc1b1839113ea1a2433b85c52bd514b62648d2a89f7155c0d080310682015462183d51c7e058c27d852d0e72430c2e286790cae0f82296c20907aa38fc0b181490aae0d0402a8c43072205cc900951105c61e3c262873921864a5c296886b051114b62ab852d26c6274c23d9173229a45847148f888a5b1094213844313b113ee01883d51c7e058c02a834118860e447ad86af0f1e19442e2828c87ab033c068866f2b090d06156814b029e38fcac280cf0cdd0c960a592cb050a1ce486142d7aa321b02120c5c51229074615687a8822728941838a268063066c01882410342155c089816903a20f541208031055a54540d0811303a206dc35595a10682197409984c92baa1b4440288390de235aa0e8c2ad2a2a05a40a592cb03f6155c39981d105c601149e3818b260507460b482ad02964b2c0fd81730aae08cc328936511ea062c31b82e7050a010402383cd09d611ec4e988d103a1044e01882ad029654540a7824103420e440b982d70d5606dc09995d502d6041408981210cde23cc2ce82510a0624a41a0828f0c620c9426486d0864b5754401880510861dc4385817f15350b5e018814b034201540b5812513f501560a68995031500c602a82410342155c16b8325006205a41eac2e31e021cd436c4031aa2225fc09986c702e6155c29694b510fe1b6407693f12566274c23d917922f63e248b085cb09921d0c01890970012064c435828c864b0b5c4bf832502d20b8c02284fa864b0b5c4bf832509f652f4171811325660f5227dc9a303bd0c9616b8121064a0e440b595850d5d0b5e02a82410342197434284fb0e0604cc26784c90ab6024c300824303aa0e440b9800305ae489c16d833f10ce05aa381c14d0316048438144fb8482015434295d50cba06842ab84fb026613243688803100a210c41c87cf2196096453947cf999e486c6b946d187da33cc1508bf28ab734d454093f717cd14b62ab873489f70e440a691f50316048431b816b13aa4cec02384f70a0e0b2623d845280ab0b2402a95110d7e062e9bd88da80ab0b2412081a10ab604cc27d87cf2a120494268886500aa1b44411818b0aba11bc29689d2904754242628029011251ba0c5c9d90152208a02ac24110ca049427d81a10266003404683cb00aa02a4411855d08de062c4e948658a2e146455948239006210c4f88ab5243629b23e7c2410592156c0d089fa8cd70754411455b8ab65532164c2c90cd60494a64466b834227ec1648391029a47d49bd88db07a704840b586372b220b8a164c1a1059211bc1e99509024a268429687cf0cd514b61e095872bca13fcb36946102ce023c47943d384820684ab089fb072215440a691f526f6236c090852c8593068412082c913420494a8483d28f9f0a8c4cc43d3826613ec44e85570e6613442678d3907220f04ac384ff07a623cc2ce81490f9d0f4e1e9808f042a4db4432489d837622742ae49a1aa1204ac46d452d8c6e0b9c0ab42c983420b244fd43d3801a023c9a48214859306841c8814d23ea4dec06780d111b619bc31b82c884831b841b18241055a052c0a79381259609440fd866f13d90906296867f07a654441b18887134218842bd82409343542474e89a10da223cc22789d9098909060d0897f026613242678241237e33a2120d51112fe0e440b980930c0209044f5811302861f2a1e9c52d0cfe0d8c1c8857b2b72221c15783d3019e03442ce866f05c60114ac2497f8aa205349bd88f302425774171489d901a1d3c4028771113a25fa4fdc13319f6134426482a1180508be4fd8f6d045e44a24fdc22d04563e0a4bfcb4d169628842c38b5489ab2f6426b8be085930b2426a94750a325a3a44ed45f0542289a296c6bf0aa205349bd88f3024214b4381c08d02d514b60d0855126f6053447981210aae1cdc1b1852d0e0a1c0c310867704c622741c894390bb20a2a44ec3332b3a05aa439cbd128ba330a436ca1f28a22b8a416c357113915fe359857e904f1784a9e457f87261c4c356857e8af715e42bd886c8c8746043214241848227ac0f8808700520944a3e47fd8e261d7c43947f18fe220b441387fc89f714e427d46d192fe1672341c6830da2171486149f98e46276a454c4f7282115fe2bf94928103020445449f7851a0a242e8857e864b0ccc19295b093eb55543e783332b611f3e3e79554933b0ccc4ce857e93e702fc22c45f98bf217fc04349f1900a1dc440188430a3251447368bd32436306a4f7c3330562171414549ed872205cc998826305c127ae0f985f9048112ce98784b3051927760f9919882af055c26349db86ae57124ecc251014d04ae240812a93a32ac460a89ada8ba35624d1c57d0af21b123cfc71f0ff5004e083846b00261e7a29bca4109ae28ea13ec4db17cd004e027846b134609f40d38557002614dc4d6873b0ee61cbc06c89d308f6031c81349ad800e57544e889ad06fa14ec47f81910ef613843b8945f182514de4d1827d08d6069c009800711ee165429b84d7135914de14b8c10802711ac027854f00261a8c37180070aae03644ec84810a4e04943b984ad0a6e483c4e9847b085a12740638e1493b357544e889d713b2350ca2e8c0093b3138440949d79b16135c6b549d192b61d4229bc4810c66205213ec9a308d6) (q (ReplayFast.packedGroup 6 0x14de40b8a388a5b14ec1d983cd0d4604c42648bd9180a0d5c08c8bf30aba02dc40283790eb62f2a1e6cc15102e2fda131c263079a1a8c09884fb89922a521e6c21904c657541d1cab105af205c5464263a8ba098c351898b0261098e10c95d528a21dbc4218ed913a108660188a1900620f340ddd45d163502ae0f79630808b011405581bb024a568c34595fb05c506ee02280ab0dc20d8c13180310376011405586e106c6098c16b8219120214b42524219808a02ac370836304c60b5c10c86bd09ae300428c84fa8433086412d83a313062a821d1d45f0ede464c6bd936f19bd096e1ea8c0a84331344464421589aa0ecc29b41bb823a00949db832b066606ea094c46f108a274a055c0450062062c094818b024a08641d1853b042a096ca64865d0ab604c42bf853b0b0a1dcc0554585a8b611d4a2e87731a4915fe28b967927ee20fc3dd83ed0aba11d43b98a7e8ab71344432855b117a481c672455bacf24fdc41b897914d90e8e10c818b024a00c4a64865d137e1edcb3c93f7107e23f450842198316086410a825b074514f62688a41182e2f443d990ca874714f425984d109b60e8c098453d8a2e146452143a387462fec4928bd287470e8c51c894317c90e8e05b83ed06f20e8c40244b390ca2fe44928bd08433062c01889bf141a2b8410c8341900a07461f68ad68317062c022803109660d0429e81a7256e07441bc80b712c114f60d3884889670b5c10a825b0966575427d84d70a5b355405b945d06f229b227dcd43016e51741bc8a6489675754252c3d306f202dc4aa427d9262135c13e43d58992134460143d39796135c5e8425b86ae096c02242d7806226f414f82d6874720e451b83a321950f360188adc843320e410c83a38cba1d921a0c11d06c20ab4ace42afaaea2a32131c2ad045e567212dc2ad2b4108668659679141904a69fa87cd02520ab419581bbaa8626e4958418b83160a8c10c81bb0ae9086615182a1169d0856018924e83170e5c0c541df94c6517465540b788e6032405b41d1932232b20c5c0311571058609a844681034db49a485d7084d01160188557008a020408e81ad070a0e8c2ab8031010208643708045045e058c0c581d102c2077c3f48a7483bf4db47fa81fd02ae50e4b0a84f5056252ca0b0c5570062020408e82190dc20114117812503a2098c0614081831608640e8855702d605840d380250a621cdc3e68861042a0ab44c2807b010105862ab8031035a05ac0188557008a08640c5825b02c205440e883d32b2612cc94381de84b70e1437082ad029e505c99288772a6a19dc53a801d12ad062e10c86e10aae00c402281d104b6049411782d70b12160446c88032326210c76c818a84b708640e8816b0062096c1578595025e0b5c2c4858111b211744018b7f2326569216bcac309ae2b22157c55700620aba12dc16b0aae0114156814f076e4c940a98f1710ee0b5c2ef920c8433155c018804503a208641c2825a864b360459184c909a2543c66642639b022c8c4c184d12a1e21ca0efc38525120354ab781df04a21d7caa586d68433098c10c4081a692175c04042af808a0586455956f06560abc0b042638aae00c402282630716155c0e8825a85af10945c54263855a155c0188045035a0474ab9944e845f0ab40a781bd0cdd0746018855703a224441c981ad023a009429887cd06660ac413141d180620c940d381d1024a0d0416b8557008a0e4c1d183cd0d6608bc9b687fd14e908be1928031034e074409283930aae01141d183cd0d660d043fe822e879b04c41c7c4c909a235a2117c22f29161b5a1a0ca2f0b022e7c26b834083a305ac19282d70aae00c40228393079a0744b2581610d6605441c793492b2629d20b0c8ab02c255bca9c807b26a1074616b8325079a155c0188045072607441e9ca750dae08bc9b6948a879b069c2ab8031008a28bc2c0834109ae2e7c2688131090218cc1c7c3930afe0e8a1a0d18928b62d52192c2d7043300c42ab8739035a04740b59595025e0c947ad8218864b16040dd881108ba2ae216bc5570062011437182ad029e06f433794172a6a4edc16b8677004a17140d688f90a0a129216bc55700620ab40a780450dc606f43379535264a505c16b867901aa17141c986e3003a255c14642d790ee1adc156814f0dc606f433793251e2e505cab0920d084a08bc5c542639bde190431f85c504c6560c34f422f8aae274c23d822e84b71cbc1d141d1ab2618149a7858513de4cfa0dec1770e01062e5668b7f2aea2e6a022c3611c3d00c61c88031008a1a9402a818b019e034433782e30f1e06f478086d90d421c4c429828a837b011401883d50317015435283911c7e05240b1878f2aaa5494478828e80ab19cc3414045833600c402a94570342155ca8280cf037a19bc1b181d1008a024c046818b104604cc26884cf0a5901161b180cf28ae0e445bd959d0c9e27bc022868905c506f6018805528ae033c33781bd029a062c31b808d0082011c9e889d507a60f3490085b52a1906f6018805528ae033c33781bd04b6023462184c50b3a208c3cc92010d821e3ca8c41bd80620154a2b80cf0cde06f462193c705c60e3c32882d6837b06840188557055a0c9202ac03109f60d0402a83d51c7e050c0a4855b1c7e058c1b18c432b1606f429e951113ba098a29ec1490286) (ReplayFast.packedGroup 6 0x2ac0188013096a0d5c7e584c9094a30144168a3a82bb057415d8031009e155c0d683490155057615d803100263054a878bce824f02ac15d8031002612d41828127023a069caa98889052e0a6c1574127857600c44d580f591ee02ae15d8031009e02ac131801281570aec018801309a202ac182829b1a2102ae09380ab0576069c018801309a221941ab830506fa0494247853502de5a2432e815d01ea2accb3c877929a5057660b8a4106aa0574865416f834e1344432837d02de03d405b8a8e82df1344267853d120a2fb2093c2bb00620c1414b816f057600c400984b5060a0a6c093416f857602ac1db868b00620c141be8125002614d426894c903aa063c3bd87710576069c01880130af615fa07ac90b29a502ae05580b3857600c414b830481570aec01883d50025011615d8031009e2b72018c031008a03d40c581b2808b00c42ab81791baa00c405980450d0a049407a80ab11be2c1a055c1790156155c01880b3008a077c39d81310a6a146407a8b0713f2096c401880510861dc4296921b10d902ae2ab8031016601140ef873b026214d407a812515a622444fc825b15a21dd459f4045808a0a840b7404582de0e5c02281910265011601880b301ea05bc0eb8555008a02ac1508ae1141a51e4568851704c253820ebc04502de03d4059812500621a2c3fd8ed12a521e3c2aa81d705620cac1cb85570e6e171450c8def27e915560b78397006249420b7c03101ea05bc0d9cb07034e28620b7c16f01ea00c40d9813104c7134459d419181ea00c40c841b382de03d405980310ff6030c29a81910b22516a0c8c4d115bd05be0598595008a03d40188557160e276c131872e82bb20dc41f91930e9a057202cc77100b105760c78059a3261b740b7819103660162093cbe109a22f6a07ac0b3024a03d4093868502ba069c772953306c314ec10c827d0aba145c68982a1182509f63ef880323260d820aec0f50166049c39d81310a76057412dc1250d0a08642ae84cf2696593a10cd34b13a5057601885571baa02cc09381b70d0a04940ae86a506a2237c68a415d81ea02cc09381b70e7604c4401919326de2014092852d043227e40ae8bd483ab04bcb10880882bb0e141ab884323261e940ae81f304b5049e02281d504fa0a8405980f5008a075413e8127106e15543ef857f89a230422aad4e10cba0964609427d834e09f43ef83d389a23442093d1930166049402281d5024e09f43ef8361a6de2042093c361024e000c99241d5808a03d405981250062155c1e9855511c61cbc39c835704c604c42bf9325037a0ab47ea814f03a915fe2688cdf26de1dec3b8857ba8be2ab22aac0310aa90f4e02280f5016600c42ab8c1109a204c40d6826307a515564ed924e8a5b1dc4a2f885a87a703d429642638dc60494240854f04c6483c30d802d0895098e09283570d66096c131952905c2596c0eb82b10b8a267a131c3930d1a19e42e2808705164f5c30c81f12459096e4ce86790f1d03d60598ed10d1604943c780f527ea0cacad187fb00624eac6f740f5816600c42ab80f503bf0ddc0d640f5816614ec018855703be375407a41df8b2a1fec06182632a2e134449a855c81eb03d402280b30d1654a4092878f1da20cac15881d70b2a1fec06183b72b46200c8c9936f0c42021c0f9940319c61e7c0ef40f5816616543fd80c30a7603d4401825b04c7545c4e9425b89a2157428c8a4081eb02cc768832b0d1604943c78595076e464c10c936f0f3e1e945ea40b3806202cc07a818b85422b72093c361055a3f540de814f024e00a207ac0b3031600c40d38b06816703d4150818b01661f7c2648c008167062c08e937b06c209f405940f5831603d412d81a70d461f7c0c4c4c919fd02cea29852f2ade06241958333016602e415a89b902d5096e07a85570062062c12d81a7256e098a13ed37b023a0d84a29852f031202cc05c82b507a5098e4a38d1484b704742989553004a2334b43843d129615543ca40f58af603d415082630aea255207ac57b04fa0a840c580f504b515ee0c581a7016113564019193064b544c5fb427d831613540d3827d006201140998351064913560c5811d06c24dec022852f031202e40a883d3811205aa13ec27d0316069c15088d684fb062c08e825b04fa011404981a702d61354097815323060f4c3c0884d285a270a131c5170a2a30120c5c03104c62b74131818b147d129660384c918190d8e5ec84c917b5062e0c584a504c60d8c1d98bde894b098c60884d71801096e1ea895304b50abeb348be284c700c4131818b055e15ec59284c9165d0e8e473876e86c70e143948996855f00c44e782638316098c15789e906c62ac442d950f0af62a7a1b1c3630dc208bc44442af87660abc54a82af04c60b2e28a83a2855f098c1658519055e35b2165c18b094a0b2a2bdc67f06c615ec3d08886894b14eca2d88f70f910b2e28c826309ae3634157d5a728a102ae1c580aa84c7062c0188557035a1c7c4ed42198cf62f6a0eac1d5005108568c982af10b5062e10c95d504c6062c16583d5042a04c41c280ab09490b2e16582630a5b00c42ab872f13b606b2165c2630a5a260c09886b70432575416580b706f2216a296c2630a5a275a2adc4d71b1514b6a2e93f71aaa19846a1426384325754131852d1476132451e86a3148a))) (q (ReplayFast.packedGroup 6 0x96432e94e126962b6c2678ad482df03440e8811f054200440ea825304c2096c009816f0f7a464ca898bc117f60974608425b8022034415081d1023e094c13083730aae1cdca1581610266096c3de91931086544cb418d5884c3004c5678ae315be2314099958909b62b52129c0d1054207440ea830b048e05bc3de88431db230520b7c0131782304c087895f232205ba123c01115b9075ea8981d683a30a84008825304c2074412381d104c605e4600893b1825098e1d0838283a30744130c80323260c9456e424784c2091c3de426186e6096e12d8178848f14ec8c9824684b758a4608425380220a840ea81d10026094c8c987810f7a213412d83431781096ea42816f05fe05e2129c011054207540e8853b048f544c10cc1190a8e2fca0e8cad90a2a07420eac2a10022200c406874f03aa2b720ebcbbb2c522fe20eac2a1002607540878bc083ab210c150816f85460e0c5a98c1501fe2f3a0b0c11f06024aaa0a2c3212819050e2688132823b051415940ffa86e18c447740d18022493a02dc17700b5033e268816e818b0bfc0b0405785462e3a008c1a1023a00440cd80130aae03143518057127d03161c180130286004408e85570f6a0dac1ca85530dc6031471f80cf01a209d407f81b3259a484c907814d090a003c96841b38b3e16920a1c38300221ed42a9811d028638fc06780d104ea03fc34386750b8a094c08685d303660f04ac38425090a1e4a0d9c0110aa604740a18e3f01a2033c13a80ff0d0e19d42e28253021a004c86183130aae11ec0d983cb0b3a539c1999518836725ec907414380221b8c2a98173023a149c00a814b1886562c0a4814300b6141c45f85e1090617140c9828c829b543490740ff8a4e12b42578485079623ca062c52702e605240a180ff00b64cc419f850704a209d426283cb095e1e1cac0896d08a201048d340b382c6048c08a88f280b7149c288842f11d9015e02d8057090215440a684c713aa01e406b94b7085e0274909896c80b712042a8814d098e0e448fa89d500f2033c0d94057890215440a684c70bbe05cc3709241085a0434a5b96a713aa112ca7e8321110d00460d0811d002202cc2938013026615440a68481098e015ca6782b313aa01e41e09587296e23b402d85eb259e10bc6e24057823a00440998551029a120426380b30a4e05cc43c8057296e5a9c86a89d527a24d5c219826881670314055c52702e615440a68481098e2604373842d21a900460cd80b300220684055811d02960acc2ab800f070616740ea8cf528ba2f7a0eac2a1054657f45a9400f8a4e003c0068123079623b40b585070082023c16440ab8156216a093c3ed198102ae660945d179d004600881a10a6a02ac09389d1008a1f22093c51928b61574406874f021e2f7a055c5190026049c1bd89e11d4900460088013034202ac2688ab5008a29e20d9c2752b0d00460d08383023a06cc0d082e90026155c10c873506d6075433886810022075c0d085570e6a0ba425a811d048e23cc08a848504b5091e0d085570e6a0e4417484b5023a05cc00984ff048e096eac3847b13a61e74a4e42478a0614041b5852705a6129c453933104a218bc4f941d7a8960e440b981930292050c0b384c52766094499895550c3a17dc1214011823a1a0433883910a4e05cc0098557001e0044006812307964ecc47691c12662141c2c6862f2a1a1144020847b131a177c1e341d5823a004c0ea81d7048e047429380130aae12a477f83c108f6274cb514219823a06cc009867d03aa075c10c824789fe12144794219823a19f40d0852709520f0426791bf14e1075e0ea81a10326058c26289d9095e4d2c10c8eff0886002407d81d72259077e12f912a83af0bfc2678a7083ab048c48641b3802629720b7c4cf1a7104760cd811d02de06cc0d08bd8836704740b781a103ae29ca0b7c945023b04740d980b302de135c0d086a319ee51745f0416f816606cc08e85150d4605bcaeb8771100a0fb4150895482f3004c5e0411d83aa05e408e81a117b2075ea2e8cf283ab04744a24179823a05e40d08a7282f304741508a3a823b14540598179023a14e40ea95d70ee220142ae81a10f91075600981a1176e517463741b383421324099411d802604743b888050a2a06844c34179816605e40d941b788e65a3a0d9c515002604743b8880507da06461508bfc82f305bc1d195d682df004c0aec2a11781049e009880117890476aeb8ebb178903d6452810e8167068453b82a1147d02ae52b82a11469011690d918b021d00c69e382e280270aec018804f015602cc00985130a2e0114a568ae1137e069c1508b0a808b004c28a85190a2e144c05980ab057600c4027830504ca1c3c07a8a190616011207aca0d06162b62022c2951609004e15d8031002602cc027811c80270d5c0558b3906ae0aec0188305008a091c05980ab009e03d400981a71f962cf450c82a50dba0d4c59f837f0dbd004e15d803100261324059804f1649047634c8304808b0114059c16f02ba0aec059811d024e02ac0188013096a05e415d8013060a0a540c4416f82ba0aec01880130166047409380ab096a0c140b781798d0a3b941b0416f85360d8a0aec1a7016702cc055815d0d4a057409382bb006202ac009816f099e13242ab873518021a140db94b517d505be15681270576) (q (ReplayFast.packedGroup 6 0xabe157814316820ecc55982b30a2a24bc6b742b38aea356a0a1c0cf000e050a157c0cf000e04cc2688d1682330e2415286410f05033e00881190092244400883591672069c08c80cf0022278400381310a6a25742ae8805055e0d648e48a5c855f00440038131019e134465340cf834e0464067871f10c60042067c01106b22ce406742a584960d648f4967f11d5033e008810705761344067838f10ca3554556894f037509d60838010823309d438f831f02310a5644d8b1a84fb154c41a42758342069c008827506b22ce40038971026109d613a851704fa256c3a88a1884fb004413a8007026214d428b835504fa16442ae88050ee220e4736817f0b86432c05481050c3619742ab8c85016109f628b837d0ea2204c05b846f13a613844228d4284eb31845578b3d0a32247c3a84265aaea544c65a42638192224caba42618992341212ec52b27dd094e67f84c91a0d091e23596391895042e6b6810b194908866a19639190d08569f6877a83c7329463983fd18d907561a688052736203202cc0590f7d0746639858718d9016e02d88ec8123024433541b986660b4209ec57d1029049e0ba81b88203040432d4015816a078a008c119048e04c4008822103a2146400a813d034e049c00982150d461adc2598253128652dcac48bc317f62f4c32e8105069a0752129cbe5124a2f22123c0110a7604640e88519027a149c093801304ba0f0412988050ee220e413081bb048e2f0a0ddc3c12d0224dc08280a903764d2c2da814c84c3049c09e81d10232004429d825d04a60f04130821484a7146412942618a32149c401880523261dc441c936f048e1a945e9425d842a046411081d10a32005409380130aae2ee45f28bef07da11cc268880517da571c39196a884b721141e0846f0aba20143b88839048d085600881190442074428c813d024e09741e0853b0a320854129c55d07da11bc4228bfa842b149c401880523261dc441c824704290046008812715b9046600a822103a204f42938011024e004c1298bc1023219b4604411984b614ec28c811904ba1574401880523261dc415e88b084bb2f9440b8bf084b714640098acf15ae2b6c1638ad484a7049c09e801506ee15fa110c1d1002a069c00881270442094c12d813104ba098435b84db0965098628c84db17f2205c60c425d89b62b7a12dc1d10a320044093825b079a2b7212dc253044204f42938015024e19b426d8c0a84a70884093857e844304f400a837703a214642938011024e133c09886a30dd6088423a855c8443200c402919308da085457042198152186c635421597f6126460d41d1824e00540d38a3e83774d2cac384830d21049e09381bb042a04f410c853b28ba516c4178d56824f06ec10a851903a204f429d80150442094c4d6945d28be516c3b787712326210c4028813285a0a7c0938c452c061602129c5270cda51742688d4a842b094c12d86e903a206ec00a81a70026297455684d1287e04c441b86b70429096e00a81a704a62abc0e8813d002a069c294866d09f9094e0dd8015034e094c12cd57f1519094e00a81a71561075618182a7142e55d20e8c1bb03a204f410c853b03aa20bca2d424792661eba0eac015027a07441bb945d1aad07460dd8015027a069c0ea8ab103a2145c54680b706f21a9442d41d5802a069c0dd81d50a2e0b5a10cc247043251746904247837614ec4878219802a069c54182190a2e00540dd853b034e004c52e8475172a1574558880510721fe4b3c8aad0cba1c8c43f4219802a069c541801503aa136c0d38aac83ab005409e81d1834e0ddc557413d827a30040bcc179027a135c608417983a204f40bc86a3099230220bcc13d03aa05e460a82470a2a205c29d95d70ee2201410c42478a2a14da0eac13d002a069c0088013159e145450695d70ee20d0209ec015034e04f20e8c1a7002904f609e8a9528ba350a09ec015034e04f40e881d5048e58e42ad424783a2279a0eac01303a9074609e81d10d46132409841d1827a0744123945d13c9091e165824683a3004c0e842478026004409e8af500222864b1c8b3c827b00540d3813d09ae2ab4110d45d1aa9075626b8ca0827b00540d381bb0442075428a824728a21dbc26491930279091e2648a9e84430054394961283ab1ca41ae96110f421c120e8ca5d28ba321a0ddc015034e00440dd8a1882df032441d4165857216320b0cb430ec22cc2068c22304423e0a058c4c9164900560b086e301a205c40e8854f002a047c240924102ca10b440a4015802a02c40b792b707da33d2058c01501a207440b086110d4602c20e8c01502de075c0998161002a098c1e9416f9006058400a801102de464c67a8b072aea1adc658416f802200540998b0702c2034413e84d10d4a34420b0c01502de05846898d150a2e251a0b0c55703a21cdc00a80d1285602c468881610285074600a81d503a2075e689889b19e907560b7801501a20c2c67f8d150a2a251a0e8c16f002a200c8c98d15093233d20b7c011160e0056150801503aa075c12980d1054207440b780150c2215fc09941d786e6004c401880d23261d3c0eb41d58542091a00ac1d503a205bc00a82a104a7304c44d8bf683ab075415084d483ab07440b780150542004457081d511362b5a0eac2a1002207440b7801515c2034408f88051072) (ReplayFast.packedGroup 6 0x1ba439a84d1019e25cc6c6417380aa363c0b0c0110026013c02480550aae0932094c35f05564e040a58f912af1041e0088013009e012408340b78dc2049c0a14011802205cc05b82750a6a058409484cf18f5004605b8ca302e6004413a848f016e13443c54011816e328c00881bd02e702dc1638c8e82c302dc0588a5c8253149c28c825a816f0584027801104ea14d426484cf016e14640bc812906b206840c483b9239220142ae889b08de05cc6a14189967a013c1c285192a1e3bb466e876f19c207ec49b80a9054904a60b080b702f2004400381b30a3209d4264853503120dd40ea855d113604a46a1418984ea133c129818919dd06de1518b928367146468981b71aad05e60bc80b704ea133c02a80cf1a7a0626293851904ea14d412d417982c201546c740b782c202dc0c481790342145c13a85350162256c0d94179831202c40bc895b0fb506ce2ae88031dda28620c4c0b1155d05860d9835d009e0e14b1681bb04ea13440d9804f0022001c02a818903a6146431691e9034202a449b876f10863bb40b041d384ea02c4536950f0342286a0ddc1b3009e0044125800700aa3364274927902b506ce0d98967002106ce13a8011037a0e3a0c4c0551b1905e60588a76820f02c492740b7837602c60cd80b7055e02c205bc1a7055e062413a82af019e543c40882750022013c0af84c901670a8c5cf404f84ea02dc0d080b702f202cc0d98535020e013c00881bd03a60dd44b78a4f0a320b2c63040b3820e02ca0e9c107186106ce08384c91895041e0d98107053625da0dec0550aae0eaa083c0b703420a6c083817900aa02dc0278a7d0dd20862083c29b016e041c0d0801100aa155c1d58d1a820f06cc08341bb80aa2ac2083c011020e015413041b3834202da0bcc19b016f015405b844482e7211458840b1802202c408340b7816e05cc13a84c9189605e46308517102e31120bcc4d118be58ec0084173816e02ca07ac2b30f5d02de05b80c7253902de02a80b70a32145455882af1ad902de1be8055016e3562067c0551ada26dc0bc40b398c6015606786e30aae03d41c980b3002653641af824b000e050c0dd805503761b8c07a80b300260e4ca6c8143019e041c0d98173145a075c0de83b3026a2abc4ad851708b906f614a8b3c82e70d7c401880502e6464c41c81cf12724c7c9b7861b0b8506ee05980130c46041c496838e8367216c58083b3196105ce401919326de05264b48b0680ab05cc2a9947d03660154a6a859d11e605240b187b113e906ce39c90c3188607620a1c35f037a08bc1569325029e076a059c01101ea02cc08385350376328c28b81b314ba050c4f0855d100a20e43f0861b27161dc473680a9101a1d3c06781d318da07441c38ca116e607dc13741d381ea02cc08385350376328c28b81b314ba050c4f0855d100a20e43f0861b27161dc473680a904de137415181d316e506ce05981bb1946145c0d9814283ef074c20341bb802203d41d080b3020e134465041b383362bd42ba8c868287033c0598c7281eb02cc235829b04ea12d415c80b3019e31cc26781f704a502ce00881070a6a06ec05982bb0aae0af41a1827d0286146412386a501ea132411081b302521574402877110725a0449b86f3020a02a4168422185760884665889b06de075207acd5701ea3382123c1430a320aec059801104fa0d0c08385350aae0b2412381290aba20143b888392d0224dc37886f3020a02a432e82d18c363212123c2bb048e08841b881d511350b2e0ea855c8287050c05982cb0d4a2a3442d836d11350b2e15d80b3002209f40a18aae857b033c00881bb028602cc15d827d057a0b2c10cc4ed139a155c0c48cf50a4e226c402877110721ebc49b82190de506260088189020d0b2e067814314ed0af606782bb01660044689827d872a1c6c352836710521a6c13e42b38a0e212a0ddc1bb0287066c008892f0286033c09982b30162132428b82bd0aea350a159c0b305660af459e8373135e02dc6ab42c98536318215ec2af0286033c12942b393120042059c011057202cc15e82b306ce18b45568d550a320fb44028771126e0a6c05491c318bd0b1e4db801085730acc15c42bd856602cc15c80110536203c62f42b9819e3442159c96300210abe49780108377033c9274143800e0042059c011019e001c09984d1099202cc4978d6881670abc0dd8143019e00440038133099213441a7851705662a5c547889b0aea20144068a1b10721d3c2a986f30de2043c30d865d14da4e2c0a5811d09ba02cc47983c90176567a159c2af019e00440038133099213446b480110376050c0678007026613441a78517056620140ea877110720dbcb4081810de61bc408280a90c3619749c5959f0792137466f42b38a6a145c44d84cf0aba20bc69142af8286033c00880070266132426885170576340453c82af19ed06ee15c819b0566050c0678011000e04cc268829b14a2311c26484d1189a145c15d889b100a1dc40dd84cf18750ae61598143019e0044003813309a2145c14d899315dd0ace0678011000e04cc26484d11a020acc4978a788567033c0a18011000e04cc2688cf7019e04cc26884c91a02145c15d82af913620143b881bb1331050e00880cf000e04cc15d82af0286066c6ad886515660fb440287712bae35bc0dd84cf1a7d))))) (q (q (q (ReplayFast.packedGroup 6 0x986130840b08120fd47bf4261911610341fd915884bb4a0c1fb425ba1de08440dd42538a4a18a2127d4150f8a221a0f1c54b065a092c127871883b7076c00881790e52079a0edc1db1a221c9c68941db8e5a1cac6c541d9834607da0c7c1f7031e068c56e418f83b6076451f8c0903c6063c5e741e383ee4dbc09a877f0efa1d2c3a4950f182a22b45f58bf7019213c20c7cbdf06e607dc3528c1503c6304c29f872700460a8c5a9818f0ef61dc4aeb85831801063e2a0938f1b12063c06096011765078e5ef851f053620c45d980ff05462d4a0edc1ab03ed07660278c0883af15e46eb41d5a442190a06ec91b2ae9007606e801d06720c9c016861b252507460ba85050a1605dc17b8028832f0cdc00182dc82bb02c40cb40b98a8a063a02cc41d008e4d8a012c4030f8e479411040238046076c57a402383aa094c012825318e6076405c80231946094c639805903a232941c9801b02b9074638481d68047016465080231932094c0ea8a5d03a21adc0eb4059804632640f18ca300b21a8c65241e384a631cc18f815c80b3094c63981d503c5008e0118ca504a631cc0ea8a5d00b22f0418f84ef1945016612982a118e5008e05c854b00b2008c0b7c5230ad1008e3be87490efe1d2c05c854b08f2321c63d80c902de18c40118c6d026a13c202cc25300b231ca0b7c77f0e9605bc6434253835602e2003c0072abd01f6003807c849b001c3b34247800e22520cbc007032d090e00392588463001c8ff422f800e277a110c00709bd086600384e483f7001c6ba41f9800e2cd20fbc007181d07ce003847683e3001c6a741eb800e359a0f4c00719ad079e0038d82804b001c64d8c73004a32843938721194632940f1c4ef14b9076e00381a31935075600381a919350166a898c86804b001c6398c9b03aa329438e8ca30d8e009452e82a1178201645b981d11852076614d8c2283a3001c6398373193631b40e88613060e1efc64c94cb01a6323a02cc3730622532c02c8545190d07560ec81d518e5076600387091936078c0d48a5c83af31cc6528ca1004a29740f181d585360a846118bc102be0a8c5b941d38a3a20c20dcc1250d1612b20dac1b50372084484184b7224106f6113821b215d06ee88590e1041a44c20dcd0e9096e41da0dad067216906ce036948883331494393856883071b94373808682e330c414c8b82819f1494067416591e2511a0a3c0071749047e2d982390c0d046e776831c8223001c55240b9800e326a02cc3730a3e0d1c942844700b21ef2026c3c128361bdc2544013800e06a46858013035204a2025c71306362052012c1a90049009e0628d10804b05cc39c8007004e0094025891d1185012e02787df0e6e009448e801300960da43708171009a02e41c9935d0ba608ec0f881ef022205ac0a386ad02c904461b486e102e2046c088802904a2252205cc01307050136049935c804b001c02787df009a05a4012811f032e06cc0ac80890171047e0c1804f0fbe1cdc08f86111101047e0268013009605a408f8089009e1f7c39b854f030600940b3823d070607cc05c84891241060e026816702d2024c0d980250026012c1b48531009e1f7c39b854f023e104c26393fd090e07a208fc013009e1f7c9558007036a251467e8230809b001c009804b06d214c40cd804f0fbe05c40c1811f09020974955816b009a04bc0a982b5032e028432292bf0a66090c55c81b50372111a0c1c0130096060c12181b28307004c02787df030622041e1873707061c4c3a041838306004c0258007048607ac0cc8f6f080a445a0c1c04f0fbe10941ee83db030506e60038344836b001c5ee4183809e1f7c39b854f0c2e05ac08d8183022200a421791eb0dee0b120d9c007036a3434638830f170106660038ced17d20a745c64187830e03a40788f408027069c003804f0fbe004c0d486a312ea241a0c4c007120d004e0d48141000e2254009804f0fbe24bc4d881890f8621f20c4c17106ca0b940b986f70caa1a543f281b882e7001c01340138026053e00394c0809f001c02781a903cd05060038198820f0e2c0fc9351029d013e0d4804e81bf11240a040c585423042027c0071936069c06f8011009e066c0038b35000e0d3c06240df800e037c02786e90d4a241a06fc04f000e1ba40cc404f800e066c59a8011020e00440948007009e066c06f8011166a001c0af93ce81bf037c0b98179800e36120b9c5e5009105860f7960481bf066c06f4129800e4ffa083c007068603162a080c519ad037e0088007166a001c6c1800706860c34a4287bd2326544c6a740cf8e4e1d72058c00703cd013e02781a900ab001c62c404f8536069c0094049800e361a009c0070352342a008cd0b000f0044009804f0496001c0838391025209d41af80cf02c201248e480df108e226c90d8cc0809305840b980cf002209d42ab80550026013c02486e90e6a0e9c003835f01622ab449184fa82c3033c0b9837504ea058428c81792436211c3a98ea482f30044009804f0496001c08383910252012402a8557049a33820b0c0110026001c13a804f00920d7c05880550aae132426881610e6a2a644918ab282e70044009800704ea013c02480550aae05cc374873509a2094c4b98d1082e70044009804f0092058468940cf802209d40098007009e012402a855702e6) (q (ReplayFast.packedGroup 6 0xfe400d41d987ea006a0dfc3f3003506e61f8801a836f0fbc00d41ad881a006a0d3c4090035068624c8264818f1724063419f860e4f520cec5290371018e031829c827b162c09e41978652065a02cc5b100b105760ae9658833714fc00341958a3e1eba0c9c183117d0626290854909025a442ef84ab24560034065418187fe006a0a3ccff0046344cb1c8a76826347e445986fe822f030c099943b0261040e2e9886881af146c376849a816310dc92040a38352001a02ec457085a17ea01cc523000d008625e84c30895007e2908006801f040c00f852f2656003c00fc0030b7e014c78d85e300ba4c04207810304d201fc00f8eff0162148c01080390a224834216842f245a021c01480d7032a064c35a828105a900e62f1807f0976483200fc00300a63c6c98083c10b7e178c02e840f0072040c0a08269039e051c00f80a3014a04b408b84f709fe22a431288ba822f103c13485e300fe045c0c084c302d506062258511075e148c1ac95850359051e2f1805d081e09a403f811701aa035c14281ef10b21fdc0a34117881e39f4134410380a63c6c2f1807f0b7e000c0c0809d0052040ca46811726ae1cfc90641178912122c00989508207014c0c0843b089e01fc04e80290bc616fc05e81171dfe193c10380b1287a040c0cf80130916435c4cf40218bc601fc01041818072014c2f1805d2602103c0c383eb041201fc112818101ca03c40c4901e830300e402985e300ba4c042078187041201fc112819b07ca1b3c1f58180833700e402985e300ba4c04207818707d6082403f822501d23d240c4c6cf030317c440c922f273e08620bdc0e91e7505e61518299186105ce00d860325c21fc20b6c22902c31244214801a82bb1494003414f80064e94219924082970f4400d4147834606840ae41419e5a03c40758fc08233109c130801a821b1fc400d40d38a4e147c1aa877110721ebc0c08deb0a0e232a00dc057003633ba02bc1ab000d006e00d83971c99006e1508beb000e04340948b11000e015c1c9801b072e0dcc0698133028204643de919326de32dc3528d391a76085c63d414180860d7ca6c81410ef6472469d414180864dbc0a18cb681a7001c1c9801b0d4634e40a381410f7a1efc0a7919301a6544c0a541418086161c0a0414f800e1a8c69c87bd0f7e464c41c9513029639c468e414b8726006c69241478d4634e408c87bf0ee220e40a3845b21961a9a0a3c147023304640114147800e1ef43df919301a6544c692405780ae34f20a0c3ad196d046608789bb1a721a9465b4057a37e050469d8007021a015c08c839700460d7c0e78e4d07521b2a08cc00703522a0c0a38129023232dc588829b029630e208cd6390282001c022810f02321efa0a3c141028e04a4589414782820a6c61e8147196e057c0db4147ab6a043a0a0c129028e2a0c0a08d3916220ff414d8cb718720a845f5814b82be015a0a0c141000d051e0038959237d050649391be8253068c00341199a6234a40698d3a822313dcb58410d83522a0a080cfe901d2420207ac101100d032e3e287ff085a1272063c56d04364bd2056c38b02c102ae1ac95db261616b41574049abae472c37a401380f24a5a008c023054a362c3348d68801f069c0094007800e012400880ab02821ba400782a10461003e02480070156050405880130022008c088800f03d2079c1d281eb029e0a8c150938b028e07dc774810d20d902ae05881730e3605e400781e900220dbc0118013054e0bfc087811123b208d43df851f03d6186c72e852701e901561c982408093001c0d3811102da24440bc851f06aa1b7400781e902e61c8c0f380b100460a9c8db8663107a20fc42087a30e9a50c40df81a103f20de4a288e6d0f7207dc054824526d5001e00781e90092001c0fd921b109e1d3c02a800f03d20044058807d821e008a02ac049000e07ec0d0800f03d2543c0fc40078092001c02a929d03f1015600781e90342066c008824701620444011810f0f7e1dc405595d703d5001e0038055018207c4064950b03f1001e0658049053600440d081f927e609dc003400f80fa003c05882b280fb0af400781f900fa02b41638048815b01f405681e702e6003c0fc80b100461c7c0bc91b7106e464c35b94d303f501f605681e702e602c4011805500fa012438f8179236e198c41f93f70e9a07dc73680a9023101f602a80ad001e07e405887092c0601f40a3829f03ee092c27440ad82e60e5c00781f90162008c11786c70e46076c024851f015a015477683b90ede51440fb40ad9b12031c14b877b27e620e431a86391bd6432c2d0860f0cbe1d62007c2cb001e0e3435b814b0d4a38fc0b982b91fce50cc0d082c50021003e0d08049059607c42a1801106ea003c3b788430e220a8c094863102b6051a007c24703120b2c0a580b100460674088834d02e6575c0f5811d040a149c007963b03b223cc05684ff114205ea165c05503420a6c008419d8162067400942c78db607c2162c2a3028d032e06581f0857b069c08842b986665372159c01303590abe9a788988557363476c8b3a854b198c3328d6a853b17343c84025892a009214ac62711d109f60239320845318143f1860a819b03345cc421d843a3d24802820f1ff5087610e8f3f04223cf210ec229043903360668ac684eb0024b2f8e691ec5) (ReplayFast.packedGroup 6 0x4a400c814905aa249c45681a901d20ccc151929d1a29020e1518309196101ee14e8ba8805f061c188817101020b541258289072600bc06f8007035204a40678213010601ec03740df9e7e03a47b140cf84260bb45be407b82e2020416a824b05120e4c094802f00f6061c09983111e7e084c180407b8d8e00bc0c3801900f604a413480a9096a08643f68649061e05c41468277000e06a40948f3f0426477406f8f44810705ec7a940818252001c02b80190352020416a81710546092c53b8b07010604fc14185dd2a86033c1348d13015222b4736830f2bda345209fc05702522c1c00381a914ee05c416a941901660c3c68a80a91c4e1dec3b889271cda344a041c05702522c1c0b882d500324db40418d15061e4a72040c05702e20b5400c812926da0204041830f00dd020e12583932832550c30640818032001c456808280f7059c03d80808107178402b82d5000e04a40678332805f020c003812900ae00640d482d502e2061c115802f26da020408c842303fa0f0c3028165124e0cca017c083030e08ac02b817104ee0b541258007035204a407280f101d6400c1468289072601bc06f9019101658747f6802f02c63f8a06fc2d50bb6033c06e8ac6816704a400380570352006406f82d502e204fc5be8a2f158e2e645d595750ef61dc4100810510ae02ccaeb8145842a008a06fc129000e015c0d4801905460b540b88cf5160e32c4aba877b027e29dc06f8d12827f092c274862d26fd037e3b8817105aa001c100810510ae02ccaeb957b004500ce80c84b71fd90066019801901be09a409f936d290e046209fc0190066015c16a80df04d204fc0b8824b05160cac1908393138e09ac2ac8161028a18b43988466828b4cdc9d288d3272d04fe9dd811906764c12019c0df006504e67bd81b71f0102167c681fb1ef500ce094800700ae06a400c808500661564187808502724a4494482d502e2092c059813f028a006c24a84931e9a3e2c09693ad235d05167bc80eb1f9104fe0d681fb0ace3dea09cc3031e8607ec7a440df8252015c00c91b905aa05c4125954306560c844e3816904d6269c31295ef0f560b84152828c810b021416a844104dd021678b933708824dfc0b84033827e006409c8033028a03940424033904e00ca042c14503ce03ac7cb4033827e001c290801900ae06a409482d502e2092c2b38289063e0c841c9808504d6053401980de829b015c24081330a0e001c2908019035204a422c82d50c5a02141804145828a03847a281b71e8504e609f8019000e015c0b8936d0a4204e41f1828d09c618f40c493ad21aa10d413782d4828b3cbc0db8f30827f015c16a8171049604fc316881c827f015c16a8019000e06a409492892372021406f8125027e09bc9c185a8827f0b540b8824b027218ac21a940704d60ca41638133060205940b986410ace163a06fc2d502e2092c0a6924d0c5618942408483010e04cca8c8300810b0a8c67a8b0714ee32c468995750a3e0d543bd8771107205fc082814d027e12ba037c06f157e4a745c3406f975a2df45178ac707fa2ea200cc06f02524a24054805702520c7423780190546021467a8b0704c632c200cc06f0252001c16592b1003201e406c814500ae06a405480c125a201d418e8449064e190431f854b050e269421b824b0a46156419b8511032607741af826701be05ac250818481bb2df45178bab01ba2e620eec9a504da07744da433780ae04a40e8813316fa2b1c5cc81350296395a193c46f064e0ccc2b383670e09051602b8129000e06a418e844908de01bc96892b10032036412580c1015205142328393064e0ccc2b3870486672e0c5d68a2f175613bc56343278546021458388a31a290c76037812905964ac403c855902310c065d68b7d2a1e2b1a165c04129d901be0038057035204a418080412676025418e830f00e60c940378071064e3fb480c81b7096e404c09982cb00b10c9e0ec81f91fd64004805821305da2de2192c325203e076480d4325834e076c80c431d808202540398071088605c4187824b051a550c1c993d3063a40440fd901a863b06dc0ed901486273e340ed8f8086030c0402b831182520c3e182830b99ea0324583430585462e640648ac686030c0407883050036079c0d6901320323ffc80f430588860c0e00d81ad0ab24052180c3011e8e110c7a181fb0ab23d22180c1d90302069c7a28f431ffe3d2217bd6912c92209216ec4970d9a1faa027c04f0fbd0b5e4d48d1082e317bc0b842d586b60a7e151829f17bd02ce0598cfe85a720cc3fa42d18eda0862165c549073d0b1e2a49240858b044435442bd8d9e171c10c92df04510ae678b9069130a47f2159c71d063d0abe3588294854f148c481404d87821b84026805b095210b40458870854b1944442429d8546344214cc28d2a861c5c959417582ee05d43c9429789ee4f443544285a06612dc82742819f9a12dc7d3426584ca07640db914a84cb45040c0915e84c343340db90c4848f06048a742458a9206249fe424187d617a2110c3eb044108661f5821884630fac1de422f87d60eea114c3eb07b108961f583d6840b0fac2f841f387d607ca00dc405003507ee201801a810b021400d41f988e2006a0fbc4d9003507c6200801a83df102c00d41eb89a6006a0f4c4cb0035079e1fd801a83b7))) (q (ReplayFast.packedGroup 6 0x22c06081cd84fa58920d5c6b92455068e0c480a301621aac0a994831c5a05cc042808b0f5a4c044704085810a06b400d9150831306240b7c0070a9205ba0c4c6ab0312068c0b98118835307bc0ec81811ee9068e0a981890d6e02c435581a30412001c0d496b3030e05a40d58173039a008c0fc8d59151a33d46a185931aa9073696381cd03ba447c82781df892e1faa0eec1b703b6451484a9057274a220c00441cda2be076c8b841c7a242016488941a3800e054c35c86b701621ac435581a3052e06ac0e380710f560254020873113660b520e3d1b90c9a1cc438388d5244206fe146838283134f4435c84c109760b9c0c4819702c2010c0d2d35704d1062635581728163054c0588043000e15242b3818927fa1ae49e8922b001a4e74065c1610196065e0cb8efb035a36d20cbc1ef034e36e20c4c0b103121be400385670d724e740cb93d124560584006824e832f02c400381890d724e7437c86f70ace054c35481190a0e04c4b0441898162001c0d586ab0d6e1cc2098c047049d02c600381530a920624098815527fa24649808043032e0bf419780b0832f0cd4058c0b113c504c60c486ab02a605ac0d481ab25da04c408681612602158c35886b9245638b416c82db2af22174196832f0662435430f843704e60e0a098c5c10a9204c49198e2d23f613aa098c5af098e1ac427584f7026106260cb81530a924f4426385070d721ac4b5981ab03520a5c3558295063e47e409883230b7606248f5419782a64f44b5986ab0d264f4435886b90d56065c14a91fa832f054c2a484c70a16141c3588169032e5acc0d581a9055a4804037944f0b6a0d7ca868189a6763b241c1418782d2505c17183210f5658c20c2d14303f605cc8b3417f88ae22a422a842d015e1aa20bdc36f122505ce8ea80630c15053612d90bc827348c412040fd8a461f5206fc5d1017b0bc4305408185c618ec93f406d836e434a031c0bd00da16c42ff8063260208dc0964063810216cc05e806d001216c42d685af0bfe15e410480fd2256451c8bb9103007e4e643c2864902724364173902101be018a09cc0bd00da16b407e912b0b5e45dc2d98009041216c48a3803f27321e14324910322b601ac8ee93090271018e031801b1f0903f604085b3017a01b400485b10b5a16bc2ff85790b2e08ec86c80df01fa09dc13d812901b103f6104825f01fa1e2441087850c9205348ee860f22b9053687981b721f103f607e81c71ee2445209cc27726be45d2040c0bd00da16c42ff8007027208dc9808081229904e603680bd0bfe17f4104813881fb00fc07e81df2732097c8bb41398b6600242d885af0af2165c8a691072d4600fc0e587850c9204e40a6935f04ee47748b090d9019d05362c790c322f203640319026827319242bc926f22f2018c81382e722c20e6c27c406d8b6217fc036817b0272053498080c0829b3d9c00d90f6827317fc0bd806d0b6215e411b90d921ee06dc87f40df8e26473a060c13903ce006c8a1406d83ca17fc23d80c1035617fc2d685af02f616cc11d85b10bfa01b40a6902b02e64d7a036c47b0a4601b409480de829b40ac14682d681bf4ac49168458818307942ff847b0b5a17f4060814d030a0a3406f817302fe473a0c2c1c5034a0b5a0b9c5ad0bfa037c03a95c5004d05360f28279029a05cc06085ff0b6611ec2d685af02f64aa40c291cf26be037c03a839305125714a5e8c1317be008c18695ca830b03040f2828d025223fa0bdc5ff1fed05ce06085b30bfe11ec2d685af0bfa097c150817b051a01d48e788e5072605cc14494bd0046159cae2889f1a25053606085790bfe07942d9823b21b211ec2d885ad0b5e165c104814d02f60a348e78393051252f401187132d3105ce12b817302ff1c94013417b84ae23fc0d2838282e7095c0138c5f00ea57120a6c279029a454c0db9168829b053489f9119218e4774160864a829b06dc24990cf22460b040e6413f8ace001a096c12d1eee079c89d412d803606dc7be4127a1aa4fc206fc075111d02f62ff81f9000e02f45fb82a1035633d205ec5fd0b5a16c423785ff03f2355422a80a90f2e16bc05e906d151a355c1aa8e6d0eee21049ef91b71a8612c401140dd9aae063c546811b1ab1033e067914d03de3dea067c18100363e22059c5e70d95022e08c856700f70c4c0f3807a81033e240df916080f73e040d6916680f315dc125862d06ce049c1d7407586424d0a037c49d28e500be094802f01b2020401780070252006403782d50726092c059929100f602746f788ad0f2601e4306406f810200bc00381a90252006403a80b325124a4403d809d25a21e4c03b8927066601bc46e4075810200bc00380190d7e152403a807a81070afc82c407b825201ea03ac6bf00da01d403c866702ad02060038479003100be003801908f20064017808f01160b540b8808104960a34aaa82990bb20c841c9922104da473c0f0937b12f901ee95880b280df11bc017801900de02cc04e82d5078202ec211816100f200a424292ef2d4d01be059800708de00bc04e80f1003204a40d4806f00f638d4a7c824b1b5202ec21181191ed6113c9589291040e54e47a8812d096e0d7c8c68133059e152435485d305ca191c32b889680f70364017406f819e04a457e81a901d203bc237807b010601bc4c780dc819f) (q (ReplayFast.packedGroup 6 0x10c0b9819705ce06940b04017853a02c402d8017090252dcb5382d7008605cc2258169032d005e00b862d0092015c018801d025e008200ec027003a005c313862105b21b8414e8039016204a430d935d0ba617e404982af02ae121c1ee80d7005a035419081928063009c00e80170c4e188416c86e1053a00e402480b10252015c30d80c90a8a00c49ae85d30bf2024c1578157090e06841e783dd01ae1dfc01680d50e96064c215843d2cce11a2018c167004e005c31384bf07d20382013c01d016205ca010c2d90042064467c4021ac0e569200ec29d007209dc00b86fb0c5a0b6402d80b10252028c00e81870042059c0988189004e055c037825b0a0e4eac2f086cd06060984b3692b1051a0ada013c01d27a2008600e80170dc204640b08197282a008413e401d802e0c7400b862d00ae024c16a4017803a015c00b862b0b5a16dc0b0816902ce15e486c962105a9007600b805b0b7216b42db816102d20b8c05884210022099200bc057053a00e413b80b10e62092400b862f085a1854013829d007209dc006805701621cc435b80a306d61c5400e82cc804f015c14e803904ee02c439886e3085a271435b861501460dac085818d07260e0a00bc057053a00e413b80b10e62016c094813d021e015400b807703ae476c090812b2562009c0b480930061009e01380eb0d9a0502095c62f0c2a476c02b8383053a00e413b80b1233a0a3a090c6e326f6042c283805b053a00e413b80b1025206f491594150232096c181826502d21b3495882e3064a196438a958f038901de359899a80ab015c14e803904ee02c4398824900b6043c9bd802900ae0a7401c827701621cc4371810b0a0e04f409480a303ae02fc18194150f2609a406c807700a9042e14e80d70215043e090951129aa0b8c317842d0571042e058829d056a00a426383dd27a205cca0a816081af00e40bb91bc80b70a7401c82770162015c2da86f70e62016c356868e80b7015c14e803904ee02c437b87310dc616d424086b3259e4dec3b9812b00b605cc1cf80ca81670964558404981ae00e4024829d016616b408580e104160f74087801d0a21043e094832281c300e414e84230cce10e422783c503060384288410b853a059c93684c68167035c02480b30252015c59f86e30216024c0a4410b853a058422783c5089603860e88d9281af0a7402480b1008605cc03793d1032e112c0b0406f861a059c08c4049816602c409480570c36028c14e85070a12142c240848701ae012416c862d01c1012659e8b25143253ec23f80490152041418193a500de0b8c0fb8af681af12ec25f80d681c32c341508ae281af038421183b502521204592848708fa02c402b861b014605ac188810513360a5406b8a1b08fe2d0206bc10b143a198406b410ba83a2c2c1508ae081c31204088850b0a12141c05980b10252015c051816901260c4c1cc84210b6e2cfc16c87150d6e092440a82b90c2a0b8c07a40b380ae04a458380b302522cf4316818a81671c240588057053a1ba4398827481631a8c09480570c36028c08782470162062c59f8a1902920dd40598235004658e417f8b25160221140c340b1821e091c150861b014602c40708a3f29de32fc28d8a950c4a2602058c24706e60a84151810f0c361a8c0518ab1182a2eb40b78273046a11fc05981050046042c17f919b108a02c46714275807209da123c12900ae2c1c051861b00ae1a8c0878d1514ee0386a7d8deb01c225aa087c29d0332015c689829d03320b2415182a11756304c14e819902522cf43518d8f02be338408791930932355a087c24b0f7a043c01186250c564dec8d889090c12270210ec481241d06260c481a7048d038e13a821d01c6039c79a8f2904223caa191d22d064310f4134431d82320584370829d06220f141ee8295259217d2189c5ad26b90c462e9959681d70c447e880eb1f0d0c4607880ef1e6d096e18881d904b50c4688a81b7223d098613081a703b64572130d16303b245ba052c21f045a0982003c0a5000d068e0d1800682ff05fc00340fd81fa001a129c253000d0c3eb598006858b0b1400342b98572001a153c2a7000d0c363548006858f0b1c00342f785ee001a159c2b3000d09161228006860747f40034301a0d2001a17ec647000d0446088800683c7078c00341998332001a0b2c165000d0bc640f800685c322b400342dd922e001a16dc903000d05560aa800685b3263c00342d7ad22001a167d315000d0b2e3d68006855b4b6400342a5a406001a14ec549000d0a662a58006852f1c7400342878a9a001a141c479000d09ee393800684f31c8400342778ad2001a139c565000d09ae2b1800684cf158400342638abe001a12dc1812225095e00385670109075600385230ba20752127c57926c508569189544836706cc958421380e64a5a086c4250219082e2d688c0840f06d4113820d20f5080642a834b1b75022e045800683fb421425b9126837b182c03186028377082c11588b4814b029404e920283471224354414d829a06f40dd4189a2e207ec8a54187800e061c2b38188830f061c00381890162054cb5984e326020aa42198043058d061e05886ab000e068c0c3816927a205cc0ee81fd0d92076c89381df20a907f689982dd20c107768b681db22f906ae8b681b722ad068e0a981a30356) (ReplayFast.packedGroup 6 0x9418684870a16142418780590346011c0b484b510de01c4413932305f2025401482e90d56094404b876305c6002c36785c704321fb49418229000201a401f841520e6166c018403fa05a0a4c81b400b896a002c82f903f0d9a0b04650400b801641bc870806901ee1b34168400b857e002c84d803b8d9a125c648400b80d203dc005401980d20062005d347035e00ec005403d82ce00440028025007a009c0028167002200941878059030e209c87481db21d9009e0b38011000a00941878059004e00fc02a81d903b60bc4899405582ce00440028025007b068c02b841b0f26005c20d803d01f900fe01385cf00d6059c0088005004a068c02b84b500aa106c3c98229002e1f643ee922f1066086436686cf2626106c012830d09ee0c3c02c803f21350156013800502ce0044012830f00b2011c0b48129096a061c0ed94ed274a1f141718055206a41bc84d82bf041a44e202ac2e303ca0bb402a820d029a0c6481f405585da28ac55e8b7901923f92013c00502ce0044012830f00b2011c0b48129096a009c02a818729da4e943e282e300c201b482890cd22ca0834441406d85da086c5d78abd16f203247f04061a062423483590910436487202ac027000a059c0088025061e01640d18169096a106c3c9801700aa423484786cf0b92086c2cc82150431015604b841b03620c3427b830f00b212d403382ed00aa414407b934705a21da4366873d22ca00ec0bf90cd016a3c5a02ac6cf0ada0b4c10c402782ce00440028025061a13dc0d1830f008e0ed40b48057096a411483f81c70b92009c20d8793002e448c2cc8031224a00fe0bf803d816a0b52018c4970d9204e41104027a74a1f1485a91250422220a012c04700e6104c04a401981ee4be41144005802200140c38018800b0014008816702d204a425a8419011e105c00b802700620094823803d01d23f7a01ed047036603bc7cf4031804e001420b8419025244540189009036603bc7df4031804e001420b80e92229009e002841702ea023c20c83db00e600440b38169025212d4013803d007e3b4c84380f700aa43d40d882ed00ce4d1c16887690d8e1b348a8914f04e612ec86a922d202a00c439e803500763f2486280a103fe4e0a018c273002e023c0b480a3012e02643c98fc902b24dec018961505660c5a02ac4b502d2059c0028419004e00f4094801102ea00fc84380f707b601cc7fa82e902b21e4c04b8055202a30dc030876905a21b348a78233218a06bc01d873c80ab105c20c9145036603bc7e4403d807a412a013c00502d20874013803f896a00f636782190fe6206c1168204806302fc0508300804f12d40b380110832023c20b8017004a05a482e8027207e47b401f87d30e8e03e2013c169096a059c0088419011e105c00b802520ae4174013905f206a05d403985bd270600c40ff402790ea1b340134031a0ba168c71e83db096a253482182ed00ce00c410c86c70d9a418482f82732402435421882fa80631fbc3f691f7026e4d041174025892a009401e82210fde47dc91e82310b2e16ac2d190990126437a002c01102ce05a425a8031011e0154210813f00da01dc0468495004a00f411087ef23ee48f411885970b56001484690cd0127024c9b94005807a125411087ef23ee08c42d585970ad61fb4941923d004a08a4002806926e241bc049c2bb03c1023683084b50d9e08643f9881b20aa08b43d3407780620154210813f22a201b40188055084204fc25a86cf04321fb4941914302ce12d42e3822900d24222036c03100aa108409f8169096a44cc8248025223901560b38031061a13dc0088057053a107c13b86d526ba015435b873104a60b5202ac01100ae00ba018c0110d2e012409f802d8062069c0164031806207640c0913c806300c48a24049809206dc0fd91668023059c0b48093002201dc09f84f304120234363809f047208dc36980ed035601542d3806d20c600fc0e5878d0fa2124c1df409f809206dc82a824322cd02360b98049036e0612008c09327a202240468093013e0a7445c814f088204fc01c816702d20c3c02c87c50dfe1b64171801103b9027e04488b90072024c0c3808d02ce05a40518057053a005c13b804301620c3c18681a300b24d8c9d287c5115200a4171809f016a032c27c8199047a008c0a381e50f8220aa065c2d90e2a03d2058c0930086022445c808d02ce05a49158245049d01de00b809302ce0a743cb93d1098d01be59280c91905016e0ed911280ab1b1c076904d211243dc24b804b85860c52024d14303b64542018c1b722b100b60ed81fb2275009e8f28218804317540de401f8042564c010801f26f6007400b829d005a174c0e4961502e61fa40ab815d004d00b6010801d05b21b8c9bd85d302e61814b10802781260544211829d097e13ac17180d72485008600f801701460a740b48163061a0b1427b85070a16121c2e992b502ae05cc21185b10096064c33793772cda22a200fd37b002e028c14e818702a61adc35c830d058a13dc28385090a16007c0b484230b62064c9ae873102ba1be47068291047619bc12a82f4803f1ae40a995932c42181200ec481053a0074ac482d7241e010c0b983cb00de177c86c80ca803b0554240801f053a05a40928115003a52dc1e0804d0f0e058200ec163061e0a742ef81690902)))) (q (q (ReplayFast.packedGroup 6 0x22c9d2933702520494ac8860b11a601840b5404180be00ea00ac00b004a08240208015007600b403787ab01be0a3200ac041001600941049337274a3c5c4968055002a0a9c305808b0f561c4c044401584124cdc78b835f274a015c3988fcb00220cac08c801502f101569d28209266e3c5c01c800300ae09dc0aa82991d3a1afc1d681788083002c00180250412010499b93a51e2e110c2198441024a0d7c09f826300aa01d43d5816700c60aa424e941680eb156404540638002248c35f405583c609c2020c00b004a01bc02a804100bf04fc0604055804a082406f813f009101063d5828c802b16cc86e89f68017082400580550bae02f4020800b00aa017c094820900e23ff4003808f0506175c101838b02d2021c125899b002a25f41478797047d0156020800b00ae08240bc8087049601541418175083a04a4003828d00ea0a240ea832b05c9001e003919680ab037c146828b072246e2020c00b004a010402a806301da087c1158f5e80c7082401d85b1269e22ba02ac0250016010401d85b10412040a020c00b04120a0c2ac400b804a002c020811908860432020c16700ae0004099800b0082009410481292ad2018c03880950506026c10f827f020203a402a4063836a018c113821b09ce429a031c063040e083425b90fa80c7433425b906e8017002c141827f00c601fc10f80ef1f6501fe0778fc280c708b411180ef1f59002e012806304120bac0388095008e0294005407380ae0c2a031c1190506022a012c07300fe015c14f826f00c60a0c039820900fe025c05080250126178c04f83df078a4c5c1ed81290782038c948848d0132112a049c05700c602841e1807f0506024c14f40a18412018c03f809700e602842f182ea8143018c03f8209012e0a0c0b0800128a9025e2ea8411054a0ab4216898d20c901fe03f808780ae0a7a03fc07300c60a0c01c8209012e02842ea899b06024604167850f0a1a26340438253014e113403f936d1bca4ebc35b80ab0e61029e93681ba814301cc0508001089a0baa050c09700c60a0c0b0409f8402128c428820f1d450266133887a812f00e40318283017602d410480250786104421d809700e61134ade4097853a565c1ee81830df9024e01c80871336231a039c20900c6024c039408d80720232049c2830072175420885b3010e02362169181130a0c0a039c05700c602340398413000204a4226821302f20a3400380d4811b018c1418161001f003c53a4063a7e2000404680632602082493685d50c0e16cc0dd408d84123ffc1048025260229d2044c28d00df015c0bc403b884600ea00cc06f02460062041c41f0ab101de2be959a80df08741e5801880db05c486d82d480d704fc0428067ad0a030202ac4b7201500f601c8456806b01bc09d401180ae4f4401c82db002207e409480a31ab22c6c0008133008e543c660803504f658442c19362806b33d4546803389de355a008c167000204cc02380110bb21784094803529da00f401940358ba601ac0b4828502521784104806d232e015404b8281006a1b1c0ed911f211643e406380f7036215bc033874480db04a401985e10bb200f614688fe802305a4008806f0079004602393a50f8a0b8c008403d80720b6c3628169014601b40948047079222dc08e80872ad200f442c897d020e036a01ed569017e00f412a831b1d42036a036c039025204cc16d8047282a113c2db922100da01bc362808700ee047430a8033014e00a404480712bf6181c0fa828d019901de09480d9015a46e2037c4830ca20f82036c03910b2266c30e963e80230024008802280d7456425b909480d3425c0f8909c802300446fe406384ae0582030d53905ed017634e842d0382021a02dc0390866049a015c02b03de079c8b0402b9f0207647c4400b8056002a02ac1292ad1009e01d816902ce001402b80390252010401f8e05022209dc16782992ad207542e992e70112009c2f987ca807f00fc36a860a807f018c461403d81464cea01dc1a9025900c602b8132805700ac0db911680570f3c0dc805a804f25f40df4019853a0ad425f80d68017002c890401181f6020a005c1fb22250006008800502ce0094187800b0836068c3c980170032000401e8027061a121c285850900b205a425a802b104e4c8c17c82e90d5609443b182e30062433481d90d10d9e077a018c03120a2459415f803a80631b3c20a822720a60b045ba402ba1f6410485386cf235248e410c40199e2e02d407e400b800200f4013800502ce0044012830f00b2011c0b48187274a1f1441390a721fa41e487d9041044e220a000c03d004e00140b38011004a0c3c02c804702d204a425a80010062002ca7693a50f8a0b8c0ed90052156442c15f849700dd002e25a816902ce00140088025061e0164013803d000200c4005830d090e068c051805708361e4c00b82c5012e00fc880907b003215ac2b985cb22124ad496286c72216086416184970055006607b80690032487c3eb87d9245e086411083070612233c08981090e7900fe36785c704321fb43f99283103608a4034907d0b320902018d02f208601a415e81da801700040b38011000a0094186848709ee0c3c0d1816900ae061c355864d0d6e1ae420d8793002e0b140059325166e1c1c398400b8b7e3c5c05a805c800300f40b38011000a) (q (ReplayFast.packedGroup 6 0x1ca8982a10536464c3c08a3f031e2ecc3de884d250a1a8c009801501fe2f3c27782ff006e304a003c2a117ed000e051803b007e04fc141800302ce001c35186a500d61bbc22189e2800f000c0978967007e0dcc1cb8007008200bc0198011006901061b98003025e001c3c0884d151a54bc558403f80720b6c059800f00720b6c0cc8397005e55fc019403b872e00ec59f86a302661a9413c8b1b00060b840b386ef03da052c045901d0382059447f403b8146286401d8967167900ee58d83750076008c4e4952e801b0034580403b86ea58d4a97402d9aaa00b40058b3b2a261e0442682aa805b002c6aa80c5014600b41598d8a8017015c00540378336008a005cb071a2200e467a80730a8a00dc68a86a305b61a94170813308de002c6584037a53a2c1a00cc01d003204fc001400b8296002a01ac6db18c212648c987bd05420a8c5d58c1302be1e6c03e8ce0805f363c68a8d59167e0dcca0782a100223052016caad1676544c00880c4801300241f48002801300240454029805225f404e80fc803700fc00d402b801e00e414183c10f2e013408a920e8007003c17e8002804f0a0c422401f80ae007a012c1cf0101006e210802c80270e5c16a400f80ae006c01283470026003c14e8133050e0a642818b1b16762cfc462819f00462c040c583ad0ead0096143800f160d006e143800f053a013c50c4013801e0a7402782871432003c14e8133050e0a6459f8b0700362cf41508add00262c04022921b1392008a009c287001e2c1c14c8b3f06ea006c59e82a115ba0a6c57685330a0a140c86d80232c6a004a00dc29d050e003c5838299167e04cc13d819b00460114580801b2bae160c592401b801e0a1c5838299167e0dd4299876f1086004e38886310019003e009800f053a04cc14388ff1c4e1e04426801b284630c200dc29d050e004c00788ff1c4e1e0442695630265004e007801305322592009c2991a29003e14e804f0532003c6ac8d151562544c1509193182a1ef412582a3175a00446c7896706ce18b46c6826d1376073c0114011a3261ef43bd893d0289003e143800f00e64a72007c01104ce003a008c29d0266543c1c0804f050e13d427f80112afe2a346608d431aae065408d877b17ee4e3c0af830480230a74099950f002255fc14e804f05322a346aa8cc11aae0374b1c833d0045004694e87550192355a007c29d009e04cc0079423253a03240e98a8c801f0a74099950f0a0a140c27f800f00460674665835100d9003e14e8133118a0a7418f80c50542063a006c1490316056c3ab400ba6de04d43be8e1d0e9212e2004c13f02ce000a003d5a501723562002c2830011000e0068003000a4f440244005801a49b4003800d010608dc0018007001a001401881730da606ac04182390412003a003c003001a001c01680052495001e006926d000600e4013876b04ed000e0068007000605a40088001006200e413b924b053212dc005803500b1002e8b081a722cd000e006804702d2002c104932f00e2004c07982ef0005004e10482cb0b7e4cdc00182b10cf25762005c00d088209ac000811704c605a4219924b00260b2c3d5848f0086001c0f584b703fa3bdc82a90ff0016012c8b64013801a00049258433088209ac08b826302d2011c02180070026381425b800f1dee002c8b64013808612dc77b90d320aa002c44181dc801f001c0f481eb096e07f487f82f321a50036006802b019e0094007917303de3e32007c1ad034e3e22006c00d00f6003c042804300b5003e6e581ad1e25003600683cf0182001c25b8031061e0732006c007001e0034060805100a6415486981730ab21b4c104888322d90036007800d2469003e009800f0036019c06080211b961754021803900ba4352009c44300265a4c7c04013ac4a10cc02193932d0a0b1c6e580e51c45003e0609393087e405a003ce671cca001c84b8283001e427400990930baa48d4010926d2d0a00347aa829d00ba490400d96252111004e00390970506004c0f38f548027003c84e8007212e0a0c02b800102d204cc84281730ba6052c0db86d3023e422485182e320ea110422182c1213e09bc12f8bba801f001c84b828303f6076c0d69089212623ec7aa4007801e001c0ec9092800f004c0078007211211bc012d2332d0a00340aa96248027003c0d3909c801f003c17e8287004a4274237802f214200dc7aa8013023100de00390890386424c01b8fef08c201941264037aad200da017d09d005e3fbc07880ef1eaa55a47d5402f800e422407384631eaa07cc0e187e704ba424a012c00721120f0402c80f11ea9001e0c080071eaa003c01783b508de00ec1f38024800f00e401783b508de106417e82cf2126140414c828708a649ac003857121423fbc83a845f0b9601948f69319044900de0778faa805f11bc034800f076a2232009c0e700263fba012c0e71fdd005660a82a11a29003e14e82fc8017194c2dd8511093a17b2004c003041201dc08c800b0012003c4e580f1006d003e22686b126d9002e001857d041205b403b800f02310026068800880070094104800b002a0a0c0948003084200ec04685b3131a05d4003885f00de4a1c146400380ae05e4005800304124cdc78b83ad00ae082401740158016000c0128209002a564402093371e2e04a494880d90286) (ReplayFast.packedGroup 4 0x7c0144039800600b400a876f0eee464c420849927ba345414b8d12806f00b4a288e6d126e05f45ef8d13004604141ce4035800600b400a80c900164a7468a82971a26009c2668cfe805f000c02b802f006707ac018402f8042010c017801919fd00be0fb8002803f00841ee86c3003e0462016c0a3002a0324016929d156100b600180a3002a015c53b82a1147e544c8c987bd1376008c371802d10b60eb41d8402d8006028c00a805714ee0a8451f951323261ef44dd802306be250414d8aaf05ba293a00ac01501462a3200ac057002a2fdc1508cf48057008400e401b92ca0eb4671401580ae33d4010800300ae0054003800f06e6006c015802d1aae085c01182a305360b7c1d68b5e8057000c00380150036350c14b8d5907fa164c14d8cc1004602dc622401b804e355c316802a802b001c02b8015004204fc00d80c3030e0074016c0031aae33d4660817b1a85006e0f58002802b0084001800f002a00040164015a0da18b409f801508aa00f4216801b015e022a00dc02102e50056010813f005e005400d402f80060084836892b003200b60f580c2800f0084005800680431b1c001c1290005002609f8283000f00e40038173001100560108160801f1b8c37087308017003c17e4007801e09da001c00b005a000c0c583970146))) (q (ReplayFast.packedGroup 3 0x15c0018001167e2c1c00e82d9164a2cf40bd86b71601001e0018007005600ca003c003000204a40fb8b24800b54bc58d40018042000c00a80012a26464c3de802d068e015c0648007001e127c4dd8023000a0a5c005929d0035002e00180152a26464c3de802d068e127c14d82a10f0221345e78bb3182a03fc00940058042000c00a80012a26464c3de802d000e26ec0118347093e0a6c1508057001e1dec41c8005001639c400880d31801002e6098c61075a3382002c13f000d0006010802f00ae00b40058283006a003c01880190002005c67f80050a3a00e45c194512bae00dc5ef802301524dec1568091004a) (q (ReplayFast.packedGroup 2 0x1a006c0a3143100160008057160e004c00780a3000200443188a19001a1ef44218004801b000c02b80010b0e0032008c0030002004415180130542003c814870d158e2b7401180a3039e28642c389c90eae2c0459e829100f10046008801386ea003a008c0010f7a210c3868b3e801f000459f400b8042) (ReplayFast.packedGroup 1 0x4a4000800d00ae000c0008005000e0a0c16c870900162cf40998027099a2c92003c0210012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38575 : (runProg 6 (evenMask 217) (s38575,get4 s38575 0) p38575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h56 h64 h76 h80 h92 h102 h103 h108 h120 h123
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s38575 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,Z7098,(R u1 Z3 1)⟩,⟨Z984,Z4723,Z984,Z984⟩,⟨Z1830,(R (R Z5490 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2674,Z6113,Z2674,Z2674⟩⟩,⟨⟨Z139,Z4196,(R Z7345 u92 92),Z139⟩,⟨Z1186,Z5150,Z1186,Z1186⟩,⟨(R u109 Z2110 109),Z5616,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2986,Z6380,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z452 65),Z4352,Z7606,(R u65 Z452 65)⟩,⟨Z1415,(R (R Z5254 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u109 Z2319 109),Z5735,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3206,Z6614,Z3206,Z3206⟩⟩,⟨⟨(R Z695 u16 16),Z4564,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1569 29),Z5368,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2510 113),Z5861,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3465,(R Z6855 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3813,Z7147,(R u65 Z29 65)⟩,⟨(R u24 Z1001 24),Z5073,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1865 u108 108),Z5515,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u102 Z2768 102),Z6160,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u65 Z227 65),Z4230,(R Z7394 u64 64),(R u65 Z227 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5180,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2172,(R (R Z5647 u56 56) u120 120),Z2172,Z2172⟩,⟨(R u123 Z3030 123),Z6426,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨(R u76 Z499 76),Z4420,(R Z7699 u92 92),(R u76 Z499 76)⟩,⟨(R u93 Z1484 93),(R Z5291 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3296,Z6692,Z3296,Z3296⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4624 u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1648 80),Z5401,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2527 49),Z5974,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3564,Z6909,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,Z7218,(R u65 Z62 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5099,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u102 Z1962 102),(R Z5559 u103 103),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2831,Z6216,Z2831,Z2831⟩⟩,⟨⟨Z300,Z4254,Z7522,Z300⟩,⟨Z1322,Z5198,Z1322,Z1322⟩,⟨(R u123 Z2232 123),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u123 Z3049 123),(R Z6516 u92 92),(R u123 Z3049 123),(R u123 Z3049 123)⟩⟩,⟨⟨Z538,Z4476,Z7738,Z538⟩,⟨Z1500,Z5310,Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z5787,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3323,(R Z6737 u92 92),Z3323,Z3323⟩⟩,⟨⟨Z894,(R (R Z4658 u56 56) u120 120),Z894,Z894⟩,⟨(R u102 Z1749 102),(R (R Z5439 u56 56) u120 120),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2574,Z6014,Z2574,Z2574⟩,⟨Z3616,(R Z6984 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4144,(R Z7282 u64 64),(R u1 Z99 1)⟩,⟨(R u24 Z1111 24),Z5126,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1984,(R (R Z5582 u56 56) u120 120),Z1984,Z1984⟩,⟨Z2958,Z6280,Z2958,Z2958⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4298 u56 56) u120 120),Z7554,(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1356 u92 92),Z5220,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R Z5703 u56 56) u120 120),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6567 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z564,(R Z4523 u103 103),(R Z7775 u64 64),Z564⟩,⟨(R u93 Z1532 93),(R (R Z5336 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2471 80),(R (R Z5839 u56 56) u120 120),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3395,(R Z6807 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z933,(R (R Z4694 u56 56) u120 120),Z933,Z933⟩,⟨(R Z1812 u103 103),Z5461,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6062,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,⟨Z3682,Z7044,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R Z7118 u92 92),(R u1 Z15 1)⟩,⟨Z989,Z4732,Z989,Z989⟩,⟨(R u44 Z1835 44),(R (R Z5495 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2678,(R Z6126 u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u76 Z175 76),Z4203,(R Z7361 u64 64),(R u76 Z175 76)⟩,⟨(R Z1195 u88 88),(R Z5165 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5629 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,Z6392,Z2990,Z2990⟩⟩,⟨⟨Z477,Z4366,Z7619,Z477⟩,⟨Z1422,Z5265,Z1422,Z1422⟩,⟨(R u109 Z2323 109),Z5740,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,(R Z6628 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z722,Z4572,Z722,Z722⟩,⟨(R u93 Z1583 93),Z5375,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2514 113),Z5866,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3491,(R Z6862 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R Z7162 u64 64),(R u65 Z34 65)⟩,⟨Z1005,Z5078,Z1005,Z1005⟩,⟨(R Z1870 u108 108),Z5527,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2778,Z6178,Z2778,Z2778⟩⟩,⟨⟨Z247,Z4236,Z7493,Z247⟩,⟨(R u29 Z1266 29),Z5185,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2183 u108 108),Z5652,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u123 Z3034 123),Z6440,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z504,Z4432,(R Z7706 u92 92),Z504⟩,⟨(R u93 Z1488 93),Z5296,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),(R (R Z5770 u56 56) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3303,Z6717,Z3303,Z3303⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5412 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R Z5986 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3575,Z6927,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R (R Z7247 u64 64) u92 92),(R u65 Z66 65)⟩,⟨Z1065,Z5103,Z1065,Z1065⟩,⟨(R u102 Z1966 102),(R Z5564 u103 103),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6238,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z309 8),Z4264,(R Z7530 u64 64),(R u8 Z309 8)⟩,⟨Z1329,Z5205,Z1329,Z1329⟩,⟨(R u44 Z2243 44),Z5688,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3066 44),Z6534,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u76 Z543 76),Z4491,Z7744,(R u76 Z543 76)⟩,⟨(R u29 Z1504 29),Z5314,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),(R Z5822 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3333,Z6742,Z3333,Z3333⟩⟩,⟨⟨Z906,Z4664,Z906,Z906⟩,⟨(R u102 Z1755 102),Z5444,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2579 49),(R Z6025 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3632,Z6995,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4168,Z7310,(R u1 Z103 1)⟩,⟨Z1140,Z5133,Z1140,Z1140⟩,⟨Z1999,Z5591,Z1999,Z1999⟩,⟨Z2965,Z6350,Z2965,Z2965⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4312,(R Z7579 u92 92),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1360,Z5228,Z1360,Z1360⟩,⟨(R u45 Z2297 45),Z5710,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3158,Z6578,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4530,Z7788,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1536 93),Z5340,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2482 u108 108),(R (R Z5847 u56 56) u120 120),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3424,(R Z6829 u92 92),Z3424,Z3424⟩⟩,⟨⟨Z957,Z4702,Z957,Z957⟩,⟨(R Z1817 u103 103),Z5468,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2649 u56 56),Z6070,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3710,(R Z7057 u92 92),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,Z7128,(R u65 Z21 65)⟩,⟨Z993,(R Z5065 u103 103),Z993,Z993⟩,⟨Z1847,(R (R Z5503 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z6134,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z183,Z4214,Z7367,Z183⟩,⟨(R Z1199 u88 88),(R Z5171 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2140 44),Z5635,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2994,(R Z6406 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z486 76),(R Z4392 u103 103),(R Z7631 u64 64),(R u76 Z486 76)⟩,⟨Z1431,(R (R Z5273 u56 56) u120 120),Z1431,Z1431⟩,⟨(R u109 Z2328 109),(R (R Z5747 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3235 u64 64),Z6664,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4579,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1593 93),Z5379,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),Z5938,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,(R Z6882 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,Z7179,(R u1 Z38 1)⟩,⟨Z1009,Z5085,Z1009,Z1009⟩,⟨(R u109 Z1917 109),(R (R Z5538 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,(R Z6190 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z281,Z4243,(R Z7500 u64 64),Z281⟩,⟨(R u93 Z1287 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,(R (R Z5659 u56 56) u120 120),Z2187,Z2187⟩,⟨(R u123 Z3041 123),(R Z6496 u92 92),(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨Z524,(R (R Z4454 u56 56) u120 120),(R Z7720 u92 92),Z524⟩,⟨(R u93 Z1492 93),Z5300,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2365 109),(R (R Z5775 u56 56) u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3312 u120 120),Z6722,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4643 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5420,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z5994,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3586,Z6951,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4122,Z7259,(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z5112,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1971 102),Z5571,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u123 (R u113 Z2921 113) 123),(R Z6250 u92 92),(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨Z343,Z4270,Z7536,Z343⟩,⟨Z1342,Z5210,Z1342,Z1342⟩,⟨(R u44 Z2248 44),Z5692,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u123 Z3079 123),Z6546,(R u123 Z3079 123),(R u123 Z3079 123)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4499 u56 56) u120 120),(R Z7758 u64 64),(R u76 Z547 76)⟩,⟨(R u29 Z1508 29),Z5320,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),(R Z5829 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3341,(R Z6768 u92 92),Z3341,Z3341⟩⟩,⟨⟨Z921,(R (R Z4679 u56 56) u120 120),Z921,Z921⟩,⟨Z1770,Z5451,Z1770,Z1770⟩,⟨(R u113 Z2602 113),Z6030,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3639,Z7013,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4175 u56 56) u120 120),Z7315,(R u65 Z117 65)⟩,⟨(R Z1145 u88 88),Z5138,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u8 Z2037 8),Z5603,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2975,Z6362,Z2975,Z2975⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4322,(R (R Z7587 u64 64) u92 92),(R u24 (R u8 Z372 8) 24)⟩,⟨(R Z1383 u59 59),(R Z5239 u103 103),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u45 Z2306 45),Z5714,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3181 u64 64),Z6586,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4539 u56 56) u120 120),Z7805,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),Z5347,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2495 49),Z5851,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3452,(R Z6836 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z968,(R (R Z4710 u56 56) u120 120),Z968,Z968⟩,⟨Z1821,Z5472,Z1821,Z1821⟩,⟨(R Z2653 u56 56),Z6084,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3729,Z7082,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3797,Z7137,(R u65 Z25 65)⟩,⟨Z997,(R (R Z5069 u56 56) u120 120),Z997,Z997⟩,⟨Z1854,Z5507,Z1854,Z1854⟩,⟨Z2731,Z6148,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z195 1),(R Z4224 u103 103),Z7383,(R u1 Z195 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5176,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2156,(R (R Z5639 u56 56) u120 120),Z2156,Z2156⟩,⟨Z2998,Z6414,Z2998,Z2998⟩⟩,⟨⟨Z495,(R (R Z4406 u56 56) u120 120),(R Z7692 u92 92),Z495⟩,⟨(R u29 Z1468 29),(R Z5287 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),Z5751,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3261,Z6676,Z3261,Z3261⟩⟩,⟨⟨Z776,Z4587,Z776,Z776⟩,⟨(R u24 Z1611 24),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2523 49),Z5962,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3506,Z6893,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R Z7204 u92 92),(R u1 Z42 1)⟩,⟨Z1031,(R Z5094 u103 103),Z1031,Z1031⟩,⟨(R u102 Z1956 102),(R (R Z5547 u56 56) u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2805,Z6200,Z2805,Z2805⟩⟩,⟨⟨(R u102 Z291 102),Z4248,(R Z7516 u92 92),(R u102 Z291 102)⟩,⟨Z1304,Z5193,Z1304,Z1304⟩,⟨(R Z2215 u59 59),Z5669,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u123 Z3045 123),(R Z6504 u92 92),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨(R Z534 u12 12),Z4466,(R (R Z7731 u64 64) u92 92),(R Z534 u12 12)⟩,⟨(R u93 Z1496 93),Z5306,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),(R (R Z5783 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3316 u120 120),(R Z6730 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4650,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1734 u38 38),Z5433,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2555 113),Z6006,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3596,Z6963,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4130,Z7269,(R u1 Z89 1)⟩,⟨(R u24 Z1096 24),Z5121,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u102 Z1975 102),(R (R Z5577 u56 56) u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u123 (R u113 Z2934 113) 123),Z6260,(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4288,Z7542,(R (R Z350 u72 72) u103 103)⟩,⟨Z1352,Z5215,Z1352,Z1352⟩,⟨(R u44 Z2256 44),Z5699,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R (R Z3104 u92 92) u108 108),Z6554,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z554,Z4510,Z7770,Z554⟩,⟨(R u93 Z1528 93),Z5328,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u44 Z2440 44),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3357,(R Z6795 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z925,Z4687,Z925,Z925⟩,⟨Z1789,Z5457,Z1789,Z1789⟩,⟨(R u123 (R u113 Z2612 113) 123),Z6048,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,⟨Z3647,(R Z7033 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4186,Z7323,(R u65 Z127 65)⟩,⟨(R u24 Z1154 24),Z5145,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u102 Z2067 102),Z5611,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2982,Z6370,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z434 65),(R Z4340 u103 103),Z7597,(R u65 Z434 65)⟩,⟨(R u123 Z1404 123),Z5245,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u109 Z2315 109),(R Z5731 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3197,(R Z6600 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z671,Z4548,(R Z7814 u64 64),Z671⟩,⟨(R u29 Z1565 29),(R Z5355 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),Z5856,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3460,Z6842,Z3460,Z3460⟩⟩,⟨⟨Z979,(R (R Z4715 u56 56) u120 120),Z979,Z979⟩,⟨(R u44 Z1826 44),(R Z5485 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2664,(R Z6098 u64 64),Z2664,Z2664⟩,⟨Z3735,Z7087,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,Z7099,(R u1 Z5 1)⟩,⟨Z985,Z4724,Z985,Z985⟩,⟨(R u44 Z1832 44),Z5491,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2675 u120 120),Z6114,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z141,Z4198,(R Z7347 u92 92),Z141⟩,⟨Z1192,(R (R Z5153 u56 56) u120 120),Z1192,Z1192⟩,⟨(R u109 Z2115 109),(R Z5625 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2987,Z6382,Z2987,Z2987⟩⟩,⟨⟨Z455,(R (R Z4354 u56 56) u120 120),Z7607,Z455⟩,⟨Z1417,Z5255,Z1417,Z1417⟩,⟨(R u109 Z2320 109),Z5736,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3207,Z6616,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z708 80),Z4565,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1580 93),(R (R Z5369 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),(R (R Z5863 u56 56) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3467,Z6857,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,Z7148,(R u65 Z30 65)⟩,⟨(R u24 Z1002 24),Z5074,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1866 u108 108),(R (R Z5517 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2769,(R Z6166 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),Z4231,(R Z7396 u64 64),(R u65 Z232 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5182,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2179,(R (R Z5648 u56 56) u120 120),Z2179,Z2179⟩,⟨(R u123 Z3031 123),Z6428,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R u76 Z500 76),Z4422,(R Z7700 u92 92),(R u76 Z500 76)⟩,⟨(R u93 Z1485 93),Z5292,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z5765 u103 103),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3297,(R Z6700 u64 64),Z3297,Z3297⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4627 u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5404 u56 56) u120 120),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2528 49),Z5976,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3566,Z6912,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,Z7221,(R u65 Z63 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5100,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u102 Z1963 102),(R Z5561 u103 103),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6220,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z302 8),Z4258,Z7523,(R u8 Z302 8)⟩,⟨Z1323,Z5201,Z1323,Z1323⟩,⟨Z2233,(R Z5684 u103 103),Z2233,Z2233⟩,⟨(R u123 Z3050 123),(R Z6520 u92 92),(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4482 u103 103),(R Z7740 u64 64),(R u76 Z539 76)⟩,⟨(R u29 Z1501 29),Z5311,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2396 45),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3324,Z6738,Z3324,Z3324⟩⟩,⟨⟨Z897,(R (R Z4659 u56 56) u120 120),Z897,Z897⟩,⟨(R u102 Z1750 102),Z5441,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2575,Z6016,Z2575,Z2575⟩,⟨Z3618,(R Z6986 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4146,(R Z7291 u64 64),(R u1 Z100 1)⟩,⟨Z1114,Z5127,Z1114,Z1114⟩,⟨Z1987,(R (R Z5583 u56 56) u120 120),Z1987,Z1987⟩,⟨Z2959,Z6284,Z2959,Z2959⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4300 u56 56) u120 120),(R Z7556 u64 64),(R u8 Z357 8)⟩,⟨(R Z1357 u92 92),Z5221,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z5704 u56 56) u120 120),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6568 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4525,Z7783,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1533 93),Z5337,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2476 80),Z5841,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3413,Z6810,Z3413,Z3413⟩⟩,⟨⟨Z934,(R (R Z4695 u56 56) u120 120),Z934,Z934⟩,⟨(R Z1813 u103 103),Z5463,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2617 113),Z6064,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3684,Z7045,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7119 u92 92),(R u1 Z18 1)⟩,⟨(R u24 Z990 24),Z5057,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u44 Z1836 44),Z5496,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2679 u120 120),(R Z6128 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u76 Z176 76),Z4206,Z7362,(R u76 Z176 76)⟩,⟨(R Z1196 u88 88),(R Z5167 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5630 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2991,(R Z6397 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z478,Z4370,Z7620,Z478⟩,⟨Z1424,Z5266,Z1424,Z1424⟩,⟨(R u109 Z2324 109),(R (R Z5743 u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3232 u59 59) u64 64),Z6654,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z724,(R (R Z4574 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1590 93),Z5376,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R (R Z5869 u56 56) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3493,Z6871,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3843,(R Z7171 u64 64),Z35⟩,⟨(R u24 Z1006 24),Z5081,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1871,(R (R Z5528 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u102 Z2779 102),Z6180,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u8 Z249 8),(R (R Z4238 u56 56) u120 120),Z7495,(R u8 Z249 8)⟩,⟨(R u29 Z1267 29),Z5186,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2184 u108 108),(R Z5655 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u123 Z3035 123),(R Z6445 u64 64),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z505,Z4448,(R Z7707 u92 92),Z505⟩,⟨(R u93 Z1489 93),Z5297,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),Z5771,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3306,Z6718,Z3306,Z3306⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5413 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R Z5988 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3581,(R Z6931 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,Z7251,(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z5108,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1967 102),(R (R Z5568 u56 56) u120 120),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6240,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z310 8),Z4266,Z7531,(R u8 Z310 8)⟩,⟨Z1330,Z5206,Z1330,Z1330⟩,⟨(R u44 Z2244 44),(R (R Z5689 u56 56) u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3067,Z6536,Z3067,Z3067⟩⟩,⟨⟨(R u76 Z544 76),Z4494,Z7745,(R u76 Z544 76)⟩,⟨(R u29 Z1505 29),Z5315,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3335,(R Z6747 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z907,Z4668,Z907,Z907⟩,⟨(R u102 Z1756 102),Z5447,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2587 49),(R Z6026 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3633,(R Z7000 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4170,Z7311,(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),(R (R Z5134 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2001,Z5593,Z2001,Z2001⟩,⟨Z2967,Z6352,Z2967,Z2967⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4314,(R Z7580 u92 92),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1366,Z5230,Z1366,Z1366⟩,⟨(R u45 Z2299 45),Z5711,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3175,Z6580,Z3175,Z3175⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4531,(R Z7790 u64 64),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1552,Z5342,Z1552,Z1552⟩,⟨(R u49 Z2490 49),(R (R Z5848 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3427,(R Z6830 u92 92),Z3427,Z3427⟩⟩,⟨⟨Z959,Z4704,Z959,Z959⟩,⟨Z1818,(R (R Z5469 u56 56) u120 120),Z1818,Z1818⟩,⟨(R Z2650 u56 56),Z6078,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3719,Z7059,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3769,Z7129,(R u65 Z22 65)⟩,⟨(R u24 Z994 24),Z5066,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1848,(R (R Z5504 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2713 113),Z6136,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z187 76),Z4215,(R Z7369 u64 64),(R u76 Z187 76)⟩,⟨Z1200,Z5173,Z1200,Z1200⟩,⟨(R u44 Z2150 44),Z5636,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2995,(R Z6408 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z488 76),Z4394,(R Z7688 u92 92),(R u76 Z488 76)⟩,⟨(R Z1437 u12 12),Z5275,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2329,(R (R Z5748 u56 56) u120 120),Z2329,Z2329⟩,⟨(R u123 Z3242 123),(R Z6670 u64 64),(R u123 Z3242 123),(R u123 Z3242 123)⟩⟩,⟨⟨(R u80 Z755 80),Z4580,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1594 93),Z5380,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),Z5954,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,Z6887,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7180,(R u1 Z39 1)⟩,⟨Z1018,Z5086,Z1018,Z1018⟩,⟨(R u102 Z1951 102),Z5540,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2801,(R Z6192 u92 92),Z2801,Z2801⟩⟩,⟨⟨(R u102 Z282 102),Z4244,(R Z7512 u92 92),(R u102 Z282 102)⟩,⟨(R u93 Z1292 93),Z5190,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2188 u108 108),Z5660,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u123 Z3042 123),(R Z6498 u92 92),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z529,(R (R Z4456 u56 56) u120 120),(R (R Z7722 u64 64) u92 92),Z529⟩,⟨(R u93 Z1493 93),Z5302,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z5776,Z2382,Z2382⟩,⟨Z3313,Z6723,Z3313,Z3313⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4644 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5427 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z5996,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3589,Z6953,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4124,Z7262,(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),Z5113,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1972 102),(R (R Z5573 u56 56) u120 120),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2927 113),(R Z6252 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4272,(R Z7538 u64 64),(R Z347 u72 72)⟩,⟨Z1343,Z5211,Z1343,Z1343⟩,⟨(R u44 Z2250 44),Z5693,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u123 Z3080 123),Z6548,(R u123 Z3080 123),(R u123 Z3080 123)⟩⟩,⟨⟨(R u76 Z548 76),Z4506,Z7760,(R u76 Z548 76)⟩,⟨(R u29 Z1509 29),(R (R Z5323 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2424 109),(R Z5831 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3351,Z6771,Z3351,Z3351⟩⟩,⟨⟨Z922,(R (R Z4680 u56 56) u120 120),Z922,Z922⟩,⟨Z1786,Z5452,Z1786,Z1786⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6034,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,⟨Z3641,(R Z7015 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4176 u56 56) u120 120),Z7317,(R u65 Z118 65)⟩,⟨Z1146,Z5141,Z1146,Z1146⟩,⟨(R u8 Z2039 8),(R (R Z5604 u56 56) u120 120),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2976,Z6364,Z2976,Z2976⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4326,Z7589,(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1386 u59 59),Z5242,(R Z1386 u59 59),(R Z1386 u59 59)⟩,⟨(R u45 Z2312 45),(R Z5725 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),Z6588,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4540 u56 56) u120 120),(R Z7807 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z5348 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2496 49),Z5852,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3454,(R (R Z6838 u64 64) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z969,(R (R Z4711 u56 56) u120 120),Z969,Z969⟩,⟨Z1822,(R Z5481 u103 103),Z1822,Z1822⟩,⟨(R Z2654 u56 56),Z6086,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3730,(R Z7084 u92 92),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,Z7139,(R u65 Z26 65)⟩,⟨Z998,Z5070,Z998,Z998⟩,⟨Z1857,Z5508,Z1857,Z1857⟩,⟨Z2734,Z6150,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z201 1),Z4226,Z7385,(R u1 Z201 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5177,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2161,(R (R Z5643 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u123 Z3026 123),Z6416,(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4408 u56 56) u120 120),(R Z7694 u92 92),(R u76 Z496 76)⟩,⟨(R u29 Z1473 29),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),Z5752,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3291,Z6678,Z3291,Z3291⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4588,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u24 Z1617 24),(R Z5396 u103 103),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2524 49),Z5964,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,(R Z6900 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,Z7206,(R u1 Z43 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5095,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u102 Z1957 102),Z5548,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2807,Z6202,Z2807,Z2807⟩⟩,⟨⟨(R u102 Z292 102),Z4250,(R Z7517 u92 92),(R u102 Z292 102)⟩,⟨Z1307,Z5194,Z1307,Z1307⟩,⟨(R u123 Z2229 123),(R Z5680 u103 103),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u123 Z3046 123),(R Z6510 u92 92),(R u123 Z3046 123),(R u123 Z3046 123)⟩⟩,⟨⟨(R Z535 u12 12),Z4468,Z7733,(R Z535 u12 12)⟩,⟨(R u93 Z1497 93),(R (R Z5307 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),(R (R Z5784 u56 56) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3318,Z6732,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4651,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1735 u38 38),(R Z5435 u103 103),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2556 113),Z6008,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,Z6966,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4134,(R Z7271 u64 64),(R u1 Z90 1)⟩,⟨(R u24 Z1099 24),Z5122,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u102 Z1976 102),Z5578,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2939 113),Z6272,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4292,Z7543,(R (R Z351 u72 72) u103 103)⟩,⟨Z1353,Z5216,Z1353,Z1353⟩,⟨(R u44 Z2259 44),Z5700,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3105,Z6556,Z3105,Z3105⟩⟩,⟨⟨Z555,Z4512,Z7771,Z555⟩,⟨(R u93 Z1529 93),Z5329,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u44 Z2446 44),(R Z5835 u103 103),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3359,Z6798,Z3359,Z3359⟩⟩,⟨⟨Z926,Z4688,Z926,Z926⟩,⟨Z1799,Z5458,Z1799,Z1799⟩,⟨(R u113 Z2613 113),Z6050,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3649,(R Z7035 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4188,Z7326,(R u65 Z128 65)⟩,⟨(R u24 Z1155 24),Z5146,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5613 u56 56) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2983,Z6371,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z440 65),Z4342,Z7599,(R u65 Z440 65)⟩,⟨(R u123 Z1406 123),Z5246,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u109 Z2316 109),Z5732,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3199,Z6606,Z3199,Z3199⟩⟩,⟨⟨(R Z692 u16 16),Z4550,(R Z7816 u64 64),(R Z692 u16 16)⟩,⟨(R u29 Z1566 29),Z5358,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),(R (R Z5857 u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3462,(R Z6847 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z980,(R (R Z4716 u56 56) u120 120),Z980,Z980⟩,⟨(R u44 Z1827 44),(R Z5486 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2668,(R Z6100 u64 64),Z2668,Z2668⟩,⟨Z3738,Z7089,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,Z7101,(R u1 Z9 1)⟩,⟨Z986,Z4727,Z986,Z986⟩,⟨(R u44 Z1833 44),Z5492,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2676 u120 120),Z6115,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u8 Z160 8),Z4200,(R (R Z7352 u64 64) u92 92),(R u8 Z160 8)⟩,⟨Z1193,Z5154,Z1193,Z1193⟩,⟨(R u109 Z2116 109),(R Z5627 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2988,Z6384,Z2988,Z2988⟩⟩,⟨⟨Z459,(R (R Z4356 u56 56) u120 120),Z7608,Z459⟩,⟨Z1418,Z5261,Z1418,Z1418⟩,⟨(R u109 Z2321 109),Z5737,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3208,Z6620,Z3208,Z3208⟩⟩,⟨⟨Z714,Z4566,Z714,Z714⟩,⟨(R u93 Z1581 93),Z5371,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),(R (R Z5864 u56 56) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3488,Z6859,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z7149,(R u65 Z31 65)⟩,⟨Z1003,Z5076,Z1003,Z1003⟩,⟨(R Z1868 u108 108),Z5525,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u102 Z2770 102),(R Z6168 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z233 65),Z4232,(R Z7490 u92 92),(R u65 Z233 65)⟩,⟨Z1254,(R (R Z5183 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2180,(R (R Z5649 u56 56) u120 120),Z2180,Z2180⟩,⟨(R u123 Z3032 123),Z6430,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R u76 Z501 76),Z4429,(R Z7702 u92 92),(R u76 Z501 76)⟩,⟨(R u93 Z1486 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),(R Z5766 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3300,(R Z6708 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R u80 Z813 80),(R Z4628 u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5408 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z5978,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3569,Z6918,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R Z7239 u92 92),(R u65 Z64 65)⟩,⟨Z1042,Z5101,Z1042,Z1042⟩,⟨(R u102 Z1964 102),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z2835 u120 120),Z6224,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u8 Z305 8),Z4260,Z7525,(R u8 Z305 8)⟩,⟨Z1327,Z5203,Z1327,Z1327⟩,⟨(R u123 Z2235 123),(R Z5685 u103 103),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u123 Z3051 123),(R Z6524 u92 92),(R u123 Z3051 123),(R u123 Z3051 123)⟩⟩,⟨⟨(R u76 Z541 76),Z4486,Z7742,(R u76 Z541 76)⟩,⟨(R u29 Z1502 29),Z5312,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2397 45),(R Z5820 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3325,Z6739,Z3325,Z3325⟩⟩,⟨⟨Z904,(R (R Z4660 u56 56) u120 120),Z904,Z904⟩,⟨(R u102 Z1751 102),Z5442,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2576 49),Z6018,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3619,(R Z6987 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4152,Z7307,(R u1 Z101 1)⟩,⟨Z1127,Z5131,Z1127,Z1127⟩,⟨Z1989,Z5588,Z1989,Z1989⟩,⟨Z2962,(R Z6290 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4306,(R Z7560 u64 64),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1358,Z5222,Z1358,Z1358⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5705,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6570,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z593 76),Z4526,Z7784,(R u76 Z593 76)⟩,⟨(R u93 Z1534 93),Z5338,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2477 80),Z5842,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3417,Z6812,Z3417,Z3417⟩⟩,⟨⟨Z936,(R (R Z4696 u56 56) u120 120),Z936,Z936⟩,⟨(R Z1814 u103 103),(R Z5465 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,Z6066,Z2628,Z2628⟩,⟨Z3688,Z7047,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R Z7120 u92 92),(R u65 Z19 65)⟩,⟨Z991,Z5058,Z991,Z991⟩,⟨(R u44 Z1838 44),Z5498,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2680 u120 120),Z6130,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u76 Z181 76),Z4207,Z7364,(R u76 Z181 76)⟩,⟨(R Z1197 u88 88),(R (R (R Z5168 u56 56) u103 103) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2133,(R Z5631 u103 103),Z2133,Z2133⟩,⟨Z2992,(R Z6398 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R Z480 u12 12),Z4374,(R Z7622 u64 64),(R Z480 u12 12)⟩,⟨Z1426,Z5267,Z1426,Z1426⟩,⟨(R u109 Z2325 109),Z5744,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3233 u59 59) u64 64),Z6656,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4575 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1591 93),Z5377,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),(R (R Z5870 u56 56) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,(R Z6873 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,Z7174,(R u1 Z36 1)⟩,⟨(R u24 Z1007 24),Z5083,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5529,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u102 Z2780 102),Z6182,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4239 u56 56) u120 120),Z7496,(R u8 Z261 8)⟩,⟨(R u93 Z1281 93),(R (R Z5187 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2185 u108 108),Z5656,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u123 Z3037 123),(R Z6448 u64 64),(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨Z510,Z4450,(R Z7709 u92 92),Z510⟩,⟨(R u93 Z1490 93),Z5298,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5772,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3309,(R Z6720 u92 92),Z3309,Z3309⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4639 u103 103),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5414 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z5990,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3582,(R Z6948 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R Z7256 u64 64),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),Z5110,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1968 102),Z5569,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2839 u103 103),Z6242,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z320,Z4268,Z7533,Z320⟩,⟨Z1332,Z5207,Z1332,Z1332⟩,⟨(R u44 Z2245 44),Z5690,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3068 44),Z6538,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u76 Z545 76),Z4496,(R Z7747 u64 64),(R u76 Z545 76)⟩,⟨(R u29 Z1506 29),Z5316,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),(R Z5827 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3337,Z6758,Z3337,Z3337⟩⟩,⟨⟨Z908,Z4672,Z908,Z908⟩,⟨Z1762,Z5448,Z1762,Z1762⟩,⟨(R u49 Z2588 49),(R Z6027 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3635,Z7001,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4172,Z7312,(R u65 Z115 65)⟩,⟨(R Z1143 u88 88),Z5135,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2002,(R (R Z5594 u56 56) u120 120),Z2002,Z2002⟩,⟨Z2970,(R Z6358 u92 92),Z2970,Z2970⟩⟩,⟨⟨(R u8 Z366 8),Z4316,(R Z7582 u92 92),(R u8 Z366 8)⟩,⟨Z1368,(R (R Z5231 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u45 Z2304 45),Z5712,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3179 u64 64),Z6582,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4536,(R Z7795 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,(R Z5344 u103 103),Z1553,Z1553⟩,⟨(R u49 Z2493 49),(R (R Z5849 u56 56) u120 120),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3430,(R Z6831 u92 92),Z3430,Z3430⟩⟩,⟨⟨Z960,Z4706,Z960,Z960⟩,⟨Z1819,Z5470,Z1819,Z1819⟩,⟨(R Z2651 u56 56),Z6080,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3725,Z7060,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,Z7131,(R u65 Z23 65)⟩,⟨(R u24 Z995 24),Z5067,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1850,(R (R Z5505 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2714 113),Z6138,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z190 u72 72),Z4216,Z7371,(R Z190 u72 72)⟩,⟨(R u24 Z1203 24),(R (R Z5174 u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 Z2151 44),Z5637,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2996,Z6410,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z489 76),Z4397,(R Z7689 u92 92),(R u76 Z489 76)⟩,⟨(R Z1438 u12 12),(R Z5285 u103 103),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2330 45),(R (R Z5749 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u123 Z3244 123),(R Z6672 u64 64),(R u123 Z3244 123),(R u123 Z3244 123)⟩⟩,⟨⟨(R u80 Z758 80),Z4583,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1595 93),Z5381,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2521 113),Z5956,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3503,(R Z6890 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7182,(R u1 Z40 1)⟩,⟨Z1019,Z5089,Z1019,Z1019⟩,⟨(R u102 Z1953 102),(R Z5543 u103 103),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2802,Z6194,Z2802,Z2802⟩⟩,⟨⟨(R u102 Z283 102),Z4246,(R Z7513 u92 92),(R u102 Z283 102)⟩,⟨(R u93 Z1293 93),Z5191,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,Z5662,Z2189,Z2189⟩,⟨(R u123 Z3043 123),(R Z6500 u92 92),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z531,Z4462,(R (R Z7726 u64 64) u92 92),Z531⟩,⟨(R u93 Z1494 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z5777,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3314 u120 120),Z6725,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4647 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,Z5428,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z5998,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3591,Z6954,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z87,Z4126,(R Z7264 u64 64),Z87⟩,⟨(R u93 Z1088 93),Z5114,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z1973 102),Z5575,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2928 113),Z6256,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4274,Z7540,(R (R Z348 u72 72) u103 103)⟩,⟨Z1350,Z5212,Z1350,Z1350⟩,⟨(R u44 Z2253 44),(R (R Z5694 u56 56) u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u123 Z3083 123),Z6550,(R u123 Z3083 123),(R u123 Z3083 123)⟩⟩,⟨⟨Z550,Z4507,(R Z7765 u64 64),Z550⟩,⟨(R u29 Z1510 29),Z5324,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2433 u103 103),(R (R (R Z5832 u56 56) u103 103) u120 120),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3352,(R Z6778 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z923,Z4683,Z923,Z923⟩,⟨Z1787,Z5453,Z1787,Z1787⟩,⟨(R u113 Z2604 113),Z6038,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3642,(R Z7026 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4180,(R Z7319 u64 64),(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),Z5143,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u8 Z2048 8),Z5607,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2978,Z6366,Z2978,Z2978⟩⟩,⟨⟨Z406,Z4332,Z7591,Z406⟩,⟨(R u123 Z1401 123),(R (R Z5243 u56 56) u120 120),(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R u109 Z2313 109),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,Z6592,Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4543,Z7808,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),Z5349,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2499 49),(R (R Z5853 u56 56) u120 120),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3456,Z6839,Z3456,Z3456⟩⟩,⟨⟨Z970,(R (R Z4712 u56 56) u120 120),Z970,Z970⟩,⟨(R u44 Z1823 44),(R Z5482 u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2662,Z6088,Z2662,Z2662⟩,⟨Z3732,Z7085,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R Z7144 u64 64),(R u65 Z27 65)⟩,⟨Z999,Z5071,Z999,Z999⟩,⟨Z1860,(R Z5513 u103 103),Z1860,Z1860⟩,⟨Z2743,Z6154,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z221 65),Z4227,(R Z7387 u64 64),(R u65 Z221 65)⟩,⟨(R u24 Z1212 24),Z5178,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2170,Z5644,Z2170,Z2170⟩,⟨(R u123 Z3028 123),Z6418,(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨(R u76 Z497 76),Z4414,(R (R Z7696 u64 64) u92 92),(R u76 Z497 76)⟩,⟨(R u29 Z1476 29),(R Z5289 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2336 45),(R Z5761 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3293,Z6680,Z3293,Z3293⟩⟩,⟨⟨(R u80 Z806 80),(R Z4622 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5397,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z5966,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3521,Z6903,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,Z7207,(R u1 Z44 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5096,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u102 Z1960 102),Z5549,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2809 u56 56),Z6212,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u102 Z293 102),Z4251,(R Z7519 u92 92),(R u102 Z293 102)⟩,⟨Z1317,Z5196,Z1317,Z1317⟩,⟨Z2230,(R Z5681 u103 103),Z2230,Z2230⟩,⟨(R u123 Z3047 123),(R Z6512 u92 92),(R u123 Z3047 123),(R u123 Z3047 123)⟩⟩,⟨⟨(R Z536 u12 12),Z4470,Z7735,(R Z536 u12 12)⟩,⟨(R u93 Z1498 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2393 45),(R (R Z5785 u56 56) u120 120),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3319,Z6734,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4652,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z5437,Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6010,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3614,(R Z6970 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4140,Z7278,(R u1 Z91 1)⟩,⟨(R u24 Z1107 24),(R (R Z5123 u56 56) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1978,Z5580,Z1978,Z1978⟩,⟨Z2946,Z6274,Z2946,Z2946⟩⟩,⟨⟨(R Z352 u103 103),Z4294,(R Z7545 u64 64),(R Z352 u103 103)⟩,⟨(R Z1354 u92 92),(R (R Z5218 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2263 44),Z5701,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6560,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z556,Z4515,Z7772,Z556⟩,⟨(R u93 Z1530 93),Z5330,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5836 u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3373,Z6800,Z3373,Z3373⟩⟩,⟨⟨Z927,Z4692,Z927,Z927⟩,⟨Z1800,Z5459,Z1800,Z1800⟩,⟨(R u113 Z2614 113),(R Z6058 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3651,Z7039,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4190,Z7327,(R u65 Z129 65)⟩,⟨(R u24 Z1158 24),Z5147,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2083,Z5614,Z2083,Z2083⟩,⟨Z2984,Z6372,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z441 65),Z4345,Z7602,(R u65 Z441 65)⟩,⟨(R Z1407 u92 92),Z5247,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2317 109),Z5733,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3201,Z6608,Z3201,Z3201⟩⟩,⟨⟨(R Z693 u16 16),Z4551,(R Z7841 u64 64),(R Z693 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5359 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),(R (R Z5858 u56 56) u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3463,Z6848,Z3463,Z3463⟩⟩,⟨⟨Z981,(R (R Z4719 u56 56) u120 120),Z981,Z981⟩,⟨Z1828,(R Z5487 u103 103),Z1828,Z1828⟩,⟨Z2669,Z6102,Z2669,Z2669⟩,⟨Z3739,Z7091,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3761,(R Z7106 u64 64),(R u1 Z12 1)⟩,⟨Z988,Z4730,Z988,Z988⟩,⟨Z1834,Z5493,Z1834,Z1834⟩,⟨(R Z2677 u120 120),Z6118,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z165 u12 12),Z4202,Z7356,(R Z165 u12 12)⟩,⟨Z1194,Z5155,Z1194,Z1194⟩,⟨(R u109 Z2121 109),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2989,Z6386,Z2989,Z2989⟩⟩,⟨⟨Z476,Z4362,(R Z7611 u64 64),Z476⟩,⟨Z1420,(R (R Z5264 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u109 Z2322 109),(R (R Z5739 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3209,(R Z6626 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z715,Z4568,Z715,Z715⟩,⟨(R u93 Z1582 93),Z5372,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),(R (R Z5865 u56 56) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3489,Z6860,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R Z7151 u64 64),(R u65 Z32 65)⟩,⟨Z1004,Z5077,Z1004,Z1004⟩,⟨(R Z1869 u108 108),Z5526,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u102 Z2777 102),Z6170,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z244,Z4234,Z7492,Z244⟩,⟨(R u29 Z1255 29),Z5184,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,Z5650,Z2182,Z2182⟩,⟨(R u123 Z3033 123),Z6434,(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z502,Z4430,(R (R Z7704 u64 64) u92 92),Z502⟩,⟨(R u93 Z1487 93),Z5295,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5768,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3302,Z6713,Z3302,Z3302⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4632 u103 103),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5409,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z5980,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3574,Z6924,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R Z7240 u92 92),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),Z5102,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1965 102),(R Z5563 u103 103),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6232 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z308 8),Z4262,Z7526,(R u8 Z308 8)⟩,⟨Z1328,(R (R Z5204 u56 56) u120 120),Z1328,Z1328⟩,⟨(R Z2237 u108 108),(R Z5686 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3052,(R (R Z6532 u64 64) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u76 Z542 76),Z4487,Z7743,(R u76 Z542 76)⟩,⟨(R u29 Z1503 29),Z5313,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2398 45),(R Z5821 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3328,Z6740,Z3328,Z3328⟩⟩,⟨⟨Z905,Z4663,Z905,Z905⟩,⟨Z1753,Z5443,Z1753,Z1753⟩,⟨(R u49 Z2578 49),Z6020,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3620,(R (R Z6991 u64 64) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4164,(R Z7309 u92 92),(R u1 Z102 1)⟩,⟨Z1138,Z5132,Z1138,Z1138⟩,⟨Z1996,(R Z5590 u103 103),Z1996,Z1996⟩,⟨Z2964,(R Z6292 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u8 Z360 8),Z4308,(R Z7565 u64 64),(R u8 Z360 8)⟩,⟨(R Z1359 u92 92),Z5225,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5707,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6572,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4527,(R Z7786 u64 64),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1535 93),Z5339,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2481 80),(R (R Z5843 u56 56) u120 120),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3422,(R Z6817 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z941,Z4700,Z941,Z941⟩,⟨Z1815,Z5466,Z1815,Z1815⟩,⟨Z2648,Z6068,Z2648,Z2648⟩,⟨Z3689,Z7054,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R (R Z7127 u64 64) u92 92),(R u65 Z20 65)⟩,⟨Z992,Z5060,Z992,Z992⟩,⟨Z1845,(R (R Z5499 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u49 Z2682 49),Z6132,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z182 76),Z4210,Z7365,(R u76 Z182 76)⟩,⟨(R Z1198 u88 88),(R Z5169 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,(R (R Z5634 u56 56) u120 120),Z2136,Z2136⟩,⟨Z2993,(R Z6400 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R Z483 u12 12),Z4378,(R Z7626 u64 64),(R Z483 u12 12)⟩,⟨Z1428,(R Z5269 u103 103),Z1428,Z1428⟩,⟨(R u109 Z2326 109),Z5746,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3234 u59 59) u64 64),Z6660,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4576 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),(R (R Z5871 u56 56) u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,(R Z6877 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,Z7175,(R u1 Z37 1)⟩,⟨(R u24 Z1008 24),(R (R Z5084 u56 56) u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5537,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R Z2782 u120 120),Z6184,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4240 u56 56) u120 120),Z7498,(R Z272 u38 38)⟩,⟨(R u93 Z1286 93),(R (R Z5188 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2186 u108 108),Z5658,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u123 Z3038 123),(R Z6494 u92 92),(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩,⟨⟨Z512,Z4452,(R (R Z7711 u64 64) u92 92),Z512⟩,⟨(R u93 Z1491 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z5773,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨(R Z3311 u120 120),Z6721,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4640 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5416,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z5992,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3585,Z6950,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,Z7257,(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R (R Z5111 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1969 102),Z5570,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2893,Z6244,Z2893,Z2893⟩⟩,⟨⟨Z340,Z4269,Z7534,Z340⟩,⟨Z1341,Z5209,Z1341,Z1341⟩,⟨(R u44 Z2247 44),Z5691,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u44 Z3072 44),Z6540,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4498 u56 56) u120 120),Z7756,(R u76 Z546 76)⟩,⟨(R u29 Z1507 29),(R Z5319 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3339,(R Z6763 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z920,Z4676,Z920,Z920⟩,⟨Z1765,(R (R Z5450 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R Z6028 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3637,(R Z7008 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4174 u56 56) u120 120),Z7314,(R u65 Z116 65)⟩,⟨(R Z1144 u88 88),Z5136,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2030,(R Z5600 u103 103),Z2030,Z2030⟩,⟨Z2973,(R Z6360 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4318,(R Z7585 u92 92),(R u24 (R u8 Z369 8) 24)⟩,⟨(R Z1382 u59 59),Z5232,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u45 Z2305 45),(R (R Z5713 u56 56) u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3180 u64 64),Z6584,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4538 u56 56) u120 120),Z7804,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z5345,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2494 49),Z5850,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3451,(R Z6833 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z967,Z4708,Z967,Z967⟩,⟨(R u44 Z1820 44),Z5471,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2652,Z6082,Z2652,Z2652⟩,⟨Z3726,(R Z7067 u64 64),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R Z7136 u64 64),(R u65 Z24 65)⟩,⟨(R u24 Z996 24),Z5068,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1851,Z5506,Z1851,Z1851⟩,⟨(R u113 Z2719 113),Z6146,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,(R Z4222 u103 103),(R Z7376 u64 64),Z194⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5175,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u44 Z2152 44),Z5638,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2997,Z6412,Z2997,Z2997⟩⟩,⟨⟨Z491,Z4402,(R Z7691 u92 92),Z491⟩,⟨(R Z1439 u12 12),(R Z5286 u103 103),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2332 45),Z5750,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u123 Z3255 123),Z6674,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨(R u80 Z759 80),Z4584,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1606,(R Z5392 u103 103),Z1606,Z1606⟩,⟨Z2522,Z5958,Z2522,Z2522⟩,⟨Z3505,Z6892,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,Z7185,(R u1 Z41 1)⟩,⟨Z1025,Z5090,Z1025,Z1025⟩,⟨(R u102 Z1954 102),Z5545,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2804,Z6196,Z2804,Z2804⟩⟩,⟨⟨Z290,Z4247,(R Z7514 u92 92),Z290⟩,⟨(R u93 Z1299 93),Z5192,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2198 44),(R (R Z5668 u56 56) u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u123 Z3044 123),(R Z6502 u92 92),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R Z533 u12 12),Z4463,(R (R Z7729 u64 64) u92 92),(R Z533 u12 12)⟩,⟨(R u93 Z1495 93),Z5304,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2384 45),(R (R Z5779 u56 56) u120 120),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3315 u120 120),Z6728,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4648 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1733 u38 38),Z5432,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2554 113),Z6000,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3595,(R Z6958 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z4128,Z7266,Z88⟩,⟨Z1095,Z5116,Z1095,Z1095⟩,⟨(R u102 Z1974 102),Z5576,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u123 (R u113 Z2933 113) 123),Z6258,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4276,Z7541,(R (R Z349 u72 72) u103 103)⟩,⟨Z1351,(R Z5214 u103 103),Z1351,Z1351⟩,⟨(R u44 Z2254 44),(R (R Z5698 u56 56) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3089,Z6552,Z3089,Z3089⟩⟩,⟨⟨Z551,Z4508,(R Z7767 u64 64),Z551⟩,⟨(R u93 Z1527 93),Z5325,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,(R (R (R Z5833 u56 56) u103 103) u120 120),Z2435,Z2435⟩,⟨Z3355,Z6793,Z3355,Z3355⟩⟩,⟨⟨Z924,Z4684,Z924,Z924⟩,⟨Z1788,Z5454,Z1788,Z1788⟩,⟨(R u113 Z2605 113),Z6046,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3644,(R Z7030 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4184,(R Z7321 u92 92),(R u65 Z126 65)⟩,⟨Z1148,(R (R Z5144 u56 56) u120 120),Z1148,Z1148⟩,⟨(R (R Z2051 u38 38) u56 56),Z5610,(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨Z2979,Z6368,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z408 1),(R Z4338 u103 103),(R Z7596 u64 64),(R u1 Z408 1)⟩,⟨(R u123 Z1402 123),Z5244,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R u109 Z2314 109),(R Z5729 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3195,(R Z6598 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4547,Z7809,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z5353,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z5854,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3458,Z6840,Z3458,Z3458⟩⟩,⟨⟨Z971,(R (R Z4714 u56 56) u120 120),Z971,Z971⟩,⟨Z1824,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1824,Z1824⟩,⟨Z2663,Z6092,Z2663,Z2663⟩,⟨Z3733,Z7086,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3811,Z7146,(R u65 Z28 65)⟩,⟨(R u24 Z1000 24),Z5072,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1863,Z5514,Z1863,Z1863⟩,⟨(R (R Z2757 u38 38) u56 56),Z6156,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4228,(R Z7391 u64 64),(R u65 Z226 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5179 u56 56) u120 120),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2171,Z5645,Z2171,Z2171⟩,⟨(R u123 Z3029 123),Z6420,(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨(R u76 Z498 76),Z4418,(R Z7697 u92 92),(R u76 Z498 76)⟩,⟨(R u29 Z1483 29),(R Z5290 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),(R Z5762 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3294,(R Z6688 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u80 Z807 80),(R Z4623 u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1642 80),(R (R Z5399 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2526 49),Z5968,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3563,(R Z6906 u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,Z7209,(R u1 Z45 1)⟩,⟨(R Z1039 u92 92),(R (R Z5098 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u102 Z1961 102),Z5550,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2828,Z6214,Z2828,Z2828⟩⟩,⟨⟨(R Z294 u72 72),Z4252,(R (R Z7521 u64 64) u92 92),(R Z294 u72 72)⟩,⟨Z1321,Z5197,Z1321,Z1321⟩,⟨(R u123 Z2231 123),(R Z5682 u103 103),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u123 Z3048 123),(R Z6514 u92 92),(R u123 Z3048 123),(R u123 Z3048 123)⟩⟩,⟨⟨(R Z537 u12 12),Z4474,Z7736,(R Z537 u12 12)⟩,⟨(R u93 Z1499 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z5786,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3320,Z6735,Z3320,Z3320⟩⟩,⟨⟨Z883,Z4656,Z883,Z883⟩,⟨(R Z1737 u38 38),Z5438,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2558 113),Z6012,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3615,(R Z6982 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4142,Z7280,(R u1 Z92 1)⟩,⟨(R u24 Z1108 24),Z5125,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1983,(R (R Z5581 u56 56) u120 120),Z1983,Z1983⟩,⟨Z2953,Z6276,Z2953,Z2953⟩⟩,⟨⟨(R u8 Z354 8),Z4296,Z7552,(R u8 Z354 8)⟩,⟨(R Z1355 u92 92),Z5219,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z5702 u56 56) u120 120),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6566 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z557,(R Z4522 u103 103),Z7773,Z557⟩,⟨(R u93 Z1531 93),(R Z5332 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2470 80),(R Z5837 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3393,(R Z6805 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z932,(R (R Z4693 u56 56) u120 120),Z932,Z932⟩,⟨Z1801,(R (R Z5460 u56 56) u120 120),Z1801,Z1801⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z6060 u92 92),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,⟨Z3680,(R Z7042 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4194,(R Z7344 u92 92),(R u65 Z130 65)⟩,⟨Z1167,(R Z5149 u103 103),Z1167,Z1167⟩,⟨(R u45 Z2084 45),Z5615,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2985,Z6378,Z2985,Z2985⟩⟩,⟨⟨(R u65 Z446 65),Z4350,(R Z7604 u64 64),(R u65 Z446 65)⟩,⟨Z1414,Z5253,Z1414,Z1414⟩,⟨(R u109 Z2318 109),(R (R Z5734 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3205,Z6610,Z3205,Z3205⟩⟩,⟨⟨(R Z694 u16 16),(R Z4559 u103 103),(R Z7847 u64 64),(R Z694 u16 16)⟩,⟨(R u29 Z1568 29),Z5362,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),(R (R Z5859 u56 56) u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3464,Z6850,Z3464,Z3464⟩⟩,⟨⟨Z983,(R (R Z4720 u56 56) u120 120),Z983,Z983⟩,⟨(R u44 Z1829 44),Z5488,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2670,Z6106,Z2670,Z2670⟩,⟨Z3741,Z7092,Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38575 ok38575)
