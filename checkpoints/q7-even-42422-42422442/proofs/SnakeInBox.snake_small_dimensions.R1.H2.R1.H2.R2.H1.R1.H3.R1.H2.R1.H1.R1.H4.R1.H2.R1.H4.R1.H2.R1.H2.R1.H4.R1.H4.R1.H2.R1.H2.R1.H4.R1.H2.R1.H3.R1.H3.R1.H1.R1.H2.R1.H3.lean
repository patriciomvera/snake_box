import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s14190 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1130534363923857512) (lf 57349) (lf 57349)) (lf 55531042086981) (lf 16040943791) (lf 17046986878)) (node (node (lf 9597722761) (lf 1153051257985663012) (lf 9597722761) (lf 9597722761)) (lf 16040730823) (lf 140204310192311) (lf 16912842876)) (node (lf 10773348927598900822020) (lf 778323) (lf 3178765) (lf 698140414741495816)) (node (lf 1098981675319574692) (lf 8929278100447367282850) (lf 3285391) (lf 1062940781927301158))) (node (node (node (lf 10000343173) (lf 7305793433487435923464) (lf 10000343173) (lf 10000343173)) (lf 12027736550504384708614) (lf 1657385143260479568) (lf 117660831187030)) (node (node (lf 29139004465171) (lf 114355115524152) (lf 29139004465171) (lf 29139004465171)) (lf 5839167571) (lf 140754200477940) (lf 136351119769672)) (node (lf 466983) (lf 1663131) (lf 3408159) (lf 1044920334828765192)) (node (lf 66524279136309) (lf 7986815079) (lf 3506557) (lf 138005084799032))) (node (node (node (lf 4765048839) (lf 140746615881736) (lf 4765048839) (lf 4765048839)) (lf 57729796874309) (lf 139104933028069) (lf 14227767324)) (node (node (lf 47832447049751) (lf 936857580050448454) (lf 47832447049751) (lf 47832447049751)) (lf 990909030104334484) (lf 9445872513900345131228) (lf 139650191573046)) (node (lf 11745452171) (lf 6510338135) (lf 3260741) (lf 1044920335097200652)) (node (lf 1466539) (lf 8121032777) (lf 11678351523) (lf 140750642962500))) (node (node (node (lf 1155085) (lf 1153012775078117412) (lf 1155085) (lf 1155085)) (lf 1679437) (lf 113039213253971786519593014) (lf 786462)) (node (lf 10478164980977407000588) (lf 1108003719927611542) (lf 17249059064) (lf 136353804124246)) (node (lf 1071961176664260750) (lf 827459) (lf 3539287) (lf 1062934734277804054)) (node (lf 8523341879) (lf 8389501035) (lf 1597512) (lf 1130533262801600592)))) (node (node (node (node (lf 155655) (lf 7305541231908302716936) (lf 155655) (lf 155655)) (lf 97926681079912863791333380) (lf 17114718383) (lf 138546787188803)) (node (node (lf 1712271) (lf 140748628885542) (lf 1712271) (lf 1712271)) (lf 1071978771065159878) (lf 66528440295481) (lf 12215238710)) (node (lf 810742502000967812) (lf 1810643) (lf 3195157) (lf 85221278416904)) (node (lf 1098981675319459988) (lf 7315693637) (lf 3342709) (lf 138001863180344))) (node (node (node (lf 11074117765) (lf 9076680864566774104072) (lf 11074117765) (lf 11074117765)) (lf 1035945575395639430) (lf 2007157) (lf 1144031961552699459)) (node (node (lf 46732801187861) (lf 140753863868472) (lf 46732801187861) (lf 46732801187861)) (lf 16309215443) (lf 1040507) (lf 12080185396)) (node (lf 7046897703) (lf 8389402717) (lf 3309861) (lf 1071941932593037320)) (node (lf 1007677) (lf 7986798663) (lf 3408255) (lf 17181925432))) (node (node (node (lf 10134610055) (lf 882782498684698636) (lf 10134610055) (lf 10134610055)) (lf 57729259970569) (lf 136905641074869) (lf 16912449564)) (node (node (lf 14429642899) (lf 140750776631366) (lf 14429642899) (lf 14429642899)) (lf 1098999269653250196) (lf 9335178535360133824700) (lf 16643981384)) (node (lf 130304812884109) (lf 6376054815) (lf 3227975) (lf 140747891376140)) (node (lf 2056363) (lf 136355080093924) (lf 13087637576) (lf 108859906261062))) (node (node (node (lf 13758472331) (lf 7305793448880598712356) (lf 13758472331) (lf 13758472331)) (lf 59928820162573) (lf 136905775538359) (lf 1425580)) (node (lf 52228882882575) (lf 48934106603593) (lf 3195139) (lf 17046683744)) (node (lf 12148170899) (lf 106994141370981130044981282) (lf 3391835) (lf 936838892849070116)) (node (lf 17114325167) (lf 130307900154029) (lf 14227767331) (lf 127551604064344)))) (node (node (node (node (lf 1597573) (lf 738665111585325064) (lf 1597573) (lf 1597573)) (lf 1026937276964839618) (lf 909421) (lf 112163273048140)) (node (node (lf 1712265) (lf 891820483057057848) (lf 1712265) (lf 1712265)) (lf 1071978771065127054) (lf 13872496543863466164312) (lf 14228504660)) (node (lf 100617059360903) (lf 1827027) (lf 3277079) (lf 891797947497889800)) (node (lf 93696104730989123407855638) (lf 15638241477) (lf 3424633) (lf 138002668585016))) (node (node (node (lf 13221798021) (lf 8560181037701221892104) (lf 13221798021) (lf 13221798021)) (lf 40136939708425) (lf 112434676557187077582389332) (lf 6442696732)) (node (node (lf 117110136283283) (lf 1153030369411907652) (lf 117110136283283) (lf 117110136283283)) (lf 64327403610181) (lf 2056427) (lf 138550545711156)) (node (lf 3825508361) (lf 6241820701) (lf 3277113) (lf 140746616168456)) (node (lf 1548467) (lf 15638257863) (lf 1335324) (lf 1130517868833275972))) (node (node (node (lf 13355901063) (lf 7674584206371291693076) (lf 13355901063) (lf 13355901063)) (lf 57730333745161) (lf 134705544077493) (lf 1409054)) (node (node (lf 1237141) (lf 140751447720016) (lf 1237141) (lf 1237141)) (lf 65426915254295) (lf 141304358953199) (lf 13690994764)) (node (lf 1062952877763674252) (lf 2089183) (lf 3162443) (lf 1062934733740933134)) (node (lf 4094074909) (lf 16644907236) (lf 1425443) (lf 1062958374113345606))) (node (node (node (lf 13758734477) (lf 7674737337554715590692) (lf 13758734477) (lf 13758734477)) (lf 114912724033677) (lf 136905775440087) (lf 1135006073687605300)) (node (lf 303139) (lf 66526426882121) (lf 3293443) (lf 1117009263874179144)) (node (lf 16308920467) (lf 1876163) (lf 3375457) (lf 140748495216676)) (node (lf 614467) (lf 139104127393965) (lf 14362894422) (lf 138004547862616)))) (node (node (node (node (lf 1409392645) (lf 891787497708126216) (lf 1409392645) (lf 1409392645)) (lf 8412670172895966150788) (lf 7315726417) (lf 116561319559252)) (node (node (lf 3422740499) (lf 140750642249784) (lf 3422740499) (lf 3422740499)) (lf 5436448841) (lf 136905775554793) (lf 16912859260)) (node (lf 1035927981061849222) (lf 1728715) (lf 3440925) (lf 74772696489992)) (node (lf 1107989974220161174) (lf 15906676901) (lf 3219847) (lf 138004279394360))) (node (node (node (lf 2617368583) (lf 1044909887320686600) (lf 2617368583) (lf 2617368583)) (lf 57730333745223) (lf 136905641320661) (lf 12080021532)) (node (node (lf 1237015) (lf 1044942872669519940) (lf 1237015) (lf 1237015)) (lf 102762974726248130400632900) (lf 14020088513050675216444) (lf 12214403126)) (node (lf 1342130965958639626) (lf 14832804045) (lf 3547567) (lf 85221546852364)) (node (lf 1564851) (lf 16040911015) (lf 112163272884254) (lf 1044942876092203076))) (node (node (node (lf 1122437) (lf 7674728322658879438870) (lf 1122437) (lf 1122437)) (lf 15772262603) (lf 69827109511223) (lf 589854)) (node (lf 237595) (lf 135804116066455) (lf 9445881521099197104318) (lf 136353669906516)) (node (lf 131403384938639) (lf 1585320401457348688) (lf 3424597) (lf 140747891441684)) (node (lf 16980091061) (lf 15906726091) (lf 1135006070465912884) (lf 138002668650576))) (node (node (node (lf 1171595) (lf 9002947946860493013028) (lf 1171595) (lf 1171595)) (lf 8707800064226900869260) (lf 140204310421687) (lf 14228488276)) (node (lf 1351843) (lf 103972048137830297584173128) (lf 3383707) (lf 17181139067)) (node (lf 64325255864341) (lf 1892547) (lf 3490145) (lf 1130512369261789222)) (node (lf 1663171) (lf 8523735147) (lf 16643981379) (lf 17180876888))))) (node (node (node (node (node (lf 155653) (lf 1130537662458789992) (lf 155653) (lf 155653)) (lf 46734412128261) (lf 17114718439) (lf 17046683715)) (node (node (lf 1171597) (lf 1153052357497307172) (lf 1171597) (lf 1171597)) (lf 14027382927) (lf 135805189939383) (lf 17047060606)) (node (lf 99517413499013) (lf 778315) (lf 3244301) (lf 738675560167014408)) (node (lf 1098981675319574676) (lf 1876069) (lf 3457393) (lf 1130533259983028262))) (node (node (node (lf 11074084997) (lf 7674728314962298044424) (lf 11074084997) (lf 11074084997)) (lf 15503909063) (lf 7986913395) (lf 1117010363385823299)) (node (node (lf 46731190509587) (lf 140751447654456) (lf 46731190509587) (lf 46731190509587)) (lf 14430150867) (lf 136905708437736) (lf 954875282866208844)) (node (lf 319497) (lf 9224371956932425629850) (lf 3440927) (lf 1130531058946473992)) (node (lf 8120639543) (lf 7047274567) (lf 3539325) (lf 138005219033144))) (node (node (node (lf 9597689991) (lf 7674584201973245181964) (lf 9597689991) (lf 9597689991)) (lf 44535120437257) (lf 139104933028053) (lf 14362001436)) (node (node (lf 10256777044238822162438) (lf 8560226107782356140102) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1098999269653364884) (lf 9445872513900345131196) (lf 13690830920)) (node (lf 15772016811) (lf 8523620447) (lf 3293509) (lf 1130531059214909452)) (node (lf 1466523) (lf 991337) (lf 13087654060) (lf 140750642700356))) (node (node (node (lf 42333143932933) (lf 936838887815708708) (lf 42333143932933) (lf 42333143932933)) (lf 59928551710789) (lf 113038991888536552793096246) (lf 16643981342)) (node (lf 10478164998020038606868) (lf 1108007568553853078) (lf 17249042680) (lf 138552827412566)) (node (lf 1071961176664227982) (lf 843843) (lf 3211609) (lf 747687708499165220)) (node (lf 8523341855) (lf 8389501005) (lf 13691543628) (lf 1130534362313244752)))) (node (node (node (node (lf 548871) (lf 7231862342004387381256) (lf 548871) (lf 548871)) (lf 97926681115941660810297348) (lf 1144045712696983726) (lf 139646433034307)) (node (node (lf 1155209) (lf 1153030367398641702) (lf 1155209) (lf 1155209)) (lf 999913480043151502) (lf 66528440164409) (lf 100067235659830)) (node (lf 1026915284114751620) (lf 1810635) (lf 3277077) (lf 137997836550152)) (node (lf 1499191) (lf 7852564549) (lf 3211639) (lf 108859906113592))) (node (node (node (lf 13221601413) (lf 1153029265873731592) (lf 13221601413) (lf 13221601413)) (lf 44535120453701) (lf 68727597867061) (lf 1144031966183538774)) (node (node (lf 10182981059645083369476) (lf 7674737355146901635140) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 14430134419) (lf 2072827) (lf 116560312827956)) (node (lf 466981) (lf 6510321693) (lf 3162407) (lf 1130534357481406472)) (node (lf 1007679) (lf 6912794663) (lf 3441023) (lf 891820488761327684))) (node (node (node (lf 11208351879) (lf 7674584203072756809742) (lf 11208351879) (lf 11208351879)) (lf 57730333810761) (lf 139104664461525) (lf 17046683676)) (node (node (lf 12282159239) (lf 1153051260267364422) (lf 12282159239) (lf 12282159239)) (lf 1761367) (lf 2089087) (lf 16912449608)) (node (lf 846771849111306380) (lf 8523603999) (lf 3260743) (lf 1130512367651176462)) (node (lf 2056347) (lf 15638249700) (lf 112161730093132) (lf 138001997561926))) (node (node (node (lf 112711552835723) (lf 7674728330355460833316) (lf 112711552835723) (lf 112711552835723)) (lf 59928551661581) (lf 140204444672231) (lf 117659422523478)) (node (lf 10551960982613777399830) (lf 66526426882133) (lf 3227907) (lf 139654620758136)) (node (lf 16308936883) (lf 1892581) (lf 3490139) (lf 1044925283906158628)) (node (lf 1597507) (lf 139104127590605) (lf 14227767363) (lf 138004279394392)))) (node (node (node (node (lf 7158066364012550996100) (lf 1153011673687425032) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 954875284410613892) (lf 7449944145) (lf 1135019264605519939)) (node (node (lf 114358739894408) (lf 936856480001851448) (lf 114358739894408) (lf 114358739894408)) (lf 1071978770662473870) (lf 13872496543863466164280) (lf 14362722390)) (node (lf 127005875364007) (lf 1827019) (lf 3326231) (lf 1130512367248523272)) (node (lf 135801968320663) (lf 15638241445) (lf 3449251) (lf 8255111224))) (node (node (node (lf 1105927) (lf 8707754990291166740488) (lf 1105927) (lf 1105927)) (lf 48933703852103) (lf 112434676557187077582389300) (lf 1409052)) (node (node (lf 12147925125) (lf 936856480538820676) (lf 12147925125) (lf 12147925125)) (lf 48933972254741) (lf 2072701) (lf 139650057355316)) (node (lf 466953) (lf 8389369933) (lf 3359035) (lf 698139315498287116)) (node (lf 1548459) (lf 15638257831) (lf 548892) (lf 107762542116932))) (node (node (node (lf 13356032135) (lf 7674584207470803320854) (lf 13356032135) (lf 13356032135)) (lf 99135754527527676485877828) (lf 9298276040563618513108) (lf 1425438)) (node (node (lf 1237129) (lf 1153055658985029712) (lf 1237129) (lf 1237129)) (lf 103367511432038939215151174) (lf 9445881521099734106334) (lf 138552156323916)) (node (lf 8707709974640019669132) (lf 12986944728738600517712) (lf 3293515) (lf 137998641856532)) (node (lf 8389107765) (lf 7315742795) (lf 1425571) (lf 1130533262130511942))) (node (node (node (lf 1171471) (lf 1153030367264423972) (lf 1171471) (lf 1171471)) (lf 130305886822541) (lf 136905775440055) (lf 12215222326)) (node (lf 319523) (lf 53332287332425) (lf 3449251) (lf 9150548947436481200212)) (node (lf 1482805) (lf 1876131) (lf 3408225) (lf 140754334023716)) (node (lf 680003) (lf 1135037413930598604) (lf 1335392) (lf 130850138996824)))) (node (node (node (node (lf 4630618117) (lf 936823494652919816) (lf 4630618117) (lf 4630618117)) (lf 1630279) (lf 893033) (lf 1117009263874179139)) (node (node (lf 5570224147) (lf 108857557303352) (lf 5570224147) (lf 5570224147)) (lf 6510223437) (lf 141303956300009) (lf 17047076990)) (node (lf 8486322024707295297670) (lf 2056403) (lf 3490077) (lf 85221278679048)) (node (lf 1107986125593821334) (lf 16443547845) (lf 3375485) (lf 129752774836280))) (node (node (node (lf 4764852231) (lf 1062924286098604040) (lf 4764852231) (lf 4764852231)) (lf 48933166964745) (lf 136905641320629) (lf 12214255644)) (node (node (lf 30238650327059) (lf 1098986069003272260) (lf 30238650327059) (lf 30238650327059)) (lf 102762089264516544363790356) (lf 14020088513050138345532) (lf 12214599734)) (node (lf 11745468587) (lf 16980353237) (lf 3178821) (lf 882790748511567884)) (node (lf 1564843) (lf 16577781959) (lf 117660831105054) (lf 1130531062973005892))) (node (node (node (lf 1006739467) (lf 747687701855387684) (lf 1006739467) (lf 1006739467)) (lf 13758980235) (lf 66528440148023) (lf 13690830878)) (node (lf 253979) (lf 1108007568553951430) (lf 9408965512754617893054) (lf 138552693194836)) (node (lf 855780147877691534) (lf 1585320401457315920) (lf 3539285) (lf 1130494776001740822)) (node (lf 16980091053) (lf 16040943819) (lf 12214362166) (lf 1044949473161969744))) (node (node (node (lf 11745222791) (lf 9076734923155465437220) (lf 11745222791) (lf 11745222791)) (lf 8707854109071898132620) (lf 135805995245751) (lf 14362706006)) (node (lf 1368227) (lf 12691900403601495457864) (lf 3178761) (lf 698134917183275016)) (node (lf 64324987297813) (lf 1990891) (lf 3514795) (lf 1130517866820010022)) (node (lf 1728707) (lf 8523735143) (lf 16912769148) (lf 1062977065811017832))))) (node (node (node (node (node (lf 548869) (lf 1130538761970434152) (lf 548869) (lf 548869)) (lf 97926681115943860034904130) (lf 140203773452463) (lf 112163272884296)) (node (node (lf 1171593) (lf 1153055656032239652) (lf 1171593) (lf 1171593)) (lf 16040730767) (lf 2039929) (lf 112161729380424)) (node (lf 125906229502117) (lf 104576584825608356753915930) (lf 3162383) (lf 747682759421771784)) (node (lf 1098977826827436180) (lf 7047258181) (lf 3482023) (lf 1130534359494672422))) (node (node (node (lf 13221568645) (lf 882780299661443080) (lf 13221568645) (lf 13221568645)) (lf 14430036103) (lf 16577896691) (lf 1135024762163740739)) (node (node (lf 29139004465157) (lf 17180590136) (lf 29139004465157) (lf 29139004465157)) (lf 16309199059) (lf 140754200461544) (lf 1117010367009980502)) (node (lf 860199) (lf 6510321749) (lf 3490079) (lf 1062934733338279944)) (node (lf 8120639541) (lf 7449927751) (lf 3359103) (lf 17181139000))) (node (node (node (lf 11208302727) (lf 1153011673955860492) (lf 11208302727) (lf 11208302727)) (lf 57730333745221) (lf 139104933028021) (lf 786460)) (node (node (lf 84023517546408279781031942) (lf 1153035867104346182) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1098995421161226388) (lf 9445872513900345000124) (lf 14227767368)) (node (lf 130304812884133) (lf 6510338079) (lf 3162439) (lf 1062934733606715404)) (node (lf 2056371) (lf 860233) (lf 1409059) (lf 1130517868967493702))) (node (node (node (lf 1207006482449645572) (lf 1044925280483213348) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 59928820162629) (lf 140204444672243) (lf 16912449566)) (node (lf 10478164998020038606860) (lf 9076798001593970114710) (lf 3162371) (lf 16643981408)) (node (lf 3691421747) (lf 843811) (lf 3277145) (lf 90170355810340)) (node (lf 12819292335) (lf 139104127639757) (lf 13690830915) (lf 140754334384208)))) (node (node (node (node (lf 548883) (lf 7305649318299359805448) (lf 548883) (lf 548883)) (lf 97926681115943859833552900) (lf 7449976937) (lf 954875284275494988)) (node (node (lf 14026907785) (lf 1153051258119880742) (lf 14026907785) (lf 14026907785)) (lf 1071971074081079438) (lf 66528306077785) (lf 1425480)) (node (lf 1026919682161262724) (lf 2056413) (lf 3326229) (lf 882790748243132424)) (node (lf 31339772698647) (lf 15906709733) (lf 3252619) (lf 138001997414456))) (node (node (node (lf 11074183301) (lf 7674737322161552801800) (lf 11074183301) (lf 11074183301)) (lf 48933166964805) (lf 66528305913909) (lf 138551552344160)) (node (node (lf 12147925139) (lf 891820484265033796) (lf 12147925139) (lf 12147925139)) (lf 1744981) (lf 2089211) (lf 117659824472116)) (node (lf 303113) (lf 6241820749) (lf 3162411) (lf 1107970729612066824)) (node (lf 94905178124558540946620442) (lf 16040927463) (lf 3506559) (lf 1130512371275055172))) (node (node (node (lf 13355835527) (lf 140747018272782) (lf 13355835527) (lf 13355835527)) (lf 48933703852041) (lf 139104664461493) (lf 112155286896668)) (node (node (lf 14429642887) (lf 1153055658313941062) (lf 14429642887) (lf 14429642887)) (lf 65426915254343) (lf 14093884496544902398014) (lf 17046683720)) (node (lf 1062952877763674276) (lf 1827031) (lf 3342663) (lf 1044920335231418382)) (node (lf 9224227824150015983770) (lf 136355080093924) (lf 112163273670732) (lf 1044943975603830854))) (node (node (node (lf 11610988677) (lf 882795692824231972) (lf 11610988677) (lf 11610988677)) (lf 100344827939109294114947140) (lf 140204444672215) (lf 12081004596)) (node (lf 10551960982613777399822) (lf 53332287348809) (lf 3260675) (lf 139654889193596)) (node (lf 12282388627) (lf 1925349) (lf 3539291) (lf 1062939682415673380)) (node (lf 565315) (lf 139104127590573) (lf 14228676692) (lf 129752774836312)))) (node (node (node (node (lf 872488965) (lf 1153012773199069192) (lf 872488965) (lf 872488965)) (lf 1026932878448541828) (lf 909417) (lf 1144026468625399884)) (node (node (lf 1204243) (lf 107758045659192) (lf 1204243) (lf 1204243)) (lf 1712209) (lf 13872496543862660726840) (lf 1425504)) (node (lf 127005338427527) (lf 2056415) (lf 3375389) (lf 936833943771676680)) (node (lf 855784546461073558) (lf 16443613413) (lf 3506553) (lf 16845045816))) (node (node (node (lf 4764803079) (lf 1153030365385375752) (lf 4764803079) (lf 4764803079)) (lf 57729796874311) (lf 112434528969722038816768052) (lf 1425436)) (node (node (lf 14295408773) (lf 8560226106682844512324) (lf 14295408773) (lf 14295408773)) (lf 64327403610133) (lf 68727329366109) (lf 918833285130944564)) (node (lf 860217) (lf 6241755165) (lf 3506491) (lf 738675560435449868)) (node (lf 1548443) (lf 16577847527) (lf 117660831105052) (lf 107760394633284))) (node (node (node (lf 1188989884648439812) (lf 1153011674626949142) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 12175328511995280900106) (lf 2023543) (lf 12080021534)) (node (node (lf 1220745) (lf 140753058463832) (lf 1220745) (lf 1220745)) (lf 103366625961301253300994070) (lf 9445881521099734106302) (lf 139651667968076)) (node (lf 1062952877763625100) (lf 12986944728738600517712) (lf 3490125) (lf 1044920335634071572)) (node (lf 8389107741) (lf 7449960523) (lf 12080930868) (lf 1130534361642156102))) (node (node (node (lf 148435076464646) (lf 936838888352776228) (lf 148435076464646) (lf 148435076464646)) (lf 8707854109071898132676) (lf 136905775308983) (lf 1409096)) (node (lf 352291) (lf 66526963769429) (lf 3482023) (lf 9298122900026426048596)) (node (lf 31339638464533) (lf 1925351) (lf 3440993) (lf 91269867438118)) (node (lf 1614019) (lf 1067481769849749676) (lf 786499) (lf 138004682096728)))) (node (node (node (node (lf 4630683653) (lf 74772696727560) (lf 4630683653) (lf 4630683653)) (lf 12027736542807803314182) (lf 893009) (lf 1135023662652096579)) (node (node (lf 7748434236364146507923) (lf 1044943972181000248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6510223433) (lf 141303956283625) (lf 112161863598152)) (node (lf 319525) (lf 1728667) (lf 3522845) (lf 74775045799944)) (node (lf 1107989974220062870) (lf 16443547813) (lf 3391869) (lf 138004547862584))) (node (node (node (lf 2617434119) (lf 1098953083654438920) (lf 2617434119) (lf 2617434119)) (lf 57729259986953) (lf 139104664576213) (lf 589852)) (node (node (lf 47830836371475) (lf 140750642413636) (lf 47830836371475) (lf 47830836371475)) (lf 102762974726248130400632852) (lf 141304224719085) (lf 136351656640566)) (node (lf 11611234443) (lf 16980353229) (lf 3195205) (lf 1130512367516958732)) (node (lf 1564827) (lf 16577781927) (lf 136352529055774) (lf 1062957274601717828))) (node (node (node (lf 5033287691) (lf 7674593222366639472676) (lf 5033287691) (lf 5033287691)) (lf 1925323) (lf 69826975260759) (lf 14227767326)) (node (lf 1269907) (lf 999917328870719638) (lf 141304359002361) (lf 139652204838996)) (node (lf 1071961176664260774) (lf 1585320401323098192) (lf 3359063) (lf 137998776074262)) (node (lf 1564735) (lf 9224444023324234301610) (lf 954863182198366262) (lf 1130531063778312272))) (node (node (node (lf 1171591) (lf 1153035864822644772) (lf 1171591) (lf 1171591)) (lf 8707854107422429315212) (lf 140204310323415) (lf 1409120)) (node (lf 1400995) (lf 778333) (lf 3211529) (lf 698136016694919176)) (node (lf 134702322458773) (lf 1925315) (lf 3195235) (lf 1044926383417786406)) (node (lf 1613893) (lf 17114718443) (lf 16912449603) (lf 1130533264412213352))))) (node (node (node (node (node (lf 90119) (lf 140753863925876) (lf 90119) (lf 90119)) (lf 97926090784102505085681668) (lf 16040911023) (lf 136347495497795)) (node (node (lf 14026924169) (lf 1044926379994841126) (lf 14026924169) (lf 14026924169)) (lf 16040648847) (lf 66528440393833) (lf 12081020980)) (node (lf 125905692565637) (lf 1827037) (lf 3244303) (lf 1130494775062216712)) (node (lf 9002857884217955877012) (lf 7852630117) (lf 3195253) (lf 140748629434406))) (node (node (node (lf 10000375941) (lf 8560172030501967134728) (lf 10000375941) (lf 10000375941)) (lf 15503777927) (lf 9224480056519836713138) (lf 1135024766928781398)) (node (node (lf 46731190509573) (lf 140753326932024) (lf 46731190509573) (lf 46731190509573)) (lf 14295916691) (lf 1024123) (lf 100067638165556)) (node (lf 3825524745) (lf 6510321741) (lf 3522847) (lf 1130533257969762312)) (node (lf 1405189058262908980) (lf 7449927719) (lf 3383707) (lf 17180876856))) (node (node (node (lf 13355786375) (lf 140746884055052) (lf 13355786375) (lf 13355786375)) (lf 48933166948361) (lf 136905641205941) (lf 16643981340)) (node (node (lf 12282159251) (lf 1044943972181147718) (lf 12282159251) (lf 12282159251)) (lf 9003002017000365523092) (lf 9445872513899808129212) (lf 14362001480)) (node (lf 130303739076749) (lf 8523604055) (lf 3211591) (lf 1098963530625744908)) (node (lf 1400987) (lf 136355080093924) (lf 1409187) (lf 108862053744710))) (node (node (node (lf 11610988683) (lf 140748494667812) (lf 11610988683) (lf 11610988683)) (lf 44535388872717) (lf 136905775538391) (lf 17046683678)) (node (lf 34636696838159) (lf 53332287348821) (lf 3187075) (lf 16912449632)) (node (lf 12282405043) (lf 942147) (lf 3359067) (lf 882795697320525860)) (node (lf 17114325175) (lf 139104127639725) (lf 13691805772) (lf 127553751547992)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7674584199774221926408) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 117111747289221) (lf 7449976913) (lf 963882483530252364)) (node (node (lf 1712269) (lf 1153055656166457382) (lf 1712269) (lf 1712269)) (lf 1071978771065159822) (lf 66528305946681) (lf 13691633740)) (node (lf 10847144912192639614982) (lf 1810587) (lf 3211543) (lf 1130511267736879112)) (node (lf 65424767508503) (lf 16443580645) (lf 3342711) (lf 114359611818040))) (node (node (node (lf 13221666949) (lf 891787498916200456) (lf 13221666949) (lf 13221666949)) (lf 57729259987013) (lf 68727329169461) (lf 245788)) (node (node (lf 14295408787) (lf 8560181070686570725444) (lf 14295408787) (lf 14295408787)) (lf 64327135158341) (lf 2056435) (lf 12080382004)) (node (lf 860197) (lf 8389369941) (lf 3424567) (lf 140747891343368)) (node (lf 1564861) (lf 16577798375) (lf 117660831105059) (lf 936856485035114564))) (node (node (node (lf 11208417415) (lf 882783598196326414) (lf 11208417415) (lf 11208417415)) (lf 57729796874249) (lf 139104664330421) (lf 1135023662652096540)) (node (node (lf 14429905047) (lf 1044949469739286608) (lf 14429905047) (lf 14429905047)) (lf 48934106488855) (lf 14093884496544365527102) (lf 116561923440716)) (node (lf 1062944631225090188) (lf 17114587351) (lf 3457353) (lf 1130531059349127182)) (node (lf 1548349) (lf 16644907238) (lf 138551552737404) (lf 1130531063107223622))) (node (node (node (lf 13758472325) (lf 1153029267752779812) (lf 13758472325) (lf 13758472325)) (lf 130306155323589) (lf 140204444672183) (lf 954862088592457780)) (node (lf 86441664369572064459407374) (lf 66526963769431) (lf 3285391) (lf 1117004865827602504)) (node (lf 16308953267) (lf 1990885) (lf 3318163) (lf 1071946881670430756)) (node (lf 581699) (lf 130307497500845) (lf 14362001475) (lf 129750627352664)))) (node (node (node (node (lf 4630585349) (lf 882780298319167496) (lf 4630585349) (lf 4630585349)) (lf 1026937276495052932) (lf 909393) (lf 963886881576763476)) (node (node (lf 1543675923) (lf 1044942872669356088) (lf 1543675923) (lf 1543675923)) (lf 53331750395977) (lf 13872496542763149099064) (lf 16644423800)) (node (lf 1035923583015338118) (lf 1826971) (lf 3391773) (lf 1130517864806744072)) (node (lf 1107989974220161190) (lf 15906676933) (lf 3187075) (lf 127553751547960))) (node (node (node (lf 1543626759) (lf 936823495189987336) (lf 1543626759) (lf 1543626759)) (lf 44535120453641) (lf 139104933028083) (lf 112161863598108)) (node (node (lf 14295670933) (lf 1153035866970128452) (lf 14295670933) (lf 14295670933)) (lf 64327135043605) (lf 68727329366077) (lf 9150539922645040398388)) (node (lf 860169) (lf 8389369885) (lf 3350935) (lf 1130494775330652172)) (node (lf 2056381) (lf 16040911047) (lf 548894) (lf 138001863344196))) (node (node (node (lf 1122439) (lf 140747555143702) (lf 1122439) (lf 1122439)) (lf 1679563) (lf 69827109511255) (lf 12214255646)) (node (lf 10067542152) (lf 103367511432038939215151126) (lf 9445881521099733975230) (lf 14227865684)) (node (lf 131403384971431) (lf 1585320401457348696) (lf 3391829) (lf 1130531059751780372)) (node (lf 12685058221) (lf 16040960235) (lf 12080144436) (lf 140750776918086))) (node (node (node (lf 1215988393071165446) (lf 8560226089090658467876) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 8117504253868195217548) (lf 140204310421719) (lf 13691617356)) (node (lf 417827) (lf 66526963769417) (lf 3514795) (lf 9371909876321398472788)) (node (lf 64325255864357) (lf 1990887) (lf 3473761) (lf 1130511269750145062)) (node (lf 1630403) (lf 1957999) (lf 1597536) (lf 134148673929304)))) (node (node (node (node (lf 4630814725) (lf 140746615619592) (lf 4630814725) (lf 4630814725)) (lf 98531217821732469624815622) (lf 860241) (lf 1144030862041055299)) (node (node (lf 1220629) (lf 140750776483896) (lf 1220629) (lf 1220629)) (lf 1712333) (lf 1153058410315284712) (lf 117659421818952)) (node (lf 3825524773) (lf 2056395) (lf 3359007) (lf 137997836812296)) (node (lf 3825655861) (lf 15369543845) (lf 3416479) (lf 130852286480440))) (node (node (node (lf 4764917767) (lf 1107960283043397640) (lf 4764917767) (lf 4764917767)) (lf 48933703852101) (lf 139104664576181) (lf 13690830876)) (node (node (lf 30238650327047) (lf 1153051260133146692) (lf 30238650327047) (lf 30238650327047)) (lf 1098999269653364932) (lf 139104664527069) (lf 138550679928886)) (node (lf 15772000427) (lf 1826911) (lf 3227973) (lf 936833944040112140)) (node (lf 2056383) (lf 15503777959) (lf 139651063988254) (lf 1130534361507938372))) (node (node (node (lf 7453250302387237781643) (lf 8560036937906308562980) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1663115) (lf 69826975031351) (lf 14362001438)) (node (lf 1269899) (lf 1108007568553951382) (lf 17249059068) (lf 14362083414)) (node (lf 1071952929991475342) (lf 843877) (lf 3424599) (lf 1130531059885998102)) (node (lf 4228309023) (lf 1941613) (lf 589891) (lf 1062963871671484496))) (node (node (node (lf 1433743) (lf 140748494929956) (lf 1433743) (lf 1433743)) (lf 8707854109071898083468) (lf 140204310323383) (lf 16644407416)) (node (lf 1466531) (lf 761939) (lf 3326217) (lf 698139315229851656)) (node (lf 846776247694688404) (lf 1925283) (lf 3309923) (lf 1130531060959739942)) (node (lf 46734412161093) (lf 140203773485231) (lf 17046683683) (lf 1071984265065775208))))))
set_option maxRecDepth 524288 in
private def p14190 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x159e2d3856684ab165c12a44e58b2e13921b4c57f06d10c162b683048acf159c18245538ad60c122a8c569060909562a8825489db154c12a400f89da003a275c4eb001d1396272800e89e313c40074851895e24e2425c0411269131e25584c6908707d4491480f83ea24623b4c3b3122d027606e809c884f12bc21344d3895a134a26bc4ad09ad136625684d8822f03ec08b410d81f20432085c0f90215084e0fa8212843307d410c43dd89620f72262c4ab0989130e25584c2898312ac260410981f20422264c4ab099114b60ea852c842b07d410a421183ea08420c9c04f032508a61a88228842f0eec10b46f183ce24a208dc05302351ade0fa890a84e30cf446e415584e208520a7c14f0366055229ac30b051d06b618281ad0a6a15aa061c863026a030a1d5c01d075509ce1cb82728b1f079447145358af614d22abc25704f5064e07d81931205144618c82e48a1b0ae4274c573086b167c2ab43ab83da0e1446d421f83de087a105c1ed04150b661d1821c843f0b3c10f42298812246a10bc1f700a20b62061c86301860eaa08cc3390585030e43188770d6e0ec40fb80fb00a608a4061848509d2045c08c847510f6144443c842301aa21440bc821710a221e443a886b086a1624067853710a614342c645118b1e21da164c343123d030e35b88770762218c061894d079a0e3c43c8875091e035416440c38d6e21dc061880f10ea091c28846b790e221dc43186b707660eaa35bc0c310ea08b4435829110ed166612b832285230e441e5428d851a0c4c148443587160adc21a45058b2e1412299c5a70a6606b2288c93110d5030e28880c28b1b025c2c0c2b3003a02aa288c4e9008a253a287c38d07e913a64318133101d0b2643a886b10a20acc4318879030a0b1435b40c390fa203c43b80c3076207dc11482c910c6033c1b283ab824221721b2c0fb11e90b2616483b1129e07dc114834d0ed203ec08b88f503ca11d40cc82df038205b418c80590116021448042c9929e218c1d881f7045225341e6886b071e21e443a848f05621bc406a8940818721f4407887701a6030a162c2c506120b22061c85310e20d9442e8863031a0eac01f81ef10ea0b3c10f854b0b021444061809712850d964388853076603ec08c818b007e07bc06a808b010a21d4428884310960b3c04b80190186143c28885990b0213a42a5858d06ca087a4a7c85d0242218a4a6c3b3127d09ce0fa82729297095c1474273805609cc10a4949869a0c8a4a3c465070115f62cc857d06d1251607d811892630ec449f487d8266218a289c0350a2601522c7c49d10f90fd61eb83f485b30b64114454d8286073229ec1f7045113f627e853c8a2713fc29b854d1269121e0f783a9059a087a1bdc37b08150e860f6838b0562082a171c1f712610b86170831105c5085e06a8053077e07dc114887910a2034c1a682cb004a21ec4298863074221dc1c8821708c70a8c16f43a18742121c04b8423031e118c2c785370a26030c01b807f1095250e06a885091b70acc105419d83ea236a0cdc19b037206724a0c2a30589163601b805b001d141e2c68506831316042884185831206c40c248f580a623d249fc391078d24f6186830703ce135a48ac46f122924ee12b828a8b2707940ca436d86d60db4205452f8b2614ba49cc2a5084d161e2cc8586926f03f409e8012926b0eac10ec1ef043924ce0b381cc8a8b03ec1dc838089fb166427e44fb8a8a165c27d45598b261562498c025042d23be1d683c88b2303c4477810089e713cc2c8420983da0822497c5970a8924b6187832104ed24ae0f6838504820822494c4ad069e120426b4927864a0bcc1a9455f89560cec22184c885af0b5c2af8522856b03641ab82b501c5131e19e84c6924b0974258835107fa13640dd83dc884b12ac26284c7084a0e541c04923805e084a490c4ad08ca135c1888426923f0d64267891d8a3615c248dc1e909b524661c88210922f0e4c1e5491583ce1352489c16f0399244619c827a8acb07dc1d8822889df059c0cb42fb89de159417d44db895a136a298c5810a61243e0fa8216921b07d407c80310025158e19c83228003002400085628a131664284490b873e00c410a45438ade150a2b1c0ab0ac60bea02fc0df00bd24162c085648d6f05e435b48ff8506241228fc8ff0a3d24261fb816089f3147c27c89078ae20d62482c28102c1240e1de81189203017c00948ff8b4e15c205ac0af016a004a47ec13b02c123c64788358823703ec1df811a91f714fc281c58d0a05142e2c0850a8ac7158c28448f98956131a47bc5990a7923d61df81188abb169c2ae48f389ce15ca478c59d0ae5157e279855e91df150c2b7852891db0bec29e85638b32158a26ac4ad09a910ae21581d309710f4609d815c879f0f3c1b583d086b70d6c2d0458380c20f7c47344f589ea160a475c51b0b35145e0e8851691d303f407f81cc91cf04ec0a8452b8a56165c29d48dd8956076c1f884c88a5b129c46e4517894e0cdc21584b889cf167c28b413989ce14b409c41f983f207ec19148e5813e10a416148e382ce238609d81d70399237e06c833701c5237619b84b891b70e6c10b48d985460b0a2cec59f0b39235e2d3851e8b4b16b4292c57b0a49146e2d385a489ef01840a8435d83ae05321adc4f70a350bf61ae82fd06b5) (ReplayFast.packedGroup 6 0x1062e581a70e4100ee2e5803b0082069e099879680830eb40ba81b5038e052c1cc83ca8077172c0ba83d7036a071c0a583990e66037c06e890d01f21c3439083ad05021c4438d81a700260e0401686ff07920acc242803b0e0a0104243871b0e220bec396403b890a1c6c388894502b211a437e872d00760bea0d3c2810e220eb41cc80110e6a1c144a2810d079205640b984850dfa00ec0d3848789361cba0d3c70903161c6c388872d090e152c29881a68e6b0484384473381be037448682810ce21c44386822d0e3519c63388231048e1f1a338c7ab04761eca2e7c321062e0a22143c2870125173609787028b9704dc09a87088b870f5c2a2438984de0852142c317051505d60ba85c3050a1c94011876d02561e6a142c17502f704cc3cd41758b8601640da81c702a2170c2e6828502f60e2413585cb0e1a00bc2e78261061e0c74407817505850e2614285cd0b8606d40e3815107120a04388871b0ce20b1c2e5406580b60192338c321061e07f4116827d0d09173e20d87208713107438a42c782561c220bdc6fb004a008c010841b0e8205ec1d689030e9105ee39987350e7606d418781c3063a1d1c0c382c702f50a1614281330e710a162e685c30b9e19c439f838908360a143a6438988360e243dc80310eb304b43b5438984620e2239fc281026e1f32338c5cf083a106c3ed45cf825a173a0bac261101e0eb40da893f120611242af86710f4a05d43ac467187c619c22e7c5cf0cdf04cc09187748b9f04cc3b48764871309ac1c445cd8b9a04cc208879e8b9b170c20885cc82f70adc0bd866e8b9b1734095879e8b9b1ca4011876e8b97172c01880250e05172e38680230ecd17261a289628b8706d40e381510b9a17240da81c702a203740de80df0ff6172c2e1816102ba03ec00981f50b9e022439f45cf83ea1d143b687bd04ce1f7c043812d0e4917260da81c702a206f42e485cf02b6170a2e6c0dd01be17322e7c5cf036a071c0a88321061e0a1413d828501ba037c2e5873f03ea004c1b982148b9b042c07c83710025172e06e80df0b961734009473f8e7e09a4132873a8e7f1cfc13587ae8ec71f0409781250ec51f063b5811d0ef9173e0da81c702a2172406e80df0b9e1f0400947fb86420c3c14f827a8f831e0407c87c08b9f06d40e381510b921e042e787c1823a1db22e7c3710215172606e80df01f6004c2e78371077217241e587fa8b9307dc3e881f50f7a08bc2e445cf861e0c840fa827d0b9a1f044b8830f064207d413e85cd0f820ee40da83e30b9e1d223e0c1f5077206d4187826b08361ee41f187c10b9f173c48184c892e3106c3a045c381ba037c2e185c100250bee16682fb090d25be1cb8395057d25b6258896b87b60c8a4b4c34309520364195855092cf10fc2268380923f0d0c48f891d06ad247e0f0891e92cb0c6418982de92c703b44b0c51f06ad257e28d88d703c6255c07683f700e60a4a288c34d0a220a4a4aec343068a199a0b1c46d069e135a0afc1630376057a240c34d01920b7a0ccc481033103be05c807301dd256e155809c92b30d941464199819e06624abc1e30696133a4a0c09f12810dee1bb837a92a70ccc25d490980e624224a4c46f09ad247e1a1891e84bf097c03c805e8b2704442c94595868e2522217c1d3085e12e21a9c3530aaa1652036c06d12a5255609d807f081207a40b0495380ce004a4a8c167030524ae189827a8a6f115405c819a84db14dc136452f816e0b0a291c52f0a45124e22c84cd1256124a4a7c51b099d2536153809c8ab714742ad494988ae13324a1c1d5066e0f7c25d49418852060a49cc07102a124d60e0814c925713cc2d549298aa616b2491c45f0999247e22c84cc8a6f14dc2d048ed857e15be017856e841702e422a8198803b0acc00e88ed0415246e1c9802302150566025815892170e7c4854919822e163c4a2417d805a0e740be810c842700ac1094917873e00c410c490b8062243a0aac02b02a9240e1c7849d078d240605b818284b309641ee48fb82ce066227dc3bf022d087610e84fb00a91406272850100c923d61ce810c91c7059c0f2819891bb0c1c16f48db83ae239a43ec0b711b121ee064809c90f30e4c08548778546252243ac39f021921c61cf810a8ad3087c16782fb85f6152a13fc34d05b509e613c830b04fd05660ac8568843f00fc10f486b886e0e02432c3570aa215ca431c16f10a1217e0a1838090bb0c4418c828e90b70c5c190828a87130e2402d801b00ca23ec1044853875a0e341e445a78ace1452058c0b1013915e600d857889d713ac03a456b8ad62194092885a89d7141c275459f84ae09da2cbc3970aad159602385648b0b0eb41e5425b84b6017a2bfc38d079515ee1db853c8af3099c495456f872e08522b6c31106320a2a2b5c1350242217a2b4c3b9022d003e285800e8a730efc29e42b586560ad20aac1f502a9038e06c80e281db036c076410181e20402072c0d901c9038606c80e0840b07b4102420783da081a106c1ed041903be06d80ee81d7036c075410f81e6043a266c4a9099910ae253842a8973129c25c422183de088225dc4a70975133e25484ce875709141d545278a72149a28ec5390a39154e2bd85528aab15ec2bc45378af6155227fc53709fd13b62b784ec89e315bc278454f8b0a153a2a8c59f0aa1)) (q (ReplayFast.packedGroup 6 0x1ca622a82e4821706041cc810a8333059c0cc42c186360c34160459388b60a8416bc34905ad08661fe87288197032c2c9402b8432245c015814a8e5b0d4426c84d707fa11e2394c40312cd1c960ea88de8e430aa4233843b02d50f460f183d08e2b059c0ca428783aa0cdc143470b8e1604d43914711863e0a4a386c34d05111c260e0814a8e0b0fdc14643c9879223bc1d784d484130d44163820909b11ad61a481e3068e030435a45a591122054098886087a304ec0ad83d100e60fdc2d282908e0701144a245a58b4a255a380c2b1113111ce19982690975111e0b384470b1e12bc0b3858f03ca12c423946ff889202dc0c246fd89ba11bc49e84c487bb09741fe83dc8df707e421246b58b4a03aa105c42f041603aa345c309063209f2342c95712120a42337c307125519ae258813f0399111e0eb8105088e06022e6c46f0b99193619b84ba8c0b03740b488e0822f0cdc0ea80e306b614b2027c04f022d173e0c28507058917361a884d6836707040d981c70b81172e056801282d705ac213410b8302060c016810a88f311fc23c45c191d2217c0e64597880a0e0223cc479070115fe15282be8a9314b404f8429058914e6060834901d514be1f189528a2702dc1624473870211cc089819688e711a4239838089db0d34147449383c2124a164c4a9059111ae12b846a8333079c0cc44818556120209cc0f5027113360f884ec84ab07c412a442f869613321a3c1e1068d0c860ec832085f7075417d42c786a20b1a197c32f085d141e018887089fb014c29c42df83c6235c28d834b099a03ac22a80b905bd13ee193829b06b109ce35b8273029513360f184cc89f3075419b84e70b3a038c4a0852c868f0d1c491418f8696235c28d80eb031e1332243c449058511ae2cb827687eb0d04195835685af0b5c075400f80b6006400743b386ae0e9648e84cc87130c1c1888385889214ba190c44509850c3e0eb893503010bee19b80e4858f100c23584d2850f039428e85a309750a1623684a084df0fc4263420987fa0e020d6c4f901d9069e235894682f70ce412b887682eb0ecc1e5412d8886131208ac26f07e500d6041803481d301fc0ad4015802a144a073c317037a070c18e8427097a135a028c3850411010647884ba806709bc35b4017802e039c020805100661c8403a85cc81cf010409b81a680830144020807500661da43374075805201d2020c05100820b1c38140758732051c08540518116015c01a404d81ce03a40d6404389160bea00bc0170fbe05ec0488724802f005c03a808b0e89005e3928017025a1db200bc0750e8a037406f80f9005205d43c082870086243400987bd03ee1f4402680810e4a005c289404d80ea1d1406f8029052a0c8406e804301f2004c0fb82848087013414a8321062e0a2c021872502ea0452026c051009a0a1c0ba87610f02071c0de81c302b61e6c0ca818d0d150a1e143830f0e490a1e14380470fa208cc3f6428780ea1d1401480f901ba037c486801303ee1ef411587d082eb0a54190831702ea012c1c4417580ea1d1401480f9052a0c8406e831701be004c0fb828b00ea020c3a2407580c205d43a883a5050e01d439243a58f02012c01a428782ea1d44030828682eb0e943928073052a0c8403083170516011c0ba43a580e60a541908061062e045401a838980a60a2a187c24d0fd90a461a580ec850f010c0ba421d866e075425d412780a613ea08ac78100eb049c3cd4033806a00cc37e804b043900ce01a80330e22014c10e400f801e02aa019c71b006a1cd4382804f0e020b3c18b831d04360b7437d805b00660a1c08a829100ea141c2a48221074615fc3904291859e071c0da81510cf50a1e01a804f0e020b3c18b831d04360b74143872104721a7a143c317063a086c01a804f05ba1c0416781c7036a1da40a5866a820711b416d403b872e00941c44035806a02440ba803b02060a4418782870fb50c3e14881350f1d0a4620f817500760c84187803501f60e9413b8103050e056414881c701ba06d406f87b904ce216c0fb80130046052c342823f0fcd0a1e0ac8321062e0a1a148c03b020605d4190831702b2107c3a0828785220a2a081c03b038e06f42e784fb00fe058201dc03b037a071c0ad81b50206052c2e08035050e0e9606e80df03ea00940094287838e06d4081814b02ea0c8418b830f04ee1d8c287828e840f13742624103806a0c8406e831701be03e4011801303ee0a2c01dc085006b0a1c01d8321062e0a240ba85cb00760a1c01a838d0b0900d63a087210fb61f341d28035046e005419080dd061e037c096876b01f2243413b87b90c9a1a143028013005a040c3aa86b50152015427e8206874b037406f8267090e1ee2143c03b0b960e943ed8287082e1ffa143c03b050d0e961d2803b02ea0a441fa4531886e109a148c38d03ee0f5c2a283bf06420c3c0e1831d06ca0a44429846904ee109c21b83f287eb0fd401d853102661e3a298c3f5082e04cc3cf43f580761c5420b8728874b19bc10ec7350e0900ee2e583f50e4208740e3803b037a0a0c0b0812309f61df210ec5cb07ea1c843a0803b01ba037c24387ff0f9a0e9439080150f7208c401a821c890f24343ac43f5811200ec190831707ea0ec414943f58afe05d2020c12d02661d9201dc03b008205d41c6829f07e9) (q (ReplayFast.packedGroup 6 0x1eb20bbc22d048e1c4a0b2c1650f6e09043ec4165848a092c3d84139882a1fd2098c4150fc5043e069875e820312c425780f903ea0e7c1c040f1870e0ac41328204818710543df409b8fe200ec3ec409985360f8c020407783ca1c52029c4e70b3a1554026c2b50a59011612b8562807b00f40228834805300a446288b1047e2322022c8b1048e232201ec03d108208c445e403d845a08ec4154029805222f411588d08053086c1198028803f007c1d783ca805322dc11688c4803f05941c88393075e126c00f802910d221ac123822d0a52204c23a811f0b4a20d402989448053126c438801f07220e4c24d8029025621ba014c029008a0f8c00f816507220e4c1c18499075e126c11f822d10f6013423a8703111204044308217011a0a040c8884510aa00f4441801b031a0e9c106852b021d013611683830aca214c2c888cc808b05941c8838d07260ebc24d88bf10e608b40228945119611d42b2401f805205941c8849b114a2264123881f02ca126c24c838d114a0e4444c822d047e07b4253839307062204451889f10ce229c4548283042e0234078801f07c60f8425b84b5109a215c423820d006e016c29d84e50a0a095404d809900ee04e4026402982ee05941c8838d0726126424d80c30d021a64187814f027600a43588071035e1b4c14c8131011a21da098c13111fe0cba061c17702ca0e441c68393093204cc09586810d320c3c0a780290d6201c40cf86d30d7e0a6423a80c3032a02344058810826304c4449824710350cbe1978543112a08c440e45438a86205a197c89b1122091c40c419190de2214158887e82ef05941c8838d0726126424d83210ea21e6c1f5866d0cf219f433b82f303fe22ec44a817710d9059624d81650d961e6c33a416587220e341c984990936222c22a86a902ca11bc3668659085e16a4273859d065e1b14162809f0e4a18f20b2c6a908aa1ae40cf8165114a229c38083e30d8a1b0c19c82bf05461b1c0c8865891170c3c33a4881914a1c0638088a890a70e441c9887f10de214c1238565102506560d781b1042e13f40ca4817902e08b440c480d868a0d6448e842e8263030c41b81311141202e405822d101921a6440882a8a87091c11d8891026221a2294c5291026047c40f45298b4a20ac27e822d1069040600f811f0202223c29482b10a860832080c101023e05dc447488990a6222c08f889e874b0d0c1d24591803e0ac40bb8590910321bc098889890f7030c45b88d310ee007c15885918b22083243bc0c311a605dc4514873914e220408f888c90d72294435887e90e30e4c452812b10fd21ae098884090bf01c40a7435591e60d52429c873045a21ba428c16712011f0622287c08eb313743ac484383d2135212cc3e504b116560f18594902b0d041778356901f0744071479b83b61e6a0e3c1c7002e0f7c0da8150809b036c02647ff8696257a020c32900811ef61a187bd06ad1fee32b83470ccd1fb617682f30c2d1f9e341891f0ce50846056821089ef0c5414541c189f20bec0e084f68fbf1a2434d86b50d250a3627e828c8fb70d3416e429386220a4a28fc51f06b10efe1df83808fa3064c16d47cd912e08c444e47c786d614f2185c31906160b0a3e0c1d909910e961d283588f7b253c2b847b98d9a0bcc36e470b837206bc0c046a381f21a8a144c315063e0a22058c2a701611b863858133026e1e621cdc39b117208c446346a381fa053222fc39b104a08bc417439b847a092445642ab864e0c94351421185561ee20c2c6b70422210c1cd81848767116422f86e0830f0d0c1d941698372061a037c06f002502c60b480b08f7305a443d464f86520cac192864e8f671afc29c86e28b970e5c10840218042172a28fc51f01d51ebe1a2896101d51c5623c84da809705a4056809c8093012402587148f571a4c29c86888db31eac36c82f30d911eae17b82f50d890a4e18c829285a70d0416945838a36235c09d81e50b051e9612b8071053e24423cfc28f06460a94200475186761d423acc2c706a21d641f289248eb3131c3ac81af09ad1db614f859e8c9b0754273859d05f61934030876c897723ac25d449f871a0e5424f479b87da1104261419183be0642318c0d901b618c23cbc33b057d1e3e11182e08f030d3416f426f83b609ba3bec1db086e13123bac39907e51dbe1f383ed08f11db61ef814e8ed70d441c084790806136a39fc1db07e21cfc1384535860e14d23b3c8d70a36160a3b2c44304e11d8e0e9852e8ec31a141ad832e825b0cec0964759834e0fae19e83eb08821302263c33d098e13141f283eb10d50ec61d883808eab0a8415d4751888613022e6c1e70b991d161cc87448e9b04440ad474982da0732014c13b11ce053401487478726043221cc43910a11d16011810c8e83103c25d468583a20cc405480e28a47075419b84e70b3a148a2c1c1e30d0914e60ef85388857166c215452385f6160c25d4349806221d20c8c0c10692064429180ea8e7f05440a6802911e905fe0fd81f5057d009e014802702fd165e1ff85968217076408584c887930d2c0f180ea831f078c0c7429183c60a421c7c3c907260e3c0c2473b87ee01cc0af473992b2057a2a6c4b10a99100620084070701081e0ec8445040d1cd6155832284170d2c0f188d70a36082a399c1e712911cbe0bf839d0305) (ReplayFast.packedGroup 6 0xfa00ac0150bc202441b8837903ee07d41e583c5104e04cc3e64015852a17840ff801b002a15cc17e829f0c210146273859d05f609ac10e403383ee07ec01940438042183201fc1f703f60d641a083430c1e040c30a4039867205fa016c02d0c1900ce2dd81030b7d00b60ea8337013214bc1f1830304d9008e0ea84e70b3a11cc17d402189ce16742a48724803b0d6c10e401b89ce167439282b70a59005615882b3022d003e0fb81f5049a08ec4554003889e2142000c001000612ac25684df0fc9000e0198002801311c416d4001883e002400a800302020d24010890b001e02dc1568173036e07140c18449079e1e643ab87eb02421dfc1de88050916000200ac00303fa0422004c0090006040420f80f3001f1f3c1d684170fa9002610d82950962000c0fa84af073e00fc0018101073e002408a84170e460eb43954009883a107c20b80090006040401083ad0ffa1dfc03a80150e85002609187848007000c20e800e800700740018191005a1ff2001c0230006006c0c8800f052a025420e80090fa5006e00d800f0006085a00dc01b005b107c007401d801e0a5404a80088037006c0fb800f052a025401084b1039212bc0df80f90ffa1eec03a83990e8608341c08267076e057434e401b83ee003c01084b1095e03e400d801d005a1eec40083b707020e7440187eb01e2150428580d301aa1d7c3ab879902f21632016c419001d007600784190e45006e207800e8023034c04e400f8006004400783df0036007401680910e4500b60c887130072246a00ec01d0047000c099878c803b006c0088191024600b43bf401b8022106c007c003001e1eb43e980230e2601d439e801b003a1f3c010800904c2014429f850300ca021c3a54023803a04dc3e7401d873205d43bc81210f19003e07c81f7032200743dd87fd073208343bf81230e46008c023800f021900760e481bf003a049409b80910e0d00b60e481bf003b23fc0934011896212ac04a804300061f140c8801c8007000c10d82890022000c10d831f062a0a2c0ac877b02421e42008c08d0006025410d84b1063e12bc18a84ad01f2026c0408393075a0e040088879005a102c145815901121e0c090879c811306fc25682650c2a0f442dc4081800602540048081083a1ff2040c003012a002404d808d043600840448159010215e429d892f109610643c1408182b2030c092813701021c1a061c1250e6d0236046809b8436000c144408d811a05643bb81210f110236001821b01130c7c27b40438eea1f8201fc5450511007620d87dc801312c425587748007022437080c301120084001839d02fa023400e803f001204d43a9403f80420224061800302fa0e7404681470039002601080890186008c001817d073a023447a8173003a0eac29d892f0a82142c2c0800905b1007624287bb0eae0acc069875f059e15a41af801c80030b3400080428007030c044802100061eec401810f0f32123c1c582cf003a03543ab4003800604d43d04003800600fc0618021074612340928777056215a201fc00301a61d6c094875c8007030c18d830d057e000c2468089094604d418a821b06360b6c3d18789059a026a001c3a3018600840c98003043e04c2001c3bd0e06062c18d821b062a030c0c982dd08aa123414a8021095612b42a3854b11ee06244828139007e051c15883a1000603120a3c1350f1104e60c98131826a1d72062c2cf0dee0be437a80c506522032061c0c301121faa061c1350f29026e15886f2811b12bc255817d0582114a044c089062a086c1c985850e2100e60e481b7011900b625884ab07e5008601c8021005a242c0bb4095863e0c3413b807504e900b604d8095005a02dc3a3409b812a0f3c01c802101360d240bb409b861a0c6c2434095812a00e401087230f9e08ec0c640958072008404a823d04a902561028712811b02340a840398122008418f830d063600e428383490d6e242c038838504f60f3c1ef809501361f1411c87dc8137092c11987ce812b1f2c3f58235013500e601c80950f9608ac3ec4095847e08b43e240398f5a1ec411987b68043008404a8039021204c4140829f0d6e030a098c021012a00e408481650042025401c810902020edc20f8130821306440e481b70f76141c08086b7076e01c440081510076065204ac021032202543dd80f38322051c28340958042093c12880f3012a0402079c19f0f6100e6010870f02020edc39581910e46104c38b80338a0e0e7c0e481b7006605540a840218072008412280f9095e12c40fb8381012b0edc09c40398042091412481fd02ca00e4023871e807300e4011871e80730dac29e828307321c7c0fb81c9063e06dc07c808d00be05440098211021100860c8803907321ff401082810822200201cc19105321c8c023802303ee03e4106810d0efe003c010c7dd047e1faa007c0f302e607b40e4831f010e02343a7874300be00e40098021012a1d5c00782b30fd5064607c839303210a6612387ea84ab09443e54217883e1f3a106c4b1095e07dc1df420584721c7a08ac4b10956107c20d8717022a1c9a0cfc2810185051e08083b71002067c3a1814708221ff20cfc101076e20040e481b700c205440198195882e1f720c8c4b1095e07dc1d8418d8fd608f438f417782ee1c7c3e582310f6d05de0bb870f0476)))) (q (q (ReplayFast.packedGroup 6 0x30416b418d83b2111437e402587760092011c167004501960f881f30aa101062088040807300e4032415b8072056a07cc03901f103f601c80fc824700e40914129807204a2098c0390261021e01c8086824b00e409240278072009a034c03900d1001e01c8006823b00e408e41178072045a08ac039022903fe01c80fe821300e408441038072040a080c039020103ce01c80f281e300e407840d18072034205ac0390169026e01c809a821f00e4087409580720252048c0390121023601c808c80db00e4036408180720202009c039002506260de831709b1060e05c872882ff235c28d83c90a6e10ba0bec3650fa1059601b805b09d501161528044803f128400f84a482b7037403681c680cb079409d815b022212ac0ed806500da03743a4406583b612ac0f2813b038e244c032415d869e11b426e81e909ad03ee1fb80fa8287077c0a1414986760572001c1d90005030e0dd80c2821f12ac37d40ff83ce043a068c1e701a1030e0e480c281fb0a7c0bd885b01be037411280690026083c49640fb84ae0a7c27640f9869e04c426b40e989ba04b200ec6ff0a0e0072041c1db07e224e201cc5d30b8e03ec07e80f9007201c40a581af01d100e60b2837f06e603f407c85e302fa03f42d8833502ca0f7c00b80fb01fe01840a482870bf612ac0e681dd03d21804041815f0be60fdc01c416581f203f42d886a3029e0d740ed806100e217ec17d851d0b4605920bec14b03b60fca0bcc57309f505de17387ae828703040a1417585221cec4ab417385ea04820b2c5d50ec6178a0aec44311b1056627088f882ab11f40974147889e21f20a1c2eb0b2504e600e86b70dfd04de0a18258826b0a7c2ab413386820482098c47d08ee0202032c13b11fa056c4738065029504be1a784d28257139c2ce872511ca12e2014c331015200a2094c40307fa0202092c1db0efa1e6c47c83e70101021e1da88f907ae021a091c3d7076e0202090c32506ad01de1a8825d07fa0a3a003c00700ed04760038758822f001c3cf4115800e1dba087c0070ed5042600384c68207001c2004101800e165a079c007043103c6003820881a3001c39640c5800e1702061c007036502d600384468137001c23c4095800e069a048c00701690236003896680db001c0364089800e24da043c0070849020600383808027001c0094049869e11b42694025804a011c29e82e302f60852000c001095612b426f40018f5200040958772804f001c0f2813b02ce163c30280df038e009c00980490e9901d6111851080df00c428388db10e901a6003806900dd019600383990b8501462b5812b025e047444340438ece241a01fc4bb12ad00f60f187bc80730a6c164403386aa1a12016c4dd0b9900a6342855b0579008e0ec818280431154170401d8892144a003c5e1000e008c00e837906e20f2c0104023803a0de41b881f7045a091411f8007004500860fb81f5004222bc12588aa804308e411988b4800f0244003401d86e20de40fb801d005207dc00e81f5115a001c1208091118100761bc83710796001c0fa8091003a22cc11788ce803b08d411588b8800f0de41b881f703ea001c1e5839b0476094412388ae801f0d3c191400786f207dc0fa80070086117c01e8838800f00b41be837103ee001c165801d045a0bb401f8039001e18441f9862d07c620ca00ec37106f207d40fb845f079620e2007c1f503f61e5a003c02d03ea07dc0bb8043003a20f401980510c2e07fc307800706a207e419e8627001e16d2003c02d055e07fc31083250b5e0dc41bc81f503ee117c41c83c70716008414a882f0e321c740f5862b0686007c493883f0ae215dc1d484230ace13d400383d507a61082003c57d06d2151c26680070441014602181f503ee117c41c837106f20f1c0fb81fb069a0142019c37106f2010c0fa81f708be20e41e3837d03f600e415f830706760fcc41d803300a3007c16d404386e20de40fb802d045a09141e58830807f1fb431082e90c3100f6481803c8067183c1f18626805b0dc41bc81f5104a07dc4108239104e0f1c01e801f120620a4166802d05e617c42f682e101a20b12016c1f703f609fc310402183ee07d40108825105e08ac41b402183ee07d401081f703ea22cc11888c0803b07dc0fa86710e3500561a281df0a3d003e00a85e106f20dc40fb81f5001e007445988ad046a0f2c45c401d86f20dc40fb801d04560904014c3cb118d00761bc837103ee230411783cb119d003e00a81f70bc2003c06980d506f20dc400e823f048a08b4011c3cb118500760fb81f500520de41b8801d1156216411c82cf116a0f3424e801f058a0b843f68620803b0de41b881f703ea08cc12583cb115d003e00a85e103ee07d4007801d004620841198822804708fc116882c803b20dc0fb801d045620ba00ec1f51049003e00a85e103ee07d42fb801d0ae6003c17e8021848608dc456400f848e003a00ec1f509ce167400e82fb043a01841ef82790bcd00762f081f50046014400788b2802b00542fb401b803a1c9200ac015052a006c0198573053e00b40fa802080670a542f0833705fa0d6417b82ed067e0d141a180330b79006e048808f002a0a542f0833709660df41b881f5053e0fcc00d857300a2010a00dc37906e207dc17e8359048a091c116833f1062202441983c704d6) (q (ReplayFast.packedGroup 6 0xd343ff83c9085e0c640c1416b811a05aa091c37b0245041626e810480930d44024413385ce04ca022c4af008905be234816e804f075c01341d3853a1bba0e7c32b064e18da054c203040202a204bc0970009048e1b68122839b0afc161856f099103a62ce80e8838b075404c40e9928603a20a6c6b704e605320e0c1130381003e256800e8383120c0cd404d8a42235c273859d0ae201320dfc1510732052a0dec1d303a21922019c32b05e600ca029c1d50b52014c2d641478676051a0c0c18101e21f020b9c30102e506ee32e86550d0a18ba0a4c2a30676076c22181490abe09c447641b786520cac32441b586560c9432041b38dba1acc342864a835b1b1431e86850d5106ae0d88708834f0a7417e416381ba1cd2035c16300d6004a0cfc3450359064e34b82f50d21060618488dc82f30fbc1f4808082c7058c0094165888a09c20b1c08904b50556238878e825b0a4c3ed412591ae146c1e4842f01721154170836502e9033606788e281930334064411f85460ce41c2411b852e249a064c0c9002504660ed812c820b1e6c04a40f9812a210a016c4dd005903c61f683e7010103be0e880e481570f7c34540a9815202aa074c4e7038100160028164815700141b440a9800a13c2043c3c1092901960e9809880ab059c27c404989ba1e6c26b846501e100b61638124804b04140c0402389ce167400281d5066e1c94072852f012e0064280400d8a2a15c42cd82fb08e60d62002c5b70b6617d41958005004606ea002c5f5068a16cc19580d903e607c40068005094e0754182855300ca14742d085730a5a0ad42f54005801a00140e285f4801b0034011c4a7000a17f2006c0050b6603640f881f30bea0cac1a285530b42008c00684290a5a17f2011c5b301b217d41a2832b03e207cc182851d000a027c0d3880f016e1762006c5b3000a00340ea85fc801b16cc06c81f103e617d419583450aa61684002800d07be087401186130232182415182ed0c49008e2d980d90bea0cac1a2806502f100362d985f506560d140f881f301b20c1428e80e500c20c2c032857306b20a542a985a1000a2444006821d09f6184a006c5b30bea0cac1a281f103e60364182851d01ca01942b9835904d21792002c19f0c06003400285b30bea0cac01181bb03520d141ab857309ce038c04f814903561ebc05c82a3067607b40f7834f0ff21f243da82c308c624c425e84d10fd21fbc20687f28047001400682a30676008c102834f004a25bc01684c5087a0124097815501dd0126043812305b500b61a781af036a13644b680f8804b0d3c151833b0956130447c844b035e06d407c896b09b1008e0cf81b70bf217d417b85de801b16cc2fa832b001a008c0d480250375008e0068023004b067c2fa81b70399008e006820509ba17e42f585f50b660cac0dd87930bea0d142d9832b06ae15cc21a81f303da0ae421480a909ce038c04f81a30bae008c2ed400d8bea16cc195800d0ff206ea006c5f5068a00342d985f506560364032857306b2067c30181bd0399003600285f5039a067c2fa800d03de1f5c0f687c302c6012437881af03d20edc08d81090f0e245c3b8811f0f4d003630f82f30c1500162fa800d000a06fa005c4450045001600281eb0bea003431182ed0c0d001600685f5068a067c2d9832b01b207cc0f88005060a1474005862905da182a005c443067616cc2fa832b09ba03a43a881af039e038c04f82c505860e5c18884d709b20f5c04a4005801a07ac2fa802d05da067c3058443055a12ac259836703da002c002836103de137407487510f861f5c37c8807036206bc1cb84311242162409184ff09aa01540128730805b110c0cf81ed0c52137407487510f8606c40d78397124203c2006c1eb0bea067c2d9832b037606cc00682ad0b6617d419581bb068a0d5c2b8855d03d612cc0cf836703e60d8c1b081ef03260b4c230858b0b0e10c42fc84430fed00362d985f5065606ec0d4834506ae15cc27380e3086a15c42ae81eb0966067c1b381f306c607bc104819305a611842c585090b0e0034342861f0c3600b42ee400d8b6617d4195836703da003400281f306c202ac21982b88413067c0d9c6290366188a102c19f0c0507ae2f785f5068a0bbc0c985db0bea0bbc2d9832b037606ac40a81ef03e615c42ae82d30f5e02e42bb854f08aa17d40cd85df053a07b40f785df09fa094c244878a833f17d41a185b3065607cc0f889690ae60d6414a84a901b2219429085a90b6e255c0cf8291079210bc1fb85ef00e602e422a81ea837b17d414d811d0bc905be0b78530815317d42d98685015214642ac81bc83f70a7c4a541f9813e05220fbc2a30f01069e2d980d903e607c40d341898572027c2148950821f0aa40b540ef895a13640c481af021e0c8c1ec88f880130d34111800905c203bc14941f580e60a540f5c96509d907762688086839b17e417a85ea839308943ed41c58c3a0bcc304419f83e607c406d892903c6067a0dfc5ef05ce17aa0dec1ed03e60c9415d41bb83e607c406d834510c906de26e860281fb01fc07e41b389ba1fe2023c0470f8e0b8a0d3c725066e169a0bdc001006b05ec07e807d0069067e0cf82d1085d00a62168028833f036c0f981f1060a149c075419587c608720c9c1f303de030416a85610a4e14e20c8c45b03be) (ReplayFast.packedGroup 6 0x3040bb86dc802f19cc33b80210cf5001e32880b5000d002e33f86830cf6078c04e40078c660134003800b068a0cac1ab8571002e19cc46b85390cf5005e02680070016015419586830ce619e41a283570ae2077c0c7802f0cea061401f8676800f0d1419583570ae2001c33f87e702ce07941058682800f0d1419583570aea13cc2b980db009a076425581e90cf219fc03c867b02860a84339816700ee02244a886770e5e10a403e83c3020a124400b8455000e065a03cc32b033219cc1a283570aea13cc11484550cea0f040d18494801707642558089001501560f484dd088a081c07c8079060e136428784a4809b1944319868103aa02b41a2864f0d06171433c81cb00aa013407280a7014602aa056c0ad0c6502d633c80b385e619d2056c68103aa0d140a080f30ced02ae1e48005052102a600285c88133077c060819105fe1eba044c167019602b406f80b480fb0c9409982a10a19015619481d500a9001e0b381e503b215340f5811302ae0314003831102d501e626e832080d30ce412b807d00f201a4044801280bb12b41a8859880b70a7436540558396038a029c059016501360ea804c809f1b540e286ec807b191c17b863c806f018c05380e0804b0a6c0f8400f8d0e003600780250cd200f40eb865312ba1a6c01b86910712112442887df023e0a8c31a868f05be003201bc1d7065218d4027868900aa15cc01b8356809f1a6c31a805312ae0fdc217845503ae0ca40c587df01d214842b983c905220d6405c81f4807b003c01286690ca618d40ea85d1068a0264347803d0d220e2408f81010d261a3434482ed004500f631a85d103ae00f434982e70266008c2b980550d1100f631a85d103321a2401b802383be0d1419483570f5e17242b980bf09ce008c02d82fa806f0bcc3464025801e19a434c8165027205940e78653068a036c0b285d10d221a3c14d84fb0ae215cc46b8435004a1a6c25481e3079220341648291017200dc22a83f707f60fe401e86930fbe0b9c150845d017a002c432809f00ba02a201ec72100120602012c44509ba063414287aa801f1a5c007802505ee1a32012c4b309c60f3c1e188d4801f003c012803d05de0bb4350403d8d4a0bdc34f4025801e194c34c81d9068a036c34b86930c6a0cac1fa85710ae615d446b851b086a13cc29c85950d121a6c0b3800303ce1a441508669007a1a3c0558105002e19ac0128351009d02ae349869105420624055410589ce09ac13180e50352154201ec33d04e20fc4038842905720f0c0fe849104fa1154189804e80430a6c01e400f8ca61a640a381930d2e003c010814705560d141ab857111ae1a6c0f1891f030e0f2434484550172060c093819a8043003c0a381b50d36078c017400f828e064c34b81470332003c1a282ab06ae15d427985770a9e1a44344868f03be0a6c3d780b90d1a0f040ff82530436068c0108494807b030400a402f807a00bc2e440ab8ca61a5c3488693068a0c9409084e90401018617d821d00c202aa080c46f009d0276177809c810f0cf41f88086813b115c0c340458f4a01140bc407b8362027201cc4ab0072163c03d815a81f7172c0a940e7869a0324172402b8cfa00ac04dc07107e20cf409a408d82da02bc4a64089841e09da043c1d90f82056203bc33d02ce042c0ec81e9089a0232018c2f1010d00be03980fa801f07641a7833d0956095c14f800f02c601e403e80690026155c13b846b005e0f940188089026204bc26d84bd02d1003e1a7833d0956095c14f894b1276058c03b822500d209ec235812902620aa4073800e811b10fc04d810109de04dc089808c81370cf40ee8137013503ce1a8807f01e503e60f484dd07d603e408481b1020a040409b8080820b137421b892081f30dd420280f881a3131447c839501a103ce20481fa807f07fc44a402b8da21984079802b0dce0414297859b0a360f8c199803f07ee1a5403f867d11fa057c0f286bb068e03c436f410583aa1912078c36505260d340be812c805703cc33086450d2a00ac33e8335029e1aec35a86df024a145408286af088a084409e85ad0a4a0f2405c872103b6055403680f103920c243e0413d92ae10bc1fb845500fe23f40af810f89461da438541058d0a203c0fc86d6805719841a584cb09c21b941e1867d03b604ec0a786bb03461164249842f085216ac26284c309e60cec1f684950dae00ac38040a981520aea016c4dd005900960b381db08fe026c046802481ff0cec26480ff027e0f7207bc4dd01ed02ce02b8012809f079c27788fb009e136a056c0ad0166004a07bc73308de24541888307080a0ffc0b780810882127c26040f381ee1ba2044c3fd01e604a4098810e809304f412f402d8f36076c1638049005a06e408289250112130a082c30907ce03c425f8105084d03de33e89550d2903d607a80f70a6504ae0ea812a840701cc382420185d61d520a9c91702a507ce25e857f01e103fe21e844b01fd072e1a1851509ce147428d85730b46255c3a0835882830264340411587da12f41f3811510c603fa05ac14103d5009e05a81cb004d07c614e86c283df0aa429841ed814a028400241eb83ca24ca0a8c1af0a45053e03f8038801b0754193800c820f1d9c215404f8772013a044c437010101b603680f102a2053c09f8089020e02020c1c51b11ae))) (q (ReplayFast.packedGroup 6 0xcac1ac804302a215ca000c0030026001c03f895502760004006807101060ce412b829f0f4a137c2cf846b0062024c013820f00ae03543a280d3007201aa006c0030026001c03f8955009204ec014834500160cac012801d06b2013c2b885730086160c46b81f7035e148c3d940078006003c0038029068a002c1958017005e0d64006829d0d8a1d84354401781361a62003c003001e002c01480130eca000401a829f000e1e941ef869b068a0cac00b803b06b20d5c02a829d0d8d005e1a2832b005a005c2cd821d00b5003e012800b00520d14007832b06b200be2b984e7005d003e00580290026003c34c8345065600941ac85730b3a0654347403b83c615c42b988d70a3603b4075895700e601341fb853510ba04aa016c1e311ae146c0bf80ed12ae13f4101401783c60d141ac819f059215c403983f7051a05fa007c139068a0cac00181db005a157c2218149007a00fc0128359033e15c42b9807311ae139c00b80eb0172003c359880f013e0b1401d80d6801f0d1419583590ae6139c406800f0ba21a4c168880f01de02f40528068807301ec0a5400786a201c414f83390f4a001c23583e900ba02544a58403025201140e184388053004c005832b0006194c4aa807f007201c404d829f09be1994049802700ae016402f817b005201ac32f85a900461fea01cc0030cb6194c4aa895d0cce01fc00586590072197408d85710ae6146c2ce81950cca053c32b87fb03c2197c26783f701e2057a01cc0030026194c32d895512ba01fc02481390caa00740328664803b04ec0ed801d0886046419d855f029a024401e81f3044e101c149401f80e2026c14f84df0126009c02b805901a6035400f806b033a23d42cf814b061201ea014c33900e2139c2ce85230c9a04ac0a2806f00c100760ed8443029a0b12009c0030052255434680290006255434b800d0016004c00e800f00160cac17b83450071007617b81a70ae6167432a85170cc9004e007800b05ee004c00e832b068a0d5c2b984e701de203c00c80a1053a174434481df0152005200ec0130006076c17b800b065601042b9857509ce13cc32a81bb0cae0f040d0801d092e197c21482a304e200f2020c2f7034d004e014800f0016000c009807d0d2100a601486cd00521b2401480410002002c195865903c6027403680750d72247c36380fd0db101d619586b908b20094406406d8006002c32c813b00020cac0f283d10086044c088829b02b62464361873f0d52041c02d40418d1a00a601480410dd5010e1a1832b008500a61a180030052002c1958041053a0d642b88663101a160c35e851b0006235c0ba858307660d940c1404185ee0f0427083cf11a900f619d81cc80531a6c01486970016003c17b832b068600e61ab85730b3a145c34c40298d36000c270826f001600e401e800f06860cac1ac857309ce15c40e8866301de203c00c80a1005100f614b81d280730d0c005832b05ee0d5c2b8857309ce194c01f87af0b92003c254832b01b20744077880f01ea07b2005c00b0006255431a400b801618bc1a2864b03c600e40db8649037a18f414e8041059100e631a800303b6192c0f183450276020c31f8327053613ec40682c9033e15c422a83f700e6235c2c1876700f20f2431d81b90c8602e422c818300ea191c112806c8017000c31c800b12aa0032005c0030c5e0d14325800f007218fc27d85710a36160c00540398c72003c01c800309be009c1e7863d007a0f1446a40398c9618bc1a28003010e18fc27d86350ae200e428d800b80160494321406d8902019e033806c804f009c09d81d700e202040df81030876007a040c07f053e1ce203ec1db0676034408a81db01fd01e62b885730a3616740058763029e192203bc21301f500de1968036800f0ce4003406788ce07ba024c067009100262388008803b0bdc14e834106a60072034c34506560d5c2b888d70155017e32a865d0ec2199202ec29f00d100fe0f1869a805f003c34286908047031c0464003800619a200bc85d024615b2001c02f0c660cac32883450046000c02e805f0cee19b40328681002e00fc33f405f86560d1433b8683053613ec406857111ae07dc1e482d10cf50176017802302f619ec176867480ab0bb436686b50d7100be02a802f0c660cac328834506ae15d427980030cee19b40328681002e19fc114845500b9005e0ae80f7002d01761e181a509290156079802f8ca218cc195834506ae15cc2738571000600bc336403186220c7408b402f83a203bc40780a501421a0c014c8d701b612a40f180f50155008e33c80230ca20d140da80030c6600a427385730061008e33c80b3036a000c011802f0cf100c60128358805f0d141ab857309ce000c0148632804719740dd802309ce25742b9812080531a1433640238c5e195432e87610026199408e8662803b068422d803080271a14273857305ea05cc014400b8c960d1c31d400781ba0a9c02e4003801a1944003801d000e004c011800303ca06dc27180b70cfe002c33d83c3071e0bbc46a4023805e004e0038023042202dc0b381e50196033c06681c10b9e035c23d84510116016404280c30102004c0b083db00bd008e00381470cfe19cc31986810b8a00fc011404d8dc6030435f402f8cfe19cc017867a807f0bdc33a402f85de0262010c1df0d6a) (q (ReplayFast.packedGroup 4 0x243c011894500a10046038829f002205e433780148023012400e805300b2005c038836b021a007c3b6890f015e0a9c0d58010803f007402c8057053e095c0248309003e00942bd80850a69009614f801d060e0086042893a803f088c07383b50e19005603881c7053e01140bc8071002a09e200ec29f00e200740494017809201c400b801d80fe001200bc29f0126034c0298211009602c4184856d008e1db200ac90b10bd0006000863080270004330400f80021b42006c0010cf9002e000864480130004374400780021b9a002c0010d29000e01580018026000c003813b0002255403f801f0006001c4aa800100520d14005800509be013c001813b004a010c00681af0db61b4c365807705e607fc45e40058006001c0a781db00fe2554000813b00520d14005832b004a01dc1ac857309ce002400786cd0dba1ee42ff86d50d8207fc01b80150176213c00288b3011e2122007c013088a000c0038029068a002c19583590ae2146c46b813b03c60e94021817508aa043a004c029068a002c19580030026001c01283590ae6139c2b888d7029e076c4aa8001027606b40d981e3074a0b24021845507ee06e400780330d4e008435680090902060c1128066801f15cc273857111ae0cac2f486cf0d5603bc40780a100c602aa006c13b068a) (ReplayFast.packedGroup 2 0x1a00140008011000625540078013000e00241f181e3069612a400581d5032a006c143859b0032235c07a80eb012e03b2008c049003a0164029801102e2005406480d512b50056024801d002201c402c801706de043400a805706ee0a7c29e8020802b014c02b837706de0f2c02c83070eda)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14190 : (runProg 6 (evenMask 217) (s14190,get4 s14190 0) p14190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h56 h64 h72 h76 h80 h92 h100 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u20 Z1208 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1214 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1219 20) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14190 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6660,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1729,(R u103 Z2829 103),(R (R Z4550 u32 32) u96 96)⟩,⟨⟨(R u72 Z380 72),(R Z7560 u64 64),(R u72 Z380 72),(R u72 Z380 72)⟩,(R u103 Z2009 103),Z3044,(R (R (R Z5462 u22 22) u32 32) u96 96)⟩,⟨(R Z908 u22 22),(R u45 Z2302 45),Z3372,Z5966⟩,⟨(R Z1355 u92 92),(R u113 Z2521 113),Z3823,Z6430⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6839,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1791 u39 39),(R (R u56 Z2861 56) u64 64),(R Z4676 u112 112)⟩,⟨⟨Z465,(R (R Z7705 u92 92) u108 108),Z465,Z465⟩,(R u45 Z2084 45),(R (R Z3101 u92 92) u108 108),(R (R Z5548 u23 23) u100 100)⟩,⟨(R u24 (R u20 Z994 20) 24),(R u109 Z2326 109),Z3462,Z6006⟩,⟨Z1417,(R u49 Z2577 49),Z3878,(R Z6524 u92 92)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6868 u64 64) u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1830,Z2983,(R (R (R Z5141 u32 32) u78 78) u96 96)⟩,⟨⟨Z531,(R Z7769 u108 108),Z531,Z531⟩,(R Z2184 u108 108),Z3205,(R (R Z5662 u32 32) u96 96)⟩,⟨(R u93 Z1082 93),(R u45 Z2383 45),Z3637,Z6078⟩,⟨(R u93 Z1493 93),(R u56 Z2645 56),(R (R Z4314 u22 22) u23 23),(R Z6566 u64 64)⟩⟩,⟨⟨⟨Z247,(R Z7500 u64 64),Z247,Z247⟩,Z1924,Z3021,(R (R (R (R Z5263 u32 32) u79 79) u96 96) u112 112)⟩,⟨(R Z693 u16 16),(R Z2239 u108 108),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R Z5740 u32 32) u96 96)⟩,⟨(R Z1198 u88 88),(R u49 Z2493 49),Z3724,Z6274⟩,⟨(R u29 Z1566 29),(R u56 Z2736 56),(R (R (R Z4516 u32 32) u96 96) u100 100),Z6612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6722,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1735,(R u103 Z2833 103),(R Z4583 u100 100)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z7587 u64 64) u92 92),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,(R u103 Z2024 103),Z3061,(R (R (R Z5521 u23 23) u32 32) u96 96)⟩,⟨(R Z930 u84 84),(R u109 Z2314 109),Z3413,(R Z5986 u92 92)⟩,⟨(R Z1359 u92 92),(R u49 Z2528 49),Z3849,(R Z6496 u92 92)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6846,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1815 u100 100),Z2946,Z4691⟩,⟨⟨Z478,(R (R Z7731 u64 64) u92 92),Z478,Z478⟩,(R u109 Z2121 109),(R u45 (R u29 Z3121 29) 45),(R (R (R Z5598 u32 32) u96 96) u100 100)⟩,⟨(R u20 Z998 20),(R u45 Z2332 45),Z3495,Z6014⟩,⟨(R u29 Z1472 29),(R u49 Z2589 49),Z3882,(R (R Z6532 u64 64) u92 92)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6994 u108 108),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1834,Z2988,(R (R (R Z5146 u32 32) u78 78) u96 96)⟩,⟨⟨(R u76 Z542 76),(R (R Z7781 u64 64) u108 108),(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z2188 u108 108),Z3209,(R (R (R Z5714 u32 32) u96 96) u100 100)⟩,⟨Z1141,(R u45 Z2395 45),Z3645,(R Z6098 u64 64)⟩,⟨(R u93 Z1497 93),(R (R Z2676 u84 84) u120 120),(R (R Z4332 u22 22) u100 100),(R Z6575 u108 108)⟩⟩,⟨⟨⟨(R u72 Z277 72),Z7522,(R u72 Z277 72),(R u72 Z277 72)⟩,Z1940,Z3029,(R (R (R (R Z5420 u22 22) u23 23) u32 32) u96 96)⟩,⟨Z742,Z2244,Z3319,(R (R (R Z5746 u32 32) u96 96) u112 112)⟩,⟨(R u93 Z1286 93),(R u49 Z2505 49),Z3735,Z6370⟩,⟨(R u93 Z1594 93),Z2770,(R (R Z4525 u32 32) u96 96),(R Z6631 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6799 u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1759 u100 100),(R u56 (R u24 Z2844 24) 56),(R Z4604 u112 112)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z7688 u92 92),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,(R u103 Z2028 103),(R Z3073 u64 64),(R (R (R Z5535 u23 23) u32 32) u96 96)⟩,⟨Z979,(R u109 Z2318 109),Z3427,Z5994⟩,⟨Z1383,(R u113 Z2551 113),Z3860,(R Z6504 u92 92)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6850,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1822,Z2967,(R (R (R Z5068 u78 78) u79 79) u112 112)⟩,⟨⟨Z495,(R Z7740 u64 64),Z495,Z495⟩,Z2150,(R u109 (R u93 Z3151 93) 109),(R (R Z5606 u32 32) u96 96)⟩,⟨(R u20 Z1003 20),(R u45 Z2336 45),Z3585,(R Z6027 u64 64)⟩,⟨(R u93 Z1485 93),(R u113 Z2604 113),(R (R (R Z4146 u32 32) u78 78) u96 96),Z6540⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7207,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1838,Z2992,(R (R (R (R Z5211 u22 22) u32 32) u79 79) u96 96)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z7802 u64 64) u108 108),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z2199,Z3242,(R (R (R Z5720 u32 32) u96 96) u112 112)⟩,⟨(R Z1145 u88 88),(R u109 (R u103 Z2422 103) 109),Z3661,Z6150⟩,⟨(R u29 Z1506 29),(R (R (R Z2680 u84 84) u100 100) u120 120),(R (R (R Z4377 u23 23) u32 32) u96 96),Z6582⟩⟩,⟨⟨⟨(R u72 Z289 72),Z7531,(R u72 Z289 72),(R u72 Z289 72)⟩,Z1963,Z3033,(R Z5441 u22 22)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2250,Z3325,(R Z5771 u100 100)⟩,⟨(R u93 Z1299 93),(R u113 Z2509 113),Z3758,(R Z6399 u64 64)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z2780,(R (R Z4532 u32 32) u96 96),(R Z6636 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6830 u92 92),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1763,(R u56 Z2852 56),(R Z4656 u112 112)⟩,⟨⟨(R u1 Z420 1),(R (R Z7696 u64 64) u92 92),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u56 Z2042 56),Z3080,(R (R (R Z5540 u23 23) u32 32) u96 96)⟩,⟨(R Z986 u84 84),(R u109 Z2322 109),Z3454,(R Z6001 u108 108)⟩,⟨(R Z1409 u92 92),(R u113 Z2555 113),Z3868,(R Z6512 u92 92)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6863 u108 108),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1826,Z2975,(R (R (R Z5116 u32 32) u78 78) u96 96)⟩,⟨⟨Z512,(R Z7748 u108 108),Z512,Z512⟩,Z2157,(R Z3181 u64 64),(R (R (R Z5653 u32 32) u96 96) u100 100)⟩,⟨(R (R Z1065 u22 22) u23 23),(R u109 Z2360 109),Z3620,(R Z6058 u92 92)⟩,⟨(R u93 Z1489 93),(R u113 Z2614 113),(R Z4220 u79 79),Z6546⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z7354,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,(R u109 Z1905 109),Z3006,(R (R (R (R Z5258 u32 32) u79 79) u96 96) u100 100)⟩,⟨(R u45 (R u29 Z628 29) 45),Z2235,Z3261,(R (R Z5735 u32 32) u96 96)⟩,⟨Z1193,(R (R Z2459 u16 16) u64 64),Z3710,(R Z6230 u64 64)⟩,⟨(R u93 Z1533 93),(R u113 Z2713 113),Z4463,(R Z6604 u108 108)⟩⟩,⟨⟨⟨(R u103 (R u72 Z330 72) 103),Z7543,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,Z1973,Z3038,(R (R (R Z5457 u22 22) u32 32) u96 96)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2263,Z3341,(R Z5951 u64 64)⟩,⟨Z1323,(R u113 Z2513 113),Z3762,Z6416⟩,⟨(R u113 (R u65 Z1704 65) 113),(R u56 Z2789 56),(R (R Z4543 u32 32) u96 96),(R (R Z6651 u64 64) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6664,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1730,(R u103 Z2830 103),(R (R Z4551 u32 32) u96 96)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z7563 u64 64),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,(R u103 Z2010 103),Z3045,(R (R (R Z5463 u22 22) u32 32) u96 96)⟩,⟨Z926,(R u45 Z2303 45),Z3375,Z5974⟩,⟨(R Z1356 u92 92),Z2522,Z3829,Z6432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6840,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u103 Z1808 103),(R u49 Z2895 49),Z4683⟩,⟨⟨Z466,(R (R Z7711 u64 64) u92 92),Z466,Z466⟩,(R u109 Z2110 109),(R (R Z3102 u92 92) u108 108),(R Z5552 u23 23)⟩,⟨(R u24 (R u20 Z995 20) 24),(R u109 Z2328 109),Z3463,Z6008⟩,⟨(R u20 Z1422 20),(R u49 Z2578 49),Z3879,(R Z6528 u92 92)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6951,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1831,Z2984,(R (R (R Z5142 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z536 u12 12),Z7770,(R Z536 u12 12),(R Z536 u12 12)⟩,(R Z2185 u108 108),Z3206,(R (R (R Z5708 u32 32) u96 96) u100 100)⟩,⟨(R u93 Z1083 93),(R u45 Z2385 45),Z3639,Z6080⟩,⟨(R u93 Z1494 93),(R u56 (R u20 Z2646 20) 56),(R (R Z4316 u22 22) u23 23),(R Z6567 u64 64)⟩⟩,⟨⟨⟨Z265,(R Z7514 u92 92),Z265,Z265⟩,Z1930,Z3023,(R (R (R Z5265 u32 32) u79 79) u96 96)⟩,⟨(R Z694 u16 16),(R Z2240 u108 108),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z5741 u32 32) u96 96)⟩,⟨(R Z1199 u88 88),(R u49 Z2497 49),Z3726,Z6350⟩,⟨(R u29 Z1569 29),(R u56 Z2748 56),(R (R Z4518 u32 32) u96 96),Z6616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6796,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1736,(R Z2835 u120 120),(R Z4587 u100 100)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z7604 u64 64),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,(R u103 Z2025 103),Z3062,(R (R Z5522 u23 23) u100 100)⟩,⟨(R Z932 u84 84),(R u109 Z2315 109),Z3417,(R Z5988 u92 92)⟩,⟨Z1360,(R u49 Z2530 49),Z3852,(R Z6499 u92 92)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6847 u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1819,Z2959,Z4692⟩,⟨⟨(R Z483 u12 12),Z7733,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u109 Z2122 109),(R u109 (R u93 Z3141 93) 109),(R (R Z5601 u32 32) u96 96)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R u45 Z2333 45),Z3498,Z6016⟩,⟨(R u29 Z1476 29),(R u49 Z2591 49),Z3883,Z6534⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7087,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1835,Z2989,(R (R (R Z5147 u32 32) u78 78) u96 96)⟩,⟨⟨(R u76 Z546 76),(R Z7790 u64 64),(R u76 Z546 76),(R u76 Z546 76)⟩,Z2189,Z3211,(R (R (R Z5715 u32 32) u96 96) u100 100)⟩,⟨(R Z1142 u88 88),(R u45 Z2398 45),Z3647,Z6136⟩,⟨(R u93 Z1498 93),(R (R (R Z2677 u84 84) u100 100) u120 120),(R Z4334 u22 22),(R Z6576 u108 108)⟩⟩,⟨⟨⟨Z283,Z7523,Z283,Z283⟩,Z1943,Z3030,(R (R Z5425 u22 22) u23 23)⟩,⟨(R Z747 u16 16),Z2245,Z3321,(R (R Z5751 u32 32) u96 96)⟩,⟨(R u93 Z1287 93),(R u113 Z2506 113),Z3739,Z6378⟩,⟨Z1659,Z2777,(R (R Z4527 u32 32) u96 96),(R Z6632 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6805 u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1760 u100 100),(R u56 Z2846 56),Z4615⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z7689 u92 92),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,(R u103 Z2029 103),(R Z3074 u64 64),(R (R (R Z5536 u23 23) u32 32) u96 96)⟩,⟨Z980,(R u109 Z2319 109),Z3430,Z5996⟩,⟨Z1406,(R u113 Z2552 113),Z3861,(R (R Z6507 u92 92) u108 108)⟩⟩,⟨⟨⟨Z88,Z6851,Z88,Z88⟩,Z1823,Z2968,(R (R (R (R Z5091 u22 22) u32 32) u78 78) u96 96)⟩,⟨⟨(R u76 Z499 76),(R Z7741 u108 108),(R u76 Z499 76),(R u76 Z499 76)⟩,Z2151,Z3158,(R (R Z5607 u32 32) u96 96)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R u45 Z2337 45),Z3589,Z6034⟩,⟨(R u93 Z1486 93),(R u113 Z2605 113),(R (R (R Z4147 u32 32) u78 78) u96 96),(R Z6542 u108 108)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7312,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1839,Z2993,(R (R (R (R Z5224 u23 23) u32 32) u79 79) u96 96)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z7816 u64 64),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z2210,Z3258,(R (R Z5723 u32 32) u96 96)⟩,⟨Z1146,(R Z2456 u64 64),Z3668,(R Z6192 u92 92)⟩,⟨(R u29 Z1507 29),(R u49 Z2687 49),(R (R (R Z4378 u23 23) u32 32) u96 96),Z6584⟩⟩,⟨⟨⟨Z300,(R Z7538 u64 64),Z300,Z300⟩,Z1969,Z3034,(R (R (R Z5443 u22 22) u32 32) u96 96)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2253,Z3333,Z5840⟩,⟨Z1307,(R u113 Z2510 113),Z3759,(R Z6400 u64 64)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z2781 u120 120),(R (R (R Z4534 u32 32) u96 96) u112 112),(R Z6639 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6831 u92 92),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1765,(R u56 (R u24 Z2853 24) 56),Z4663⟩,⟨⟨(R u1 Z421 1),(R (R Z7698 u92 92) u108 108),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u56 Z2044 56),Z3083,(R (R (R Z5541 u23 23) u32 32) u96 96)⟩,⟨Z988,(R u109 Z2323 109),Z3456,(R Z6002 u108 108)⟩,⟨(R Z1410 u92 92),(R u113 Z2556 113),Z3873,(R Z6514 u92 92)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6864 u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1827,Z2976,(R (R (R Z5127 u32 32) u78 78) u96 96)⟩,⟨⟨Z524,(R Z7751 u108 108),Z524,Z524⟩,Z2158,(R Z3182 u64 64),(R (R (R Z5658 u32 32) u96 96) u112 112)⟩,⟨(R u93 Z1070 93),(R u109 Z2361 109),Z3632,Z6062⟩,⟨(R u93 Z1490 93),(R u113 Z2615 113),(R Z4232 u79 79),Z6548⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7490 u92 92),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u109 Z1906 109),Z3009,(R (R (R Z5259 u32 32) u79 79) u96 96)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z2236 u108 108),Z3263,(R (R Z5736 u32 32) u96 96)⟩,⟨(R Z1195 u88 88),(R (R Z2460 u16 16) u64 64),Z3715,Z6244⟩,⟨(R u93 Z1535 93),(R u113 Z2719 113),(R (R Z4471 u32 32) u96 96),Z6606⟩⟩,⟨⟨⟨(R u72 Z332 72),Z7544,(R u72 Z332 72),(R u72 Z332 72)⟩,Z1974,Z3041,(R (R (R Z5458 u22 22) u32 32) u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z2266 u12 12),Z3351,Z5954⟩,⟨Z1327,(R u113 Z2515 113),Z3763,Z6420⟩,⟨(R u113 (R u65 Z1705 65) 113),(R u56 Z2792 56),(R (R Z4546 u32 32) u96 96),Z6654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6668,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1733,Z2831,(R Z4556 u100 100)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z7565 u64 64),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,(R u103 Z2013 103),Z3052,(R (R Z5464 u22 22) u100 100)⟩,⟨Z927,(R u45 Z2312 45),Z3382,Z5978⟩,⟨(R Z1357 u92 92),(R u49 Z2525 49),Z3830,Z6436⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6841 u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u103 Z1809 103),(R u113 Z2921 113),Z4687⟩,⟨⟨Z476,(R (R (R Z7717 u64 64) u92 92) u108 108),Z476,Z476⟩,(R u109 Z2115 109),(R (R Z3104 u92 92) u108 108),(R Z5574 u23 23)⟩,⟨(R u24 (R u20 Z996 20) 24),(R u45 Z2330 45),Z3465,Z6010⟩,⟨(R u20 Z1428 20),(R u49 Z2587 49),Z3880,(R (R Z6530 u64 64) u92 92)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6958 u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1832,Z2985,(R (R (R (R Z5143 u32 32) u78 78) u96 96) u112 112)⟩,⟨⟨Z538,(R Z7775 u64 64),Z538,Z538⟩,(R Z2186 u108 108),Z3207,(R (R (R Z5710 u32 32) u96 96) u100 100)⟩,⟨Z1139,(R u45 Z2386 45),Z3642,Z6082⟩,⟨(R u93 Z1495 93),(R u56 (R u20 Z2647 20) 56),(R (R (R Z4325 u22 22) u32 32) u96 96),Z6572⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),(R Z7516 u92 92),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,Z1936,Z3026,(R (R (R Z5266 u32 32) u79 79) u96 96)⟩,⟨(R Z695 u16 16),Z2241,Z3317,(R (R (R Z5744 u32 32) u96 96) u112 112)⟩,⟨(R u29 Z1255 29),(R u49 Z2498 49),Z3729,(R Z6358 u92 92)⟩,⟨(R u93 Z1590 93),Z2768,(R (R Z4519 u32 32) u96 96),(R Z6628 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6797,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1737,(R u56 Z2841 56),Z4596⟩,⟨⟨(R u72 Z392 72),(R Z7626 u64 64),(R u72 Z392 72),(R u72 Z392 72)⟩,(R u103 Z2026 103),Z3066,(R (R (R (R Z5532 u23 23) u32 32) u96 96) u100 100)⟩,⟨(R Z933 u84 84),(R u109 Z2316 109),Z3420,Z5990⟩,⟨Z1368,(R u113 Z2549 113),Z3854,(R Z6500 u92 92)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6848,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1820,Z2962,(R Z4704 u112 112)⟩,⟨⟨(R u76 Z488 76),(R Z7734 u108 108),(R u76 Z488 76),(R u76 Z488 76)⟩,Z2136,(R u109 (R u93 Z3147 93) 109),(R (R Z5602 u32 32) u96 96)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R u45 Z2334 45),Z3517,Z6022⟩,⟨(R u29 Z1483 29),(R u113 Z2602 113),Z3885,Z6536⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7127 u64 64) u92 92),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1836,Z2990,(R (R Z5148 u78 78) u100 100)⟩,⟨⟨(R u76 Z547 76),(R Z7795 u64 64),(R u76 Z547 76),(R u76 Z547 76)⟩,Z2197,(R Z3234 u64 64),(R (R (R Z5716 u32 32) u96 96) u100 100)⟩,⟨(R Z1143 u88 88),(R u109 (R u103 Z2419 103) 109),Z3651,Z6146⟩,⟨(R u93 Z1499 93),(R (R Z2678 u84 84) u100 100),(R Z4336 u22 22),Z6578⟩⟩,⟨⟨⟨(R u72 Z285 72),(R Z7524 u108 108),(R u72 Z285 72),(R u72 Z285 72)⟩,Z1945,Z3031,(R (R (R Z5432 u22 22) u32 32) u96 96)⟩,⟨(R Z748 u16 16),Z2247,Z3323,(R (R Z5752 u32 32) u96 96)⟩,⟨(R u93 Z1292 93),(R u113 Z2507 113),Z3741,Z6382⟩,⟨(R u49 (R u1 Z1669 1) 49),Z2778,(R (R Z4528 u32 32) u96 96),(R Z6634 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6817 u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1761 u100 100),(R u56 (R u24 Z2847 24) 56),Z4620⟩,⟨⟨Z406,(R (R Z7690 u92 92) u108 108),Z406,Z406⟩,Z2030,(R Z3077 u64 64),(R (R (R (R Z5537 u23 23) u32 32) u96 96) u112 112)⟩,⟨Z981,(R u109 Z2320 109),Z3451,Z5998⟩,⟨(R Z1407 u92 92),(R u113 Z2553 113),Z3863,(R (R Z6508 u92 92) u108 108)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6855 u64 64),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1824,Z2970,(R (R (R (R Z5104 u23 23) u32 32) u78 78) u96 96)⟩,⟨⟨(R u76 Z500 76),Z7742,(R u76 Z500 76),(R u76 Z500 76)⟩,Z2152,Z3175,(R Z5608 u100 100)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R u45 Z2338 45),Z3595,Z6046⟩,⟨(R u93 Z1487 93),(R u113 Z2612 113),(R Z4168 u78 78),(R Z6543 u108 108)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z7319 u64 64),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,(R Z1894 u39 39),Z2999,(R (R (R Z5236 u32 32) u79 79) u96 96)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z7822 u64 64) u108 108),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,Z2211,Z3259,(R (R Z5724 u32 32) u96 96)⟩,⟨(R Z1147 u88 88),(R Z2457 u16 16),Z3677,Z6210⟩,⟨(R u29 Z1510 29),(R u49 Z2693 49),(R (R Z4426 u32 32) u96 96),Z6588⟩⟩,⟨⟨⟨(R (R (R Z323 u8 8) u23 23) u39 39),(R Z7539 u108 108),(R (R (R Z323 u8 8) u23 23) u39 39),(R (R (R Z323 u8 8) u23 23) u39 39)⟩,Z1971,Z3035,(R (R (R (R Z5454 u22 22) u32 32) u96 96) u100 100)⟩,⟨(R u49 (R u1 Z849 1) 49),Z2254,Z3335,Z5841⟩,⟨Z1321,(R u113 Z2511 113),Z3760,(R Z6406 u92 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z2783 u120 120),(R (R (R Z4535 u32 32) u96 96) u112 112),(R Z6640 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z6832 u92 92) u108 108),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1788 u39 39),(R u56 (R u24 Z2856 24) 56),Z4667⟩,⟨⟨Z455,(R Z7699 u92 92),Z455,Z455⟩,(R u56 Z2047 56),Z3089,(R (R Z5542 u23 23) u100 100)⟩,⟨(R u24 (R u20 Z990 20) 24),(R u109 Z2324 109),Z3458,(R Z6003 u108 108)⟩,⟨(R Z1411 u92 92),(R u113 Z2557 113),Z3874,(R Z6516 u92 92)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6866 u108 108),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1828,Z2978,(R (R (R (R Z5138 u32 32) u78 78) u96 96) u100 100)⟩,⟨⟨Z525,(R (R Z7753 u64 64) u108 108),Z525,Z525⟩,Z2159,Z3195,(R (R Z5660 u32 32) u96 96)⟩,⟨(R u93 Z1076 93),(R u109 Z2363 109),Z3633,Z6068⟩,⟨(R u93 Z1491 93),(R u113 Z2616 113),(R Z4244 u79 79),Z6550⟩⟩,⟨⟨⟨(R u1 Z207 1),Z7493,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u109 (R u103 Z1911 103) 109),Z3011,(R (R (R Z5261 u32 32) u79 79) u96 96)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z2237 u108 108),Z3291,(R (R Z5737 u32 32) u96 96)⟩,⟨(R Z1196 u88 88),(R (R Z2461 u16 16) u64 64),Z3716,(R Z6252 u92 92)⟩,⟨Z1553,Z2731,Z4487,Z6608⟩⟩,⟨⟨⟨(R u103 (R u72 Z333 72) 103),(R Z7545 u64 64),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,Z1975,Z3042,(R (R (R (R Z5459 u22 22) u32 32) u96 96) u112 112)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2297 45),Z3352,Z5958⟩,⟨Z1353,(R u113 Z2516 113),Z3767,Z6426⟩,⟨Z1712,(R u103 Z2827 103),(R (R Z4547 u32 32) u96 96),Z6656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6707 u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1734,(R u103 Z2832 103),(R Z4579 u100 100)⟩,⟨⟨(R u72 Z386 72),(R Z7582 u92 92),(R u72 Z386 72),(R u72 Z386 72)⟩,(R u103 Z2022 103),Z3054,(R (R (R Z5510 u23 23) u32 32) u96 96)⟩,⟨Z928,(R u109 Z2313 109),Z3385,Z5980⟩,⟨Z1358,(R u49 Z2527 49),Z3843,(R Z6447 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6842,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u103 Z1810 103),Z2942,Z4688⟩,⟨⟨Z477,(R (R Z7726 u64 64) u92 92),Z477,Z477⟩,(R u109 Z2116 109),(R u45 (R u29 Z3115 29) 45),(R (R Z5587 u32 32) u96 96)⟩,⟨(R u20 Z997 20),(R u45 Z2331 45),Z3467,Z6012⟩,⟨(R (R Z1436 u12 12) u32 32),(R u49 Z2588 49),Z3881,(R (R Z6531 u64 64) u92 92)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6991 u64 64) u92 92),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1833,Z2987,(R (R (R Z5145 u32 32) u78 78) u96 96)⟩,⟨⟨(R u76 Z541 76),(R Z7776 u108 108),(R u76 Z541 76),(R u76 Z541 76)⟩,Z2187,Z3208,(R (R (R Z5711 u32 32) u96 96) u100 100)⟩,⟨Z1140,(R u45 Z2394 45),Z3644,Z6090⟩,⟨(R u93 Z1496 93),(R (R Z2675 u100 100) u120 120),(R (R (R Z4326 u22 22) u32 32) u96 96),(R Z6574 u108 108)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R (R Z7521 u64 64) u92 92),(R u72 Z276 72),(R u72 Z276 72)⟩,Z1937,Z3028,(R (R (R Z5267 u32 32) u79 79) u96 96)⟩,⟨Z741,Z2243,Z3318,(R (R (R Z5745 u32 32) u96 96) u112 112)⟩,⟨(R u93 Z1281 93),(R u49 Z2502 49),Z3733,Z6362⟩,⟨(R u93 Z1592 93),Z2769,(R (R Z4520 u32 32) u96 96),(R Z6630 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6798,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1756,(R u56 Z2843 56),Z4600⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z7631 u64 64),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,(R u103 Z2027 103),Z3068,(R (R (R Z5533 u23 23) u32 32) u96 96)⟩,⟨(R Z962 u23 23),(R u109 Z2317 109),Z3424,Z5992⟩,⟨Z1370,(R u113 Z2550 113),Z3857,(R Z6502 u92 92)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6849 u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1821,Z2965,(R (R (R (R Z5062 u32 32) u78 78) u79 79) u96 96)⟩,⟨⟨(R u76 Z489 76),Z7735,(R u76 Z489 76),(R u76 Z489 76)⟩,Z2144,(R u109 (R u93 Z3150 93) 109),(R (R (R Z5603 u32 32) u96 96) u112 112)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R u45 Z2335 45),Z3575,(R Z6026 u64 64)⟩,⟨(R u93 Z1484 93),(R u113 Z2603 113),Z3950,Z6538⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7130 u108 108),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1837,Z2991,(R Z5176 u78 78)⟩,⟨⟨(R u76 Z548 76),(R Z7797 u108 108),(R u76 Z548 76),(R u76 Z548 76)⟩,Z2198,(R Z3235 u64 64),(R (R Z5718 u32 32) u96 96)⟩,⟨(R Z1144 u88 88),(R u109 Z2420 109),Z3656,Z6148⟩,⟨Z1500,(R (R (R Z2679 u84 84) u100 100) u120 120),(R Z4364 u22 22),Z6580⟩⟩,⟨⟨⟨(R u72 Z286 72),(R Z7530 u64 64),(R u72 Z286 72),(R u72 Z286 72)⟩,Z1962,Z3032,(R Z5436 u22 22)⟩,⟨Z750,Z2248,Z3324,(R Z5758 u100 100)⟩,⟨(R u93 Z1293 93),(R u113 Z2508 113),Z3756,Z6386⟩,⟨(R u49 (R u1 Z1675 1) 49),Z2779,(R (R Z4531 u32 32) u96 96),(R Z6635 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6829 u92 92),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1762 u100 100),(R u56 (R u24 Z2850 24) 56),Z4652⟩,⟨⟨(R u1 Z408 1),(R Z7691 u92 92),(R u1 Z408 1),(R u1 Z408 1)⟩,Z2041,(R Z3078 u64 64),(R (R (R Z5539 u23 23) u32 32) u96 96)⟩,⟨(R Z985 u84 84),(R u109 Z2321 109),Z3452,Z6000⟩,⟨(R Z1408 u92 92),(R u113 Z2554 113),Z3866,(R Z6510 u92 92)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6856 u108 108),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1825,Z2973,(R (R Z5106 u23 23) u78 78)⟩,⟨⟨(R u76 Z501 76),(R Z7747 u64 64),(R u76 Z501 76),(R u76 Z501 76)⟩,Z2156,Z3176,Z5635⟩,⟨(R u24 (R u20 Z1008 20) 24),(R u45 Z2339 45),Z3613,Z6052⟩,⟨(R u93 Z1488 93),(R u113 Z2613 113),(R (R (R Z4211 u32 32) u79 79) u96 96),(R Z6544 u108 108)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R (R Z7352 u64 64) u92 92),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,(R u109 (R u103 Z1899 103) 109),Z3005,(R (R (R Z5247 u32 32) u79 79) u96 96)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z2212,Z3260,(R (R (R Z5733 u32 32) u96 96) u112 112)⟩,⟨Z1187,(R (R Z2458 u16 16) u64 64),Z3708,Z6212⟩,⟨(R u93 Z1531 93),(R u113 Z2708 113),(R (R Z4427 u32 32) u96 96),(R Z6599 u64 64)⟩⟩,⟨⟨⟨(R (R Z326 u23 23) u39 39),Z7540,(R (R Z326 u23 23) u39 39),(R (R Z326 u23 23) u39 39)⟩,Z1972,Z3037,(R (R (R Z5455 u22 22) u32 32) u96 96)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2259,Z3337,Z5842⟩,⟨Z1322,(R u113 Z2512 113),Z3761,Z6412⟩,⟨(R u113 (R u65 Z1701 65) 113),Z2787,(R (R (R Z4536 u32 32) u96 96) u112 112),(R Z6643 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z6838 u64 64) u92 92),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1789,(R u56 (R u24 Z2859 24) 56),Z4671⟩,⟨⟨Z459,(R (R Z7704 u64 64) u92 92),Z459,Z459⟩,(R u103 (R u72 Z2060 72) 103),(R Z3100 u92 92),(R (R Z5545 u23 23) u100 100)⟩,⟨(R u20 Z991 20),(R u109 Z2325 109),Z3460,(R Z6004 u108 108)⟩,⟨(R u20 Z1415 20),(R u113 Z2558 113),Z3875,(R Z6518 u92 92)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6867 u108 108),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1829,Z2979,(R (R (R Z5139 u32 32) u78 78) u96 96)⟩,⟨⟨Z529,(R Z7762 u64 64),Z529,Z529⟩,(R Z2183 u108 108),Z3201,(R (R Z5661 u32 32) u96 96)⟩,⟨(R u93 Z1077 93),Z2382,Z3635,Z6070⟩,⟨(R u93 Z1492 93),(R u113 Z2617 113),(R Z4252 u79 79),Z6556⟩⟩,⟨⟨⟨Z244,Z7495,Z244,Z244⟩,(R u109 (R u103 Z1912 103) 109),Z3018,(R (R (R Z5262 u32 32) u79 79) u96 96)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z2238 u108 108),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z5738 u32 32) u96 96) u112 112)⟩,⟨(R Z1197 u88 88),(R u49 Z2490 49),Z3719,Z6272⟩,⟨(R u29 Z1565 29),Z2734,(R (R (R Z4515 u32 32) u96 96) u100 100),Z6610⟩⟩,⟨⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z7551 u64 64) u108 108),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,Z1976,Z3043,(R (R (R Z5461 u22 22) u32 32) u96 96)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2298 45),Z3359,Z5962⟩,⟨(R Z1354 u92 92),(R u113 Z2517 113),Z3773,Z6428⟩,⟨Z1723,Z2828,(R (R Z4549 u32 32) u96 96),Z6658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14190 ok14190)
