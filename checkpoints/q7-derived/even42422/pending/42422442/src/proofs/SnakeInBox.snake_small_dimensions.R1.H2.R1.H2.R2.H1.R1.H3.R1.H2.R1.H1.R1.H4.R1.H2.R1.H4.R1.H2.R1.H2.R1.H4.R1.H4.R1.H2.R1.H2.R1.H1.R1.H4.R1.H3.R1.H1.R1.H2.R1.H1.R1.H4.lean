import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s22327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95667712540696) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 117661166649416) (lf 125906229502117) (lf 125906229502117)) (lf 1044949476249747592) (lf 3326211)) (node (node (lf 1006739467) (lf 918820090991345692) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810447) (lf 1130531059885998102) (lf 61026049810447) (lf 61026049810447)) (lf 7852433429) (lf 3195219)) (node (node (lf 10035389073414974177288) (lf 810742495222071340) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104703966975552176150) (lf 1130537660848177232) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 778271) (lf 94568939257900)) (node (node (lf 87421443301511) (lf 12080037940) (lf 87421443301511) (lf 87421443301511)) (node (lf 565315) (lf 15570108464) (lf 565315) (lf 565315)) (lf 15906726061) (lf 86871082516496))) (node (node (node (lf 1335435) (lf 7527172385566955733016) (lf 1335435) (lf 1335435)) (node (lf 2617548809) (lf 1032288) (lf 2617548809) (lf 2617548809)) (lf 8707854109071898132676) (lf 3473693)) (node (node (lf 95118293049483) (lf 117658213859356) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719405) (lf 16846225512) (lf 3288719405) (lf 3288719405)) (lf 7986667591) (lf 3162467)) (node (node (lf 14161191059) (lf 94566456229932) (lf 14161191059) (lf 14161191059)) (node (lf 516147) (lf 108860778528776) (lf 516147) (lf 516147)) (lf 7852630117) (lf 116553870237760)) (node (node (lf 10330428896601853558792) (lf 116560312827956) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 112713432342661) (lf 135253889826896) (lf 112713432342661) (lf 112713432342661)) (lf 16040927441) (lf 810727101388193808))) (node (node (node (lf 4764803079) (lf 711654507326717980) (lf 4764803079) (lf 4764803079)) (node (lf 7046832137) (lf 1130494775330652172) (lf 7046832137) (lf 7046832137)) (lf 12322920488879407054862) (lf 3359031)) (node (node (lf 7527046286980775231620) (lf 783713205037154334) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 1130537658029604902) (lf 31339638464533) (lf 31339638464533)) (lf 5839167513) (lf 3187075)) (node (node (lf 99516071190675) (lf 810743598894448686) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056363) (lf 9529851918) (lf 2056363) (lf 2056363)) (lf 7047274535) (lf 14362894422)) (node (node (lf 1269899) (lf 954875276826345526) (lf 1269899) (lf 1269899)) (node (lf 8486466154191170060422) (lf 8560181053094384680996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443547829) (lf 79173293441040))) (node (node (node (lf 1677860873) (lf 7822203199355556839452) (lf 1677860873) (lf 1677860873)) (node (lf 59926403915789) (lf 1130534357884059662) (lf 59926403915789) (lf 59926403915789)) (lf 14027399313) (lf 3260741)) (node (node (lf 783705509597364358) (lf 7822320294045380313118) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702859460773) (lf 1130512371275055172) (lf 134702859460773) (lf 134702859460773)) (lf 1728715) (lf 83567380529176)) (node (node (lf 7822122132367603810436) (lf 109962840309806) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362592287) (lf 108861718052886) (lf 4362592287) (lf 4362592287)) (lf 1621353597059760200) (lf 7822104113566684741648)) (node (node (lf 10551960982613777399822) (lf 954875276826345536) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 57729259970569) (lf 2007225) (lf 7526974227183351070744)))) (node (node (node (node (lf 155659) (lf 98966247473176) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 116561923440716) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13758980235) (lf 3326217)) (node (node (lf 7453250302387237781643) (lf 85770363207708) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957880799342247591950) (lf 16845668388) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 134705007206597) (lf 3277145)) (node (node (lf 79724190736521) (lf 7896017206044386557996) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 1130537662458789992) (lf 3825655861) (lf 3825655861)) (lf 876647) (lf 95662008434734)) (node (node (lf 118208171532423) (lf 963869282075672628) (lf 118208171532423) (lf 118208171532423)) (node (lf 1614019) (lf 114361557975096) (lf 1614019) (lf 1614019)) (lf 15906480301) (lf 774698304369164304))) (node (node (node (lf 1409392645) (lf 112160387203096) (lf 1409392645) (lf 1409392645)) (node (lf 7046832167) (lf 1130494775062216712) (lf 7046832167) (lf 7046832167)) (lf 8707854107422429315212) (lf 3408159)) (node (node (lf 95117487743109) (lf 6641602572536254922782) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719377) (lf 137999715532836) (lf 3288719377) (lf 3288719377)) (lf 65426781003799) (lf 3211625)) (node (node (lf 1220629) (lf 7822338316140471222316) (lf 1220629) (lf 1220629)) (node (lf 352283) (lf 135249057988616) (lf 352283) (lf 352283)) (lf 15638241477) (lf 1597504)) (node (node (lf 101715094446217) (lf 12080382004) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111747289221) (lf 135256305746036) (lf 117111747289221) (lf 117111747289221)) (lf 1941713) (lf 810727106220032016))) (node (node (node (lf 4765048839) (lf 711654511487467548) (lf 4765048839) (lf 4765048839)) (node (lf 10920940896786848186376) (lf 1130531059214909452) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 6510223437) (lf 3522875)) (node (node (lf 3154255887) (lf 98966650126366) (lf 3154255887) (lf 3154255887)) (node (lf 93089501971846011145191444) (lf 138001997414448) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6510256153) (lf 3383707)) (node (node (lf 117110136283283) (lf 963865983540707374) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575925) (lf 9932505108) (lf 4362575925) (lf 4362575925)) (lf 16040927463) (lf 1597536)) (node (node (lf 1279055281468424212) (lf 963886874261880886) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4899528773) (lf 7674674288259443916838) (lf 4899528773) (lf 4899528773)) (lf 2023543) (lf 7822338300747308433424))) (node (node (node (lf 110510650499207) (lf 7379508363183486566428) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739076749) (lf 1130504671472320532) (lf 130303739076749) (lf 130303739076749)) (lf 102158438002440724053245970) (lf 3211591)) (node (node (lf 1187857) (lf 112160789856286) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 1130534361507938372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14832804045) (lf 10940022812)) (node (node (lf 7822230220957885309060) (lf 112161863598126) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8523341879) (lf 101166076067876) (lf 8523341879) (lf 8523341879)) (lf 1908965) (lf 6346382602065745772560)) (node (node (lf 999903581552459918) (lf 963886874261880896) (lf 999903581552459918) (lf 999903581552459918)) (lf 128106595147973) (lf 1040507) (lf 711652308303462424)))) (node (node (node (node (lf 1204357) (lf 954846689523843096) (lf 1204357) (lf 1204357)) (node (lf 3691372583) (lf 13690994764) (lf 3691372583) (lf 3691372583)) (lf 44535388872717) (lf 3457297)) (node (node (lf 42333143965709) (lf 109961632350236) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015105872015) (lf 1007664) (lf 105015105872015) (lf 105015105872015)) (lf 1098999269653364884) (lf 3539291)) (node (node (lf 936828446616682632) (lf 918828887084285996) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362543157) (lf 76974940848136) (lf 4362543157) (lf 4362543157)) (lf 1925349) (lf 98960543318068)) (node (node (lf 1253401) (lf 7527172400960118521908) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 114362363281476) (lf 46734412161093) (lf 46734412161093)) (lf 8523735147) (lf 94567664025616))) (node (node (node (lf 10000343173) (lf 117657945423896) (lf 10000343173) (lf 10000343173)) (node (lf 3825606693) (lf 1130512367248523272) (lf 3825606693) (lf 3825606693)) (lf 7449747527) (lf 3522847)) (node (node (lf 112711552868493) (lf 7527046288075924013086) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605713) (lf 137999849750566) (lf 35737416605713) (lf 35737416605713)) (lf 135804116066455) (lf 3285391)) (node (node (lf 46731190542357) (lf 116559775957036) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548459) (lf 7674728314962298044424) (lf 1548459) (lf 1548459)) (lf 15906676901) (lf 963880284506996808)) (node (node (lf 828746454143238280) (lf 117653516058678) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1630279) (lf 8560036937906308562980) (lf 1630279) (lf 1630279)) (lf 7986896979) (lf 954842291477331984))) (node (node (node (lf 13355786375) (lf 7527046286976412385308) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 1130494775464869902) (lf 15772000427) (lf 15772000427)) (lf 6510223377) (lf 3440961)) (node (node (lf 87420906365067) (lf 86867861487646) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740181) (lf 138004682096688) (lf 101716973740181) (lf 101716973740181)) (lf 1827037) (lf 3506559)) (node (node (lf 99516071190661) (lf 918829986595995694) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094074909) (lf 134150351650836) (lf 4094074909) (lf 4094074909)) (lf 16577847527) (lf 5756068777307456864272)) (node (node (lf 990878240020267148) (lf 786486) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729796874311) (lf 1044936275599491120) (lf 57729796874311) (lf 57729796874311)) (lf 16577781975) (lf 954842294296150032))) (node (node (node (lf 110511187370117) (lf 98966515908636) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062952877763674252) (lf 1130531059751780372) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 16309215443) (lf 3391821)) (node (node (lf 26939175854089) (lf 117658348077086) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424767508531) (lf 1130531063107223622) (lf 65424767508531) (lf 65424767508531)) (lf 6510338135) (lf 86865915412510)) (node (node (lf 30238650343447) (lf 954858786970566702) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226783) (lf 135250937036836) (lf 12819226783) (lf 12819226783)) (lf 16040960235) (lf 85771570872336)) (node (node (lf 417827) (lf 117656200593472) (lf 417827) (lf 417827)) (lf 128107132035269) (lf 14093884496544365527102) (lf 774702702415675416)))) (node (node (node (node (lf 1204359) (lf 918817891968090136) (lf 1204359) (lf 1204359)) (node (lf 126455045701766) (lf 14227865684) (lf 126455045701766) (lf 126455045701766)) (lf 12249124497688531386380) (lf 3424537)) (node (node (lf 81000834017446539126980612) (lf 918820094346887196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 16845946950) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1761367) (lf 3473761)) (node (node (lf 114358941221000) (lf 918828887084367916) (lf 114358941221000) (lf 114358941221000)) (node (lf 12416614552) (lf 91268592222216) (lf 12416614552) (lf 12416614552)) (lf 8929278100447367282850) (lf 442403)) (node (node (lf 1677910025) (lf 7896125296833490157620) (lf 1677910025) (lf 1677910025)) (node (lf 97926681079912863791333380) (lf 114362497499206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407344877742) (lf 783705504295010320))) (node (node (node (lf 11074117765) (lf 6346391615862070296604) (lf 11074117765) (lf 11074117765)) (node (lf 7046897701) (lf 1130534357481406472) (lf 7046897701) (lf 7046897701)) (lf 7449698319) (lf 3457327)) (node (node (lf 112711552966797) (lf 783713200205316126) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 1130517866820010022) (lf 12148170899) (lf 12148170899)) (lf 1108003719927611542) (lf 3211639)) (node (node (lf 83418980840616371656237074) (lf 11543511084) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 2056383) (lf 9395634188) (lf 2056383) (lf 2056383)) (lf 9003074085041038983332) (lf 963886881576763476)) (node (node (lf 253979) (lf 918844280247222326) (lf 253979) (lf 253979)) (node (lf 118210990497927) (lf 1044925280483147812) (lf 118210990497927) (lf 118210990497927)) (lf 13724904574675183108148) (lf 900799095143661584))) (node (node (node (lf 11208417415) (lf 774704906270769180) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131661) (lf 1130512367651176462) (lf 26941055131661) (lf 26941055131661)) (lf 12396644407632368042000) (lf 3547567)) (node (node (lf 96217938927759) (lf 954849988058808350) (lf 96217938927759) (lf 96217938927759)) (node (lf 103916265447573) (lf 1130517868027969592) (lf 103916265447573) (lf 103916265447573)) (lf 1827027) (lf 79169334018064)) (node (node (lf 117108525670533) (lf 11677466670) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684992669) (lf 7231952420594004721684) (lf 12684992669) (lf 12684992669)) (lf 16577781927) (lf 684626311821590544)) (node (node (lf 1302559) (lf 963880277192015936) (lf 1302559) (lf 1302559)) (node (lf 5436416069) (lf 7674737355146901635140) (lf 5436416069) (lf 5436416069)) (lf 2023657) (lf 6346382606463792283672))) (node (node (node (lf 900799099506311300) (lf 954848888547098652) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941189349391) (lf 137998776008726) (lf 26941189349391) (lf 26941189349391)) (lf 5704933397) (lf 3457359)) (node (node (lf 44531361882121) (lf 7822203208151649861676) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 1130538759688732742) (lf 65424633159703) (lf 65424633159703)) (lf 778327) (lf 107212987940894)) (node (node (lf 47832447049751) (lf 11677974574) (lf 47832447049751) (lf 47832447049751)) (node (lf 1441187619047702584) (lf 135251071254566) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1941613) (lf 711647909585862672)) (node (node (lf 1466531) (lf 112163608428616) (lf 1466531) (lf 1466531)) (lf 1044949476249747652) (lf 3260675) (lf 783709902341521432))))) (node (node (node (node (node (lf 155653) (lf 783709906502271000) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 963880279876485192) (lf 125906229436549) (lf 125906229436549)) (lf 1044949476249731208) (lf 3482023)) (node (node (lf 9597722763) (lf 954848888547180572) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 1130534358420930582) (lf 61026049777679) (lf 61026049777679)) (lf 64327135043605) (lf 3342675)) (node (node (lf 10035389090457605750796) (lf 7379508371979579588652) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93696104730989123407757334) (lf 1130538760359821392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8523603999) (lf 11544059948)) (node (node (lf 118208171548823) (lf 98964502659124) (lf 118208171548823) (lf 118208171548823)) (node (lf 581699) (lf 16375513136) (lf 581699) (lf 581699)) (lf 130307900154029) (lf 711647914417700880))) (node (node (node (lf 1597587) (lf 7822320290746845429784) (lf 1597587) (lf 1597587)) (node (lf 7046750245) (lf 1130481580922486792) (lf 7046750245) (lf 7046750245)) (lf 8117504253868195217548) (lf 3490077)) (node (node (lf 112710479093899) (lf 10469769244) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737416622125) (lf 16846258284) (lf 35737416622125) (lf 35737416622125)) (lf 5839052823) (lf 3195235)) (node (node (lf 12013723795) (lf 7527172396562072010796) (lf 12013723795) (lf 12013723795)) (node (lf 516139) (lf 114358336749576) (lf 516139) (lf 516139)) (lf 7315693637) (lf 117653516083264)) (node (node (lf 84122774184073) (lf 954862085505450036) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377215173) (lf 135255500439656) (lf 125908377215173) (lf 125908377215173)) (lf 1958097) (lf 810727102059282448))) (node (node (node (lf 1543626759) (lf 7379409283991684235292) (lf 1543626759) (lf 1543626759)) (node (lf 7046897673) (lf 137998104920076) (lf 7046897673) (lf 7046897673)) (lf 12322920488879407022094) (lf 3424567)) (node (node (lf 1171471) (lf 7379508364282998194206) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 1130538757541249062) (lf 64325255864357) (lf 64325255864357)) (lf 6510272585) (lf 3219847)) (node (node (lf 117108257235091) (lf 95661807026222) (lf 117108257235091) (lf 117108257235091)) (node (lf 2056347) (lf 114358739402766) (lf 2056347) (lf 2056347)) (lf 7986864231) (lf 117660831432790)) (node (node (lf 1286173) (lf 963882476215304246) (lf 1286173) (lf 1286173)) (node (lf 1035945575395639430) (lf 8781695104366632828964) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443416757) (lf 7527172381168909221904))) (node (node (node (lf 40133852274697) (lf 95667980976156) (lf 40133852274697) (lf 40133852274697)) (node (lf 95119232770189) (lf 1130538755930636302) (lf 95119232770189) (lf 95119232770189)) (lf 114912656949392) (lf 3293509)) (node (node (lf 783713206245908618) (lf 109961766567966) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702322458773) (lf 1130517868833275972) (lf 134702322458773) (lf 134702322458773)) (lf 2056403) (lf 10200834072)) (node (node (lf 7822230220957885309074) (lf 900815591442022446) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8523358271) (lf 135249997512726) (lf 8523358271) (lf 8523358271)) (lf 1908967) (lf 83572547584016)) (node (node (lf 855771350710796430) (lf 963882476215304256) (lf 855771350710796430) (lf 855771350710796430)) (lf 7047094345) (lf 16443580601) (lf 85772107743256)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810731504266543128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 954875279644983372) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 15772246155) (lf 3178765)) (node (node (lf 1155085) (lf 7527172387765978988572) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 11141341222) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 121510330671253) (lf 3359067)) (node (node (lf 114908697059465) (lf 98967589650476) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772813337) (lf 1130538761970434152) (lf 31339772813337) (lf 31339772813337)) (lf 942183) (lf 954870335063883822)) (node (node (lf 711652314142883974) (lf 98962489475124) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1630403) (lf 127555697705016) (lf 1630403) (lf 1630403)) (lf 130307497500845) (lf 774698305040252944))) (node (node (node (lf 4630618117) (lf 918817895323631640) (lf 4630618117) (lf 4630618117)) (node (lf 3825524745) (lf 137997836484616) (lf 3825524745) (lf 3825524745)) (lf 8707854109071898083468) (lf 3440927)) (node (node (lf 112709673787525) (lf 774706000950558750) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416622097) (lf 1130504672546062372) (lf 35737416622097) (lf 35737416622097)) (lf 65426780905495) (lf 3309929)) (node (node (lf 29139004465171) (lf 112161729380396) (lf 29139004465171) (lf 29139004465171)) (node (lf 94905178124558540946620442) (lf 738665108900970504) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15638241445) (lf 918844288233209928)) (node (node (lf 828746454143238280) (lf 12080627764) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8412634141899923931268) (lf 747687701318516772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1908945) (lf 79169132609552))) (node (node (node (lf 9597689991) (lf 6641602571436743295004) (lf 9597689991) (lf 9597689991)) (node (lf 3154485291) (lf 1130533258238197772) (lf 3154485291) (lf 3154485291)) (lf 5436448785) (lf 3350935)) (node (node (lf 2080497675) (lf 810734802801426462) (lf 2080497675) (lf 2080497675)) (node (lf 93091568025198314593337380) (lf 138002668585008) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6510157849) (lf 3408255)) (node (node (lf 86321931657349) (lf 11677384750) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362575917) (lf 101165002326036) (lf 4362575917) (lf 4362575917)) (lf 16577798375) (lf 1335422)) (node (node (lf 1279055281468424204) (lf 14227767350) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 57729259987013) (lf 8560118003799113007142) (lf 57729259987013) (lf 57729259987013)) (lf 69826975031351) (lf 112159850332176))) (node (node (node (lf 110511187370119) (lf 7527082315773431414812) (lf 110511187370119) (lf 110511187370119)) (node (lf 846771849111306380) (lf 1130511268542185492) (lf 846771849111306380) (lf 846771849111306380)) (lf 14430150867) (lf 3260743)) (node (node (lf 9346855575561) (lf 918821193858514974) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002839869819446395028) (lf 1130537660042870852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14832803997) (lf 10469531676)) (node (node (lf 1237015) (lf 918829989951537198) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 108862657576996) (lf 4228243487) (lf 4228243487)) (lf 15638241481) (lf 702640710331105296)) (node (node (lf 8191210140077751713934) (lf 14227767360) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 110514274869385) (lf 2056435) (lf 86871619387416)))) (node (node (node (node (lf 1335429) (lf 10200989720) (lf 1335429) (lf 1335429)) (node (lf 127005338427527) (lf 13691240524) (lf 127005338427527) (lf 127005338427527)) (lf 59928551661581) (lf 3195157)) (node (node (lf 42334217707533) (lf 900805695837372444) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384938639) (lf 2056240) (lf 131403384938639) (lf 131403384938639)) (lf 1098995421161226388) (lf 3318163)) (node (node (lf 936828446616682632) (lf 954857684640120876) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953542169) (lf 78074452492296) (lf 35737953542169) (lf 35737953542169)) (lf 1990885) (lf 12080144436)) (node (node (lf 13745439023113) (lf 7822320306140008218676) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 127556503011396) (lf 55531042086981) (lf 55531042086981)) (lf 8523735087) (lf 774698309201002512))) (node (node (node (lf 11074084997) (lf 963853891597418520) (lf 11074084997) (lf 11074084997)) (node (lf 3288637449) (lf 1130517864806744072) (lf 3288637449) (lf 3288637449)) (lf 5436399631) (lf 3424553)) (node (node (lf 95118293049477) (lf 7822194193255813709854) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477585) (lf 1130504672680280102) (lf 4362477585) (lf 4362477585)) (lf 1108007568553951430) (lf 3482023)) (node (node (lf 46732801155093) (lf 954857687458938924) (lf 46732801155093) (lf 46732801155093)) (node (lf 2056381) (lf 8560172030501967134728) (lf 2056381) (lf 2056381)) (lf 16443547845) (lf 13422362691)) (node (node (lf 101165338640520) (lf 6442975286) (lf 101165338640520) (lf 101165338640520)) (node (lf 5839069255) (lf 8781397866791225835556) (lf 5839069255) (lf 5839069255)) (lf 16443662547) (lf 79171280093200))) (node (node (node (lf 10134610055) (lf 7822194192156302082076) (lf 10134610055) (lf 10134610055)) (node (lf 11745452171) (lf 137998239137806) (lf 11745452171) (lf 11745452171)) (lf 53331750395977) (lf 3473729)) (node (node (lf 96216999387275) (lf 10603642910) (lf 96216999387275) (lf 96216999387275)) (node (lf 99517816152213) (lf 138005084799024) (lf 99517816152213) (lf 99517816152213)) (lf 1810643) (lf 3539327)) (node (node (lf 117108257235077) (lf 954858784151830574) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094009373) (lf 135249863294996) (lf 4094009373) (lf 4094009373)) (lf 16040911047) (lf 5829855753602429288464)) (node (node (lf 990895282651873428) (lf 1032246) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7047028807) (lf 1044949469739221040) (lf 7047028807) (lf 7047028807)) (lf 135805928259798) (lf 117657408552976))) (node (node (node (lf 110511187435657) (lf 810733703289798684) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709974640019669132) (lf 1130534358286712852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14430134419) (lf 3457357)) (node (node (lf 44531361898505) (lf 10603986974) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772698647) (lf 1130533262130511942) (lf 31339772698647) (lf 31339772698647)) (lf 794719) (lf 10940039198)) (node (node (lf 47830836387863) (lf 117659421818926) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819218590) (lf 11140464678) (lf 12819218590) (lf 12819218590)) (lf 15906726091) (lf 702640715162943504)) (node (node (lf 1351843) (lf 786496) (lf 1351843) (lf 1351843)) (lf 114912455598217) (lf 115457101795695841518534718) (lf 7527046284777389129752)))) (node (node (node (node (lf 1335431) (lf 954846689523925016) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 14228111444) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 130306155323589) (lf 3375389)) (node (node (lf 86321394720907) (lf 7896161312436369653788) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 13959299099) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 5839151175) (lf 3490145)) (node (node (lf 1204243) (lf 954857684640202796) (lf 1204243) (lf 1204243)) (node (lf 516157) (lf 9127198728) (lf 516157) (lf 516157)) (lf 7315726437) (lf 1597494)) (node (node (lf 3825410071) (lf 112162266251316) (lf 3825410071) (lf 3825410071)) (node (lf 97926681115941660810297348) (lf 127556637229126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040960233) (lf 7379481334988652527632))) (node (node (node (lf 13221601413) (lf 6420178592157042720796) (lf 13221601413) (lf 13221601413)) (node (lf 7046733833) (lf 1130537656016338952) (lf 7046733833) (lf 7046733833)) (lf 7449665551) (lf 3522863)) (node (node (lf 6346382602072256233604) (lf 783713200876404766) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308936883) (lf 1130531060959739942) (lf 16308936883) (lf 16308936883)) (lf 1108007568553853078) (lf 3252619)) (node (node (lf 83418980840614172431630340) (lf 11543756844) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466539) (lf 114358605185036) (lf 1466539) (lf 1466539)) (lf 1892455) (lf 14227767363)) (node (node (lf 1286299) (lf 963880277192015926) (lf 1286299) (lf 1286299)) (node (lf 127008023044231) (lf 1071946878650023972) (lf 127008023044231) (lf 127008023044231)) (lf 16443662549) (lf 918813493921579024))) (node (node (node (lf 13355901063) (lf 783712101364776988) (lf 13355901063) (lf 13355901063)) (node (lf 26941055082509) (lf 1130517865209397262) (lf 26941055082509) (lf 26941055082509)) (lf 14027432137) (lf 3178821)) (node (node (lf 96217938911371) (lf 10603724830) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 1130531062167699512) (lf 101716973625493) (lf 101716973625493)) (lf 1827019) (lf 10939924496)) (node (node (lf 117110136348821) (lf 95665967857710) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 7305739396888977145876) (lf 1564735) (lf 1564735)) (lf 15503777959) (lf 684626312492679184)) (node (node (lf 10551816850382935736334) (lf 109957605818432) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729796874309) (lf 8560181070686570725444) (lf 57729796874309) (lf 57729796874309)) (lf 2023609) (lf 6641530511643681980440))) (node (node (node (lf 900803497552822404) (lf 963856087936057372) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941189316623) (lf 1130511268676403222) (lf 26941189316623) (lf 26941189316623)) (lf 46734814781461) (lf 3539279)) (node (node (lf 44533509398541) (lf 95669054717996) (lf 44533509398541) (lf 44533509398541)) (node (lf 93694038668630720082395158) (lf 1130531063778312272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 8523604055) (lf 783720904101576748)) (node (node (lf 84023517546404981246148614) (lf 918833285130797108) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1441187619047702576) (lf 12348489776) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 59930162339885) (lf 711647910256951312)) (node (node (lf 1351717) (lf 918844283602698312) (lf 1351717) (lf 1351717)) (lf 936859236700815496) (lf 3285391) (lf 7379481339386699038744))))) (node (node (node (node (node (lf 155655) (lf 810731500105793560) (lf 155655) (lf 155655)) (node (lf 810742502000967812) (lf 13422559304) (lf 810742502000967812) (lf 810742502000967812)) (lf 630859) (lf 3514795)) (node (node (lf 13624254603) (lf 963856087936139292) (lf 13624254603) (lf 13624254603)) (node (lf 91276186993368266130636814) (lf 1130537656955863062) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 134704470319301) (lf 3178841)) (node (node (lf 10035389090457605750792) (lf 7527082324569524437036) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1515577) (lf 1130533264412213352) (lf 1515577) (lf 1515577)) (lf 14967038111) (lf 94568939765804)) (node (node (lf 118207768879239) (lf 918833285130879028) (lf 118207768879239) (lf 118207768879239)) (node (lf 614467) (lf 16509747248) (lf 614467) (lf 614467)) (lf 15906676941) (lf 6420241635954756255760))) (node (node (node (lf 7158066364012550996100) (lf 109961363914776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606695) (lf 16845438984) (lf 3825606695) (lf 3825606695)) (lf 8707800064226900869260) (lf 3522845)) (node (node (lf 112711552835723) (lf 10470015004) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189365777) (lf 16846274670) (lf 26941189365777) (lf 26941189365777)) (lf 7986667543) (lf 3309923)) (node (node (lf 14161207443) (lf 109962706092076) (lf 14161207443) (lf 14161207443)) (node (lf 1007679) (lf 127552476479496) (lf 1007679) (lf 1007679)) (lf 7852564549) (lf 1335360)) (node (node (lf 101715094462613) (lf 117659824472116) (lf 101715094462613) (lf 101715094462613)) (node (lf 117111478853765) (lf 135255768875116) (lf 117111478853765) (lf 117111478853765)) (lf 1941737) (lf 7527082309176361648144))) (node (node (node (lf 2617368583) (lf 7526983236581629083676) (lf 2617368583) (lf 2617368583)) (node (lf 10920724719606016802824) (lf 1130512367516958732) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 1712209) (lf 3359035)) (node (node (lf 25840603766799) (lf 7527082316872943042590) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864341) (lf 138001057775664) (lf 64325255864341) (lf 64325255864341)) (lf 6510272537) (lf 3416479)) (node (node (lf 99516339626131) (lf 900815587817996334) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227824150015983770) (lf 135249460641806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7986798663) (lf 1335392)) (node (node (lf 10478020865789331144716) (lf 13690830902) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1646665) (lf 828753594659766310) (lf 1646665) (lf 1646665)) (lf 134705544077493) (lf 7822320286348798918672))) (node (node (node (lf 79791760533807327459983364) (lf 810733698457960476) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125925) (lf 1130493676355878932) (lf 130303739125925) (lf 130303739125925)) (lf 1728595) (lf 3342661)) (node (node (lf 783713206245908614) (lf 900806795349000222) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 6936804533563976614036) (lf 1130531062973005892) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 2056395) (lf 10201096216)) (node (node (lf 7822230218758660702340) (lf 7822338317239982850094) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228309039) (lf 91270471270436) (lf 4228309039) (lf 4228309039)) (lf 15638257865) (lf 684626316653428752)) (node (node (lf 999886538786652302) (lf 13690830912) (lf 999886538786652302) (lf 999886538786652302)) (lf 5436416009) (lf 1908921) (lf 702645113209454616)))) (node (node (node (node (lf 1106053) (lf 83567179120664) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 117661435084876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1679437) (lf 3244301)) (node (node (lf 24740957888523) (lf 7822320292945868685340) (lf 24740957888523) (lf 24740957888523)) (node (lf 91277957943850287122137102) (lf 16845684774) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1098999269653364932) (lf 3391835)) (node (node (lf 114908697043081) (lf 810742499382820908) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362543159) (lf 1130534364192292972) (lf 4362543159) (lf 4362543159)) (lf 106994141370981130044981282) (lf 11678277678)) (node (node (lf 963853893275631750) (lf 12080119860) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1728707) (lf 135252279214136) (lf 1728707) (lf 1728707)) (lf 1067481769849749676) (lf 7527046280379342618640))) (node (node (node (lf 4630683653) (lf 116558433779736) (lf 4630683653) (lf 4630683653)) (node (lf 7046897703) (lf 1130504670667014152) (lf 7046897703) (lf 7046897703)) (lf 7449747531) (lf 3473695)) (node (node (lf 95118293082253) (lf 774706001621647390) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477613) (lf 1130533259848810532) (lf 4362477613) (lf 4362477613)) (lf 135804116164807) (lf 3244397)) (node (node (lf 46731190509587) (lf 918828890439909420) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564861) (lf 747672308155727880) (lf 1564861) (lf 1564861)) (lf 16443613413) (lf 954873085252239432)) (node (node (lf 84122707067016) (lf 112155286831158) (lf 84122707067016) (lf 84122707067016)) (node (lf 8412670170696942895236) (lf 6789149506826970382372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130857723298000) (lf 900799095143579664))) (node (node (node (lf 10134560903) (lf 774704901438930972) (lf 10134560903) (lf 10134560903)) (node (lf 11745468587) (lf 1130534357749841932) (lf 11745468587) (lf 11745468587)) (lf 6510223433) (lf 3375425)) (node (node (lf 2080497671) (lf 86865714003998) (lf 2080497671) (lf 2080497671)) (node (lf 93091568025198314593337364) (lf 138004279394352) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1549285556453179416) (lf 3441023)) (node (node (lf 99516339658901) (lf 95665967775790) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362575901) (lf 107762072190996) (lf 4362575901) (lf 4362575901)) (lf 15638257863) (lf 1032259)) (node (node (lf 103914386137229) (lf 116556688949302) (lf 103914386137229) (lf 103914386137229)) (node (lf 40136939708425) (lf 8560226090190170095654) (lf 40136939708425) (lf 40136939708425)) (lf 13798700558169410289718) (lf 918813497277120528))) (node (node (node (lf 84122371432581) (lf 7822230220953321111580) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062952877763674276) (lf 1130512368053829652) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 16309199059) (lf 3293511)) (node (node (lf 26939175854093) (lf 116558836432926) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857884217955877012) (lf 1130538759554515012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14832738461) (lf 13087506460)) (node (node (lf 17044108140563) (lf 7896161322331974303790) (lf 17044108140563) (lf 17044108140563)) (node (lf 8523341871) (lf 114360215797796) (lf 8523341871) (lf 8523341871)) (lf 1908937) (lf 702640711002193936)) (node (node (lf 319523) (lf 116556688949312) (lf 319523) (lf 319523)) (lf 114912455614601) (lf 2056427) (lf 711652312464211992)))) (node (node (node (node (lf 1597573) (lf 83571339870232) (lf 1597573) (lf 1597573)) (node (lf 95668720124038) (lf 117661971955796) (lf 95668720124038) (lf 95668720124038)) (lf 12249124497688531386436) (lf 3277077)) (node (node (lf 42334217805837) (lf 7896125283639350624284) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780147877691534) (lf 16845832248) (lf 855780147877691534) (lf 855780147877691534)) (lf 9003002017000365523092) (lf 3375457)) (node (node (lf 114358941237388) (lf 11543167020) (lf 114358941237388) (lf 114358941237388)) (node (lf 4362543129) (lf 81372987424776) (lf 4362543129) (lf 4362543129)) (lf 1876163) (lf 13087703092)) (node (node (lf 31337759301653) (lf 900818889976905780) (lf 31337759301653) (lf 31337759301653)) (node (lf 46734412128261) (lf 134153572876356) (lf 46734412128261) (lf 46734412128261)) (lf 16040943791) (lf 6641611572038928285712))) (node (node (node (lf 13221568645) (lf 10201333784) (lf 13221568645) (lf 13221568645)) (node (lf 7046832165) (lf 1130531058946473992) (lf 7046832165) (lf 7046832165)) (lf 7449747471) (lf 3457321)) (node (node (lf 112710479093893) (lf 94568603549726) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 1130511269750145062) (lf 1466419) (lf 1466419)) (lf 999917328870719638) (lf 3195253)) (node (node (lf 29139004465157) (lf 117659287601196) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564851) (lf 8560226073697495678984) (lf 1564851) (lf 1564851)) (lf 16443547813) (lf 13423370312)) (node (node (lf 101165338624136) (lf 524342) (lf 101165338624136) (lf 101165338624136)) (node (lf 98531217821732469624815622) (lf 828752495148138532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9224480056519836713138) (lf 9664118800))) (node (node (node (lf 11208351879) (lf 7895981168451274506268) (lf 11208351879) (lf 11208351879)) (node (lf 15772016811) (lf 1130504671069667342) (lf 15772016811) (lf 15772016811)) (lf 53331750395921) (lf 3506497)) (node (node (lf 87420906365063) (lf 86869874753566) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573477) (lf 1130511270958104632) (lf 134702322573477) (lf 134702322573477)) (lf 1810635) (lf 774708755769425936)) (node (node (lf 117110136316053) (lf 963865983540789294) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058221) (lf 738671705970737172) (lf 12685058221) (lf 12685058221)) (lf 16040911015) (lf 6346364587667236257808)) (node (node (lf 990895282651873420) (lf 918844280247222336) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4899528713) (lf 7305793459875714990136) (lf 4899528713) (lf 4899528713)) (lf 2023669) (lf 9664462864))) (node (node (node (lf 684626317392527492) (lf 85766202376220) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062952877763625100) (lf 1130537656821645332) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1744981) (lf 3359055)) (node (node (lf 44533509398543) (lf 10604232734) (lf 44533509398543) (lf 44533509398543)) (node (lf 65424767508503) (lf 1130534361642156102) (lf 65424767508503) (lf 65424767508503)) (lf 8523620447) (lf 10603749406)) (node (node (lf 47832447000599) (lf 963865986225324078) (lf 47832447000599) (lf 47832447000599)) (node (lf 11806208975238779568176) (lf 101166210285606) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040943819) (lf 6346391609265000529936)) (node (node (lf 1368227) (lf 1032256) (lf 1368227) (lf 1368227)) (lf 128106595131529) (lf 3162371) (lf 94568200896536)))) (node (node (node (node (lf 1597575) (lf 10201071640) (lf 1597575) (lf 1597575)) (node (lf 3288653861) (lf 14362083414) (lf 3288653861) (lf 3288653861)) (lf 114912724033677) (lf 3391773)) (node (node (lf 95117487743115) (lf 116558702215196) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 16846028880) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7986667603) (lf 3514795)) (node (node (lf 1543675923) (lf 963864884029161516) (lf 1543675923) (lf 1543675923)) (node (lf 499763) (lf 101164197019656) (lf 499763) (lf 499763)) (lf 7852597349) (lf 109955995164736)) (node (node (lf 1677893641) (lf 918833288486420532) (lf 1677893641) (lf 1677893641)) (node (lf 117111747322053) (lf 135253218738246) (lf 117111747322053) (lf 117111747322053)) (lf 1958125) (lf 7527055287578597376016))) (node (node (node (lf 11074183301) (lf 6641539521041959993372) (lf 11074183301) (lf 11074183301)) (node (lf 3825606665) (lf 1130481581190922252) (lf 3825606665) (lf 3825606665)) (lf 12322920488879407054918) (lf 3391797)) (node (node (lf 7526974222789667537028) (lf 7379481342685233922078) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482805) (lf 1130533259983028262) (lf 1482805) (lf 1482805)) (lf 9076798001593970114710) (lf 3277175)) (node (node (lf 83418980840616371656237060) (lf 7379508373079091216430) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 2056371) (lf 135249326424076) (lf 2056371) (lf 2056371)) (lf 7449944167) (lf 14228676692)) (node (node (lf 1302683) (lf 13422362678) (lf 1302683) (lf 1302683)) (node (lf 963880284776317062) (lf 1107975676205858852) (lf 963880284776317062) (lf 963880284776317062)) (lf 16443662517) (lf 954842291477413904))) (node (node (node (lf 13356032135) (lf 7379481341585722294300) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 1130531059349127182) (lf 59926672416805) (lf 59926672416805)) (lf 114912724066449) (lf 3195205)) (node (node (lf 96217938911367) (lf 86869874835486) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 1130534360702631992) (lf 134702591025317) (lf 134702591025317)) (lf 2056415) (lf 9664225296)) (node (node (lf 117110136283269) (lf 7527172397661583638574) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592311) (lf 8560117993903508357140) (lf 4362592311) (lf 4362592311)) (lf 9076870068535266164902) (lf 7379382255796850196496)) (node (node (lf 10551960965571011592206) (lf 13422362688) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7047028805) (lf 8560226106682844512324) (lf 7047028805) (lf 7047028805)) (lf 16577798329) (lf 702645109048705048))) (node (node (node (lf 900803498022609030) (lf 10469425180) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 61026184060967) (lf 1130512368188047382) (lf 61026184060967) (lf 61026184060967)) (lf 7852433477) (lf 3244369)) (node (node (lf 44533509398537) (lf 783720901618548780) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407855654) (lf 1130533262801600592) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6376054815) (lf 810742501865848876)) (node (node (lf 87421443301523) (lf 954862082686631988) (lf 87421443301523) (lf 87421443301523)) (node (lf 1441187619047669808) (lf 13153894448) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 13429720636300764741676) (lf 7526983229984559317008)) (node (node (lf 3557138469) (lf 7896161336625625464904) (lf 3557138469) (lf 3557138469)) (lf 8560226109437932765320) (lf 3293443) (lf 7527055291976643887128))))) (node (node (node (node (node (lf 548871) (lf 7379508360984463310872) (lf 548871) (lf 548871)) (node (lf 1026919682631049378) (lf 13422805064) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 15772262603) (lf 3547567)) (node (node (lf 13624270987) (lf 10469507100) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 1130538756467507222) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 117112149942421) (lf 3211609)) (node (node (lf 10035389090457605734408) (lf 7822230229749414133804) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35737953558581) (lf 1130534363923857512) (lf 35737953558581) (lf 35737953558581)) (lf 193520556818512) (lf 95662008352814)) (node (node (lf 118208171532435) (lf 954862082686713908) (lf 118208171532435) (lf 118208171532435)) (node (lf 680003) (lf 107764488110136) (lf 680003) (lf 680003)) (lf 15906676909) (lf 6641602564839673528336))) (node (node (node (lf 4630585349) (lf 900803496814116888) (lf 4630585349) (lf 4630585349)) (node (lf 3288653833) (lf 1130493675550572552) (lf 3288653833) (lf 3288653833)) (lf 8707854109071898132620) (lf 3359007)) (node (node (lf 86321394720901) (lf 6420241643651337650206) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362477615) (lf 16510050422) (lf 4362477615) (lf 4362477615)) (lf 47834326425623) (lf 3178857)) (node (node (lf 7748434236364146507923) (lf 900814491930394668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417835) (lf 134149546344456) (lf 417835) (lf 417835)) (lf 16443580645) (lf 548928)) (node (node (lf 101715094462601) (lf 963869284760207412) (lf 101715094462601) (lf 101715094462601)) (node (lf 125908377247941) (lf 135255903092846) (lf 125908377247941) (lf 125908377247941)) (lf 15906709713) (lf 98965710602256))) (node (node (node (lf 4764917767) (lf 86871887822876) (lf 4764917767) (lf 4764917767)) (node (lf 10920940896786848202760) (lf 1130517865075179532) (lf 10920940896786848202760) (lf 10920940896786848202760)) (lf 5436448841) (lf 3391803)) (node (node (lf 2080514063) (lf 7822230222052832739358) (lf 2080514063) (lf 2080514063)) (node (lf 64324987297813) (lf 138001863180336) (lf 64324987297813) (lf 64324987297813)) (lf 6510256201) (lf 3359103)) (node (node (lf 117108525670547) (lf 954858784151748654) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548349) (lf 828740400520232974) (lf 1548349) (lf 1548349)) (lf 6912794663) (lf 786499)) (node (node (lf 1279038238836817932) (lf 112158642372662) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120453701) (lf 1044926379994775590) (lf 44535120453701) (lf 44535120453701)) (lf 1103514964915290292) (lf 109960827043856))) (node (node (node (lf 84122371432583) (lf 810733699129049116) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304812884133) (lf 137998641790996) (lf 130304812884133) (lf 130304812884133)) (lf 5839167571) (lf 3162439)) (node (node (lf 783713206178758790) (lf 7822338308443889827870) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 1130533261996294212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9224371956932425629850) (lf 13087473688)) (node (node (lf 7822230220957683957892) (lf 7896125293534955274286) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309023) (lf 11006246948) (lf 4228309023) (lf 4228309023)) (lf 15638257865) (lf 5829873768000938803216)) (node (node (lf 999903581552459926) (lf 112158642372672) (lf 999903581552459926) (lf 999903581552459926)) (lf 7047028745) (lf 135256306679992) (lf 6346391613663047041048)))) (node (node (node (node (lf 1138821) (lf 900803493190090776) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 963882478899740748) (lf 1368103) (lf 1368103)) (lf 59928820162629) (lf 3408145)) (node (node (lf 24740957921293) (lf 7896107269240841109532) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 1269808) (lf 96218744414351) (lf 96218744414351)) (lf 990909030104334484) (lf 3490139)) (node (node (lf 79724123619464) (lf 94562295398444) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558553) (lf 1130537662727225452) (lf 35737953558553) (lf 35737953558553)) (lf 1892581) (lf 11677491246)) (node (node (lf 963857191810515078) (lf 98964502741044) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1613893) (lf 108864805060676) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 7822194185559232315408))) (node (node (node (lf 9463472261) (lf 954846692342661144) (lf 9463472261) (lf 9463472261)) (node (lf 7046750217) (lf 1130511267736879112) (lf 7046750217) (lf 7046750217)) (lf 5436432399) (lf 3490079)) (node (node (lf 112710479126669) (lf 7379472335485979164702) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288702993) (lf 1130537657895387172) (lf 3288702993) (lf 3288702993)) (lf 135804653068487) (lf 3309933)) (node (node (lf 29139004497941) (lf 7896161321232462676012) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548467) (lf 1044909887320358920) (lf 1548467) (lf 1548467)) (lf 15906676933) (lf 963880277192015939)) (node (node (lf 101165338640532) (lf 116553870213174) (lf 101165338640532) (lf 101165338640532)) (node (lf 8412670172895966150788) (lf 7305658340891777351716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7986913395) (lf 918813493921497104))) (node (node (node (lf 11208302727) (lf 774704902110019612) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 1130485979371716622) (lf 11611234443) (lf 11611234443)) (lf 5436416017) (lf 3408193)) (node (node (lf 3154370575) (lf 900806791724974110) (lf 3154370575) (lf 3154370575)) (node (lf 101716973740197) (lf 138004547862576) (lf 101716973740197) (lf 101716973740197)) (lf 12765696389844098957338) (lf 3473791)) (node (node (lf 117108525703317) (lf 900815587818078254) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074925) (lf 114359142055956) (lf 4094074925) (lf 4094074925)) (lf 15638257831) (lf 1597566)) (node (node (lf 846763051944411276) (lf 14362001462) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5436416071) (lf 936849882931986480) (lf 5436416071) (lf 5436416071)) (lf 16577880279) (lf 116557896908816))) (node (node (node (lf 110510650499205) (lf 7896017197248293535772) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062944631225090188) (lf 1130517865612050452) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14295916691) (lf 3375437)) (node (node (lf 44531361898509) (lf 954849990877544478) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424645268) (lf 1130517868967493702) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 121510263619740) (lf 774708756708950046)) (node (node (lf 17044108140551) (lf 116559910174766) (lf 17044108140551) (lf 17044108140551)) (node (lf 8523341855) (lf 127554355527716) (lf 8523341855) (lf 8523341855)) (lf 7449976939) (lf 7526974222785304559632)) (node (node (lf 352291) (lf 14362001472) (lf 352291) (lf 352291)) (lf 128106595147913) (lf 14093884496544902398014) (lf 6641602569237720039448)))) (node (node (node (node (lf 1138823) (lf 900803493190172696) (lf 1138823) (lf 1138823)) (node (lf 126455515504802) (lf 963886876946251860) (lf 126455515504802) (lf 126455515504802)) (lf 12248998395249496195084) (lf 3277079)) (node (node (lf 80999653353768227677749252) (lf 112160655638556) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176664260774) (lf 16845930564) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1098999269653250196) (lf 3408225)) (node (node (lf 114358941237384) (lf 94566456148012) (lf 114358941237384) (lf 114358941237384)) (node (lf 12416622745) (lf 90169080578056) (lf 12416622745) (lf 12416622745)) (lf 1892547) (lf 109955995164726)) (node (node (lf 1677910037) (lf 7822338320538517733428) (lf 1677910037) (lf 1677910037)) (node (lf 97926681115943860034904130) (lf 135253084520516) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16040911023) (lf 783705503623921680))) (node (node (node (lf 10000375941) (lf 10201579544) (lf 10000375941) (lf 10000375941)) (node (lf 3825508361) (lf 1130533257969762312) (lf 3825508361) (lf 3825508361)) (lf 7449698375) (lf 3359023)) (node (node (lf 112711552835717) (lf 774706005782396958) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 1130512369261789222) (lf 3691421747) (lf 3691421747)) (lf 1108007568553951382) (lf 3309941)) (node (node (lf 46732801187861) (lf 963864886713696300) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564843) (lf 78074720927756) (lf 1564843) (lf 1564843)) (lf 15369543845) (lf 13690830915)) (node (node (lf 237595) (lf 8456241206) (lf 237595) (lf 237595)) (node (lf 127008023060679) (lf 891802890870849572) (lf 127008023060679) (lf 127008023060679)) (lf 2007157) (lf 79173293359120))) (node (node (node (lf 13355835527) (lf 94568469331996) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 1130511268139532302) (lf 1417261) (lf 1417261)) (lf 53331750363153) (lf 3522881)) (node (node (lf 96216999387271) (lf 918821190502973470) (lf 96216999387271) (lf 96216999387271)) (node (lf 103916265447589) (lf 1130512370469748792) (lf 103916265447589) (lf 103916265447589)) (lf 2056413) (lf 79169333936144)) (node (node (lf 99516339626117) (lf 95663954591790) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058205) (lf 6789149498030877360148) (lf 12685058205) (lf 12685058205)) (lf 16577781959) (lf 6641512492847125954576)) (node (node (lf 8117414155484147122316) (lf 954873077803057216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259986953) (lf 8560226100085774745656) (lf 57729259986953) (lf 57729259986953)) (lf 16577896681) (lf 9664708624))) (node (node (node (lf 7379382255801213173892) (lf 918820090991263772) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 1130494776001740822) (lf 1433647) (lf 1433647)) (lf 5704933445) (lf 3408207)) (node (node (lf 26939175837705) (lf 783720897457799212) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424633258007) (lf 1130537660177088582) (lf 65424633258007) (lf 65424633258007)) (lf 6510338079) (lf 13087522846)) (node (node (lf 30238650327059) (lf 11677728814) (lf 30238650327059) (lf 30238650327059)) (node (lf 11806208975238779568176) (lf 127554489745446) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9224444023324234301610) (lf 6420178585559972954128)) (node (node (lf 1400995) (lf 7822338331533634011208) (lf 1400995) (lf 1400995)) (lf 128107132035209) (lf 3187075) (lf 774702707247513624)))) (node (node (node (node (lf 1204363) (lf 83571339952152) (lf 1204363) (lf 1204363)) (node (lf 3825524773) (lf 14362329174) (lf 3825524773) (lf 3825524773)) (lf 130305886822541) (lf 3440925)) (node (node (lf 112709673787531) (lf 954848891365916700) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959233624260750) (lf 15570526312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 5839151127) (lf 3539297)) (node (node (lf 10134659219) (lf 11543248940) (lf 10134659219) (lf 10134659219)) (node (lf 1007677) (lf 107761266884616) (lf 1007677) (lf 1007677)) (lf 7047258181) (lf 112155286855744)) (node (node (lf 3825410069) (lf 7896161325630509187124) (lf 3825410069) (lf 3825410069)) (node (lf 125907840344261) (lf 127557308317776) (lf 125907840344261) (lf 125907840344261)) (lf 1958121) (lf 95667175669776))) (node (node (node (lf 13221798021) (lf 711654506655629340) (lf 13221798021) (lf 13221798021)) (node (lf 7046897713) (lf 1130493675819008012) (lf 7046897713) (lf 7046897713)) (lf 12322848423588385046542) (lf 3424565)) (node (node (lf 7527046280383705464964) (lf 95668115193886) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339638579221) (lf 1130534359494672422) (lf 31339638579221) (lf 31339638579221)) (lf 6510272597) (lf 3449251)) (node (node (lf 86321931657363) (lf 98967723868206) (lf 86321931657363) (lf 86321931657363)) (node (lf 1400987) (lf 90169483231246) (lf 1400987) (lf 1400987)) (lf 7047274567) (lf 14362001475)) (node (node (lf 1269907) (lf 109959619084342) (lf 1269907) (lf 1269907)) (node (lf 1035937878814244998) (lf 8560118002699601379364) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16443547861) (lf 9664200720))) (node (node (node (lf 1122313) (lf 7527055294175667142684) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 1130533258372415502) (lf 59926672416781) (lf 59926672416781)) (lf 14027432081) (lf 3227973)) (node (node (lf 711647915559436422) (lf 7527172388865490616350) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103915996881045) (lf 1130537659237564472) (lf 103915996881045) (lf 103915996881045)) (lf 1826971) (lf 13087408144)) (node (node (lf 6641530511650192507012) (lf 7822320302841473335342) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362592303) (lf 10066722838) (lf 4362592303) (lf 4362592303)) (lf 1908841) (lf 7526956208386795044880)) (node (node (lf 10551960982613777399830) (lf 109959619084352) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 4899512329) (lf 2007273) (lf 7379400274593406222360))) (node (node (node (lf 900803498022609028) (lf 900805692213428252) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 61026184060943) (lf 1130517865746268182) (lf 61026184060943) (lf 61026184060943)) (lf 5704818709) (lf 3162451)) (node (node (lf 10035244958226898321416) (lf 810742494550982700) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93696104730989123407855638) (lf 1130534362313244752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1040479) (lf 94568939175980)) (node (node (lf 118207768879251) (lf 98962489393204) (lf 118207768879251) (lf 118207768879251)) (node (lf 1441187618913452080) (lf 13959299120) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 15906726093) (lf 7822131135164449013776)) (node (node (lf 99517413499013) (lf 116561655005256) (lf 99517413499013) (lf 99517413499013)) (lf 1044945627757707400) (lf 3318163) (lf 7822203197156533583896))))))
set_option maxRecDepth 524288 in
private def p22327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a02325c69d0d35180632586008c13192c30445fd8d2617f2336c6930cd919ce35986728c6b1acc31a46118d66184231fc6bf0c7d18ce35f86328cff1b1433f432b8d8a0caa338c6c50ce11a0e36486828c831b24320468b8d621af233ec6bb0cf9191e36186468bf31b042fc45f58d8217d2286c6a50a19133e34884ce8d071a2c26746818d1e133a33fc68d099d11a634184688c8f1a0423445f98cfe11a2195c6470655002e2fc800a8beb17d400545fd8bfa002a300c6010015329e0dd8ca6993f0f5464f42ef87160bba106c1f3041931c62f58c7098b306f462c4c538a02314a093c1bf024d16d62f585b4839f06ec0e741d1837607420ebc1bb03ad082e0f9820a840f07cc103420983e6082210ac1f504290ebe1c483ae8aef17b42bb43c187160f02102c1f3040907960de81e483d706f40f541e3837a078a1d5c3890755332e02c8c3a9993016464e4c2d80ba30b2625c3891895331e20e83aa992705f401242758a3e198c649426f84de0cc413a4cc5825206ba661c3eb1881324e0168c929983014465fc553188132862978ca0997b013c10cc1f50aaa086265dc04f1875325e20484268cc7325c3314c2389ea308a10bc1f50ab2085a602c4ed180930ee0fa8c3a99270e0428f8c92997330541ba43b587060ed2245c05d185d048609084e6890f122c243439b87020e6a1dac4a3076932de04284e6995f015c1e144af835232ba256c4af095932d62748490996715341dfc38b00a20efa658c525090616e2651c25f0a46104c6514caf806201ea322c6c90c8a0caa08ec11d032e32b623f802d027532ae1c5854d07de0efa613c1f5184d32a60d1807a892f00c403a44938926134c24b43ad87120eb2653c4eb03a1329619d829499430e2401d8ca085b30b641688344994715bc2be4ca1883e0eaa256c4ad09cd327e0208c9a8d471b0c351850c8bff17fc3314c67804e319a64ec54f189d326e1c1854509420ed264cc66d192f158434986aa98cf0e04292847d073512ee1c583eb18cd12e625c84d9097530de02e8c36992b11ac25b4c9388fe0e6a648c54509560ed2647c02f021202fa646c011001a062a30bc6b10c2d0bbe02b83be85d70bbc19782ea991706e42f484f506de17bc5f881de984f01746134c898306141425b4c87829e13ac2484c85931a320e1a4834b121532066408c8316de08dc5c54c838476090c5b44c81964a2c7411c8b1698ff07cc01c82049813047c0af4c05803e028c604420d8a6e0832243c48709cd166614585e91809144628785110b3216b205fc083017d31d60a38c7498fb1b4c324c32b0cb2192263dc505096531e617f8c778d9a190e35f864298eb13ac1be41d583760752639c083017931c623685b498df19a435ac6c30d69037e04180de98db07dc12780248037006c28c4c6b870601241da4c6983ea155428c42c195be0b0453a4c67806a0eb2632c35f06ed318e1a6837887330e041cc46678d82199a630cc6118c62ddc10e8b6e98c708d41148b6498c32d9c5c0822316e516ce2f585b298bf0e0428f83db073116ce2d984e698bb047c0b04c5b880a105a62cc1830a0a07aa62bc4e9073a108a62ac1b906ce05c40ef4c5383720dac06781e098a3141c1bd81e78d361a7432a4169837a079a0b1c163002205a203fc1f3006614d416e820a80fb01fc006807c804711cc0118019096e12d42ab83be9847141c2f886198d8e1a52003c6bf0c31000600380011845313e0fa82188913121424484e6989b13a421346898b86179a2fdc5fb0d121332610c38903e600fc01242e185aa0b841a243e987d2311a35bc24d04d5001600280011841184e36186128bff17fc35b4c4b8a6e00fc1d54c498d26198a610c13b18421332623c54d1881311623f8822811307040444c23899a308c1cd4c438d621a221dec38b077931061c583be987b154c2ad8296986f0e2c61e46078c62141c303869e8c4f30dc3134c3f8b1e0a6a601c43f0c0618b233ccc030cf130f62ad83be9877156410c421b83ea086a61cc35903a530de3648694986b05640a3802482a7050c0a980249867093414d41d389d6074a618c4e9091d0f0e1c583c2985f0e2c2ad83c2985b07d42ad821a985711ac24a4c298cbe183635d860c8ceb1b2433a46158d621852356c6bb0d59308661086128cbb1b0c32e4c278ab60862612c61d0d2d180e301867898471974610c6c30d0d2fa62768be8983f093414b4c1d811615e460b4c1b82ba0ea424b4c1983ee07e41a24c17849a09c2603c35d180d3056327861d8d8a18720f4c0dd03d118f6362863c982702dc0ff827298230d344484c0f849a0d541a24c0d86ae302e0a6837c981307540e8835702c9301e15b82fe81cb05540da40e381c6005c07246a18da60ddc32bc6070cad18ee303863a8bef17dc350850c980b2ffc2f84c038d661b3a600c28b17ff1b3c31cc6b30c7118de364863697fb047c0124bfb816e09c25fcc1bd03d12fde235849097eb19345f9c6c90c4d2fc6368862f8d3a18ba363c6c90d8d2fbe1aa826c97db0dec5f5c6c70d9219325f4c1bb01720d640ea462386be0d340db82a306f6023c32a81cb0c0b1814311437f89e6141a0e9c1bb029e074a1bec1bb03a50c6e1bf831b06f92f9e0db834d03912f960dc84f706c2077a5f1c40708412f86187835d06f92f7e2bb833f09cd) (q (ReplayFast.packedGroup 6 0x106622584189b5709446694da98cae0de26d3c359017209c26d2c0c317f1076e062817103b51a461ab86909b4705e427e81de9b4305542494d9f861e2dea6cec31516f5366e1ce84929b330c5418d4d9786ae0df26cac355040209341364d55812635522cac5950b2e1462690cd7d1a41308e2f48c22988b0f7c62240878376021a673c35319cd30160078c049b0313ac6c04d9388d634e26c3c4490831353627f8d4c878703b41e14cf78a0633da677c35119dd0e6e016839a8bf30e1c2fc4647870e191a234c38708d1357e1a98d5e9adf140c6c34ce986d233a2675c0511add319e1ef8c668a4b00b42924ce586b23392348c4eb19d5011e023869083d306f40f44bb7807e2eda5d8c3f51761083601f820c9b230dbc5f986c70a06361c0ef85c902d612da6c7c379182a357a6c6cc4b194209aa6c5c37d03aa020c61a4d8982b2075a6c3c36f0bdd33a627d8ce89b0b0d2c15883749b07140c5f986c703be0bd42f74d8182b635fe2e184909afb02b431d4d7b815e34ea6bcc17117c904ee186831a81030204014813a82e713f40b981de9aef18642f74d75880a133a68ac5c31a2935ce0f3850699ff0a5c14d808319fd35c619b832d0b1209c2190c4ed03a90c0e04881ca86030c0c19083009adf0fb46b44d6d87ea32ca658c04d023e068c0c6401b803a006a622c19d1889106e20d8c4a84d300e413445ff8bfe32c2134c53104d208226b5c1a7191b32345d74d69821a00bc03c4d6785b612426b2c50303c12a7e5fa83789517193c1ba46a5951e2a7c1148a8a82771a9409d4c498a5e00d41f98c488ae315c46344d6383fe09aa624c41b07550f0e20983c28d5f1abc62483988437153c10d4d6186c20de22fdc4a10bf6326a6afc095039516162bf85850a31339e22480950396339c20c4d5d8c8619422bac5ed0aea139a043c4eb010e020c273833303a92f060ae8bc08743116c1d084029ab7061c0c480249ab313d42f481b70cfd355e129829a9aab0abc03081069a9b092c0648d4c9aa713c427a89f09aa314140c181e49a9f14140c181689a9b0a942ccc36d0b2616626a5c45109e6352669f8d47984a141a6a2c565076e0fe26a1c0b503ad350627084db096d34fe1a9808f039534f627a84f711b90a7604580c302290a6614e8337053134ee0a78ca68c770d5c31d4d39829e123a69bc185036534d605781d09803164c60085f29a6711cc0934d3180aa0852697c36f0a0617c231dc14d039d0a2e145863b088130fe0618c3e840f14c41034d2d8bd2281a695c211050934a61b485ee8833101420c45818b0e160428c4d2786c617ba692c31118c9348e10982969a430d6405681cf027e052c0338c6d1a1533160b58cc49a3f02a404e80249a3b136c2134d1b8812109c2118d198a5e0eb268bc405082934560aa84908c57190c3154d138a660eaa688c46f024d343e1108bc69a1702b40e7827104d6052c6854d0d84e209ac685c5310415342623584b49a0f084417e4d05815a073a681c405088134060aa82e899ff01540124cfd8096039a67dc589016209c267cc27b05f531f62f485cb056e31f267bc36f0bde33d65f881e099e713fc2028cec99e3164c2f84cef825e0722676c5f10cf21102675c15b06f91a0634086d098fb31f42f94ce98b9617ba33dc34f012a04dc0e2463b8c7619ea673c6730c41155e2ab83be99cb02b40ea4ce3807a0812316c6110c593386295869d806608221f7c3ef0d392ff60298bfc997f015c65f452589061492149c0550525337e01c820899af14dc66b4cd5807a335266ec059189d0b7e01e82df040a0d646044cdb807a14d4171820a99b314dc01f83ae99af00fc1d6469380761a4a66ac52b07d30b6c105405d80ba0fa2623c05b188d334e203857699a3134425b4ccf8a1e0822666c355182d331e0588424995705fc0934c91809a069c03d4c2f809e3272614c52b04110e6e23f839a9783170c2494bbb8a6e082a5dbc53704112ece1da84a30bf717ec3354baf809a069c03a4b6b8066081259fc051195510ae0a6835709da0df2212c42509aa10aa358c5890b590a4e14986b08cc7147c33143b5808e0ed21dec3bd167d095612a8518877b2edc5b583bd009e30ba1dec3bd167d1b0e2e1848c877b2edc1de43c38a460204015825f013230a41cc43bd96da0ef45d7805117650ef61de8c9116da1b0c028843517820f0c1148553177532461f78b6a98bf147c2b04c5b8a36326260dc33103a9301e28d85608cc7198c35f4bdf8d5215825e1c55307852ece21a83c30aa62eca5e0c4350786154c5e14bbf8292049a35fc02b0d7d2ede2198b6c8a4b14941cd4bb1806a14a41d54bad8572049a359c6b3177e2eb41148bb48d9313a435ec48f09c2108a1decb3f077a1af45b643bd80a20ef234ec0510d391b1620480888d872f045d78229176d1b0612c82bf06551afe2088c5e8d7b10cc5b546bb81360092359c6b3177208945d846b3845a08fc5d546b18aaa086a352c61500151a762a683c08d3717b45ef46938712331a348c38319211a3e2248c5a8d1b13a460d41c9836e07220edc1b903b507860dc81e0839706dc0e541c5836e07120e3c1b7038d0e5e1c083968cb30c1c60341df8372077a0eec1b903b907a61b881e88be717a42f945ef8bd217ba2f8c5e90be118c632c86308c4b196431246818d3a) (ReplayFast.packedGroup 6 0x11ac644462b807e2eea17fc17909fa0bfc31581de9d1b012c070498b931625fc18889b293170c24186898a9d17004400c80749cd716fc28c4e5f807200dc1724e5989b62fe2729c0f3163538fe729864c82c300340b04c5d98ba395a6eec2e9007a0b9a6cfc50306de077a6c1c36f1b0535961b78d6483b728844f98ddd1cbe076c49c82b11cd639640748d9f06ae38fc58d4d9f9b3e076c49c834b060a0ac41b183750c9e187469f88a29d130ea40ae8c309c7f0dc471f4e8789d210a427084949b3f27cc6ee883503b624e41588d9e99bf0d5c66f4e3f9c7e037402681e29cd727cc6ee883511e60d840ed893905620d2c4e8830f1cd53a1672b803305c9337e0a68cdf0c7539ae1ba8e6b0c990c9e1bc8bf5064d3a0e26c81ea9d03094c05186c49cff0d741ba4e7d8b1e030c14c4e7b88d639e61ce8c309cef080c1754e759c2e17c2739c1f703ea0a5a738c357151e056c66f4e6f8c560bea67acd2f06de140c67a4e5785ca395c10445f38b9617ca736c46b09d20e742464e6b97e6399a734c21900b20a52733c3671b7139962748bf685ef0da42818d6f05ee077a6e8c5eb1ba1398e01b803905d5086614d821905292c5e5928b1904462c5a730c00d01c1397e03088349cbb38ec0178017017534c627683571a61396e1a5837a9cb3076c4bb89391a9a288272ac5c309d6395266fce5719be0b9272bc2e50a6a0ba2145c36d0192164c27f844b080a0a2a72ac15b17ed300617385311bc118b627f8c0081ff18b407f4e538d8e35ba728c50503d5393e27484208c0b18143684bc784722f1a691c4d1091d343e27184d7091d2eae6918b1d16ea08bc5c54b2f982a0de2595cb2b1772343c5974b2b965608bc11d8baa99db13fc6764e4d869a392e09881c89c8b012c027829485ab0cec16a826c92af0acc1548956965b0d541678e4496572cac1118b2c9c930ebc66c803b04d536c61aa81ff1b611d161aa81ff0e89071e04881c69c8f136c05080888b6b11c42e785bd0b69383e1b785031c1e34ba722c2650689390e0b4805317f139061aa81570166073a71fc0751c7600c40e74e3d89b205a271dc02f00e938e671b8a2d047e28d271bca2b158a090c5664e35958a2ac41158a2a9b3b13f41b78ce902f2383a11bcd9d046e08ac5b24d9d9632087c58b4d239a4608b41158b249a472ddc1218b18991b0b4c1a24bff86da164c27f827317fe17ca607c04d0319076e0ed89f296bf18440824745805e09aa307c29b197a0a5220cc04f189d076e6ee88351b3a076c1598315106a018407489d116f610644798b1b02e232345af4419906a01843a48745049a06ec1aa80e906e2303c135826d011602e42bc8a110896041c30786710831303e6ca824d03fe0b3c60785eb0bda28ac2ca85191a4601d26dac371181d36562c38d949b6302cc13542738b2609ca6cecddd106a0c544bb835f05560c6c32686c7144233c44bb4a8f89d636c2193c50318a90c0610b8c2d042a016425c4285889e0412139c0c90519076e15981da83f70d74187837883b728841b180e91bba076c1268a93151e20d445189d1069a0c3c5bd83750c9e18741818a110b1201846668db5163602dc1b88baf11e605c45af41db9b3a0c1451083631bba0d5441a87450e92228c4bb89d1069a0dd4326864f0ca62fcc320861d0c2218d40ed83031422162470e8061048a07ec1808a1d0a0a0a1419b82730116029405b80ff1ab60c9a180c1750b960c02193c0c303c90a16320863717f205a4061816b050a0c9c17d4d9d9bba367441a4d9f9b3e27420edc83512ee23cc0ed89d09c670ae408f82e49c3b38744e84e318b9235ba0e2ccb9038938be2c786b09c5b170c0aa82ea9bbb0acc18b8ddd13a138ae2a885d29c5315b42004e27861a0dd2712c58904dd388e6f683029c430cdc1394e1f869a0c0a70ec21112ed33c627f8cf09c3700ec2474e198096014c0d64e179b521b4a70acc270971384e0c283b9097104f6326813997e636e2001c13d000604e2708c3611b71383e5f881de9c1b335c705c4d309c210a2704c61d0562381e327837a83f307e46ed4c0b86aa0dc431d8c0b014202cc26884d703d237e40124c3f9a5e30fc6b24d1d89a23472702c355040217041734e038ada179a649c1811925380602580789bb302e46ec4dff840217041754d1182fa34426fec46b190d37ee1b581e09bf306fc15c8c0e8ad715ac2e085e69bcb03746f24d4383fe05441754d3182ae350a5a3c211168e34c45e24df788b61ac26fac1ff18e537ce2d785fe9be30d542c3820104e537be0a28157004937b660a837a9bd70e742124de997ea078219fcbf318a5095619d8331067e09526f3c33b06620b9a6f2c0db0049378e0a080248b6b0aec2da45ff8bfe14926f0c2e705d2377e01e82089bbb0c345bd4ddb857200926ecc4ed03ad375e14b8dd50535095660c8255068923461b0835d11a1375602a8c4e9ba707541be8037017d2ce607c8b389ba30aec1a24dcf87120e2c1fc4dcd8746171429c4dcb868a306412885189b6b0d546da4dc9840209ba6e3ca9f18a937160b48bf900a603826e1c03b075d370600f818c9b7f013c10a4dbd864e0a1a6ddc39d084136e6063850103c136de0ff826e9b6b09b46d9c2cf068936c60ad81d69b5f0d5427680b903ae0b6c1374dad889604126c5c4eb1b15))) (q (ReplayFast.packedGroup 6 0xd04272810b021a29745248089008a009459d811b14e2020623f80809eb307cc295854c9e4f17b42f5838b1e4d3d5e4f8859312a915362f685eb07161532209c41307310f6e17c84ab07b53d561e98ad687b709f44a443d19eaa0f441ed8ae09eab2bbc1e58ae29ea70f4c1ee8ae08d271a4c1384f519572012457745218bda17ac0f983890a6e14621cbc52108fa103c1cb4f4f8a3e14745754b7f809e2dfa5b2cc990769151625085450b9908ee58b823b045e2d927a6c36109ee3142654c0c708a23b7a35acbb30946142c26685b90d6a1a1a651c04d006232a20ccc19909461332635c54718d51abe209802b0d5e328a58ecb6916ea088458e4f4b86220dda6f6cded17cd3c6e78d8d269e930e445c34f4789c213542464f1989ea3c627a2c4e90919058600c816086470c8c18d4f43860e0dda7a0c1fd16d93cfe1a881c89a7313ac69c4c0583763012500c34d140134460a18d1099e30db46784cff9ce633fa63ec36918f9342e1ac8d0a85db0d5c6f781f905d93cf679e89d70992205a79ec4cb098e206a79dc9ed0992207a79cc36912853cbe1a68f2e9e6f0d8c1af835d12993cd61a981ca9e67277c26189f08c0b18145f34a0186a6247a46ec8cd19d2237239cc739140212fc4ff47398986131c50a472d8e721cc425f872c9c5b0c5c7164f31802e003406047398986131c39c4f2f965e072a655c14119553cb627a84f70f0505ce1b0817298c70d846314dfb818a37ea795c37306893ca634b8506966f2cdc2834f278ab61462792c96f097e25ca5a1c9eb168312fc4f7476191e212fc47640f589ee186c30e8bf30d2e078407a85068a5f00ec1d5441f883e14ba3aec7610eb92c4e66584b281e32d040788b1301fa2d0a29cc5c1040214e2791c4f518a13c861a68c508783143c1e04f1f89c213542484f1d86a6072278dcee10da13c666bb850691fb0aac15888fc9e2f277c26389ec9e2b0ab415987929e27079c18d4eef83e63bba6fac35504da37d41384f1196560b5c5668a2b1e1f08bc5584e3986c6308a71bce391c6d3c367318c729703004415c81491cad2a3e1ab8a8e96cf2c6c5c0823b16cd2efe2378bbe99432c6c5c0822f16e51f161d28ca08ebb1f143ae4e399c7208f41208ada9e1737bc1be4f0986aa07fc6a182d505c93c1e1a681ca9ddf07dc1364edb9db60acc7774f0599ae10923b0c4cb098e1d824fbc4c913ed32ae2398caa9e0709745b645278a4e14ac1734f01869622d277fcbf51cb53bf644489e701221f026c7c4c912e12ce659c882d098a285259cc4c9097e20c216ac35505a91dfe1a98d8e8ea71d4c264877e81ef03dc59c4efb8bc20bb277cc35703f20ba417381f31bdd2c8e0798d608c0f2c8c5cf823b16d9077627b860703b9397e72f80c09def02ac0124bbf85722efa77ac5310d3932ae15c8caa9de70cec1988e849de32edc24a4eeb98963baa771c2db1dc503c65a080f101ea2c8a777c775055a3b6a776cbb71dd7123c171848c9b970d546e54de3936a368c4f74dc3806e378a009c013018114be2978dc2967700c46f1807a962300c417648a7860a0de207cced1114d03ce1a6834b10ad03ae07c80f3167603ac59140f381de03cc5884e5380a22dfe0198078966f189c0ef40f996862cdc07c8b1296832d047298b7e9b6700cc70042d785ae36ca774c1ad05b606ca152c777054903de7748b3b01ee2c8a774c0fb01fa2c42773c33b06620bb259ccb7f16722c6a772c30503653b3610f8b668e070d2c38147858f0a3b32771cc4b05ba124a6edc3570376306660c8ddb06893b863258506854b22b445d82a50ef53b3676688f7055e1e623c2c2b30f09014e029804b03610c860578320914f22ec15088ac8eef1ddc45382ab0ee91dde15182b10eed3b7e27b83611dbb141c31381e09db722b4157877a9db32a7c0f04ed786be396c45a4ed588ae11544ae4d0786ca341a769c4d3024d3b4615382ad114d1e1615382ad0f091f1626487c49d9f0d2c3c84dc1802e3702766c2a905421e2a765c4eb19c93b2600c800d02cd39ae2dd8e6a9d8f357c60a8e5a850f0a84125828698ff2edc1038c7f08490bf632182fc9d8b0adc6d34ec3829e075a6c9c4eb1b253b0627581d49d473a8c4d44ebf89d6123a75ec0b30296073a749c35d1d2539860078e609d773a2c6074c77806601d217fc2b706ce0bfa185c4ff01920c2a2f9c3690b9617cc63b8d06842b08546df805903553ab6276814b1d591a863508ce89a03170c6804eb982f231e275bc185009606ca6ecc3591bb13ad606381029b1313ac1ac80b31b113ace1b485f29d63141464a4eaf807a09aa756c0b503a11a6e2ba869a9d57173c2e885809d53092c152828a9b4f092c1a7832a888316246d3430b8b261102166c30b05993a4e1838e929d4f007c00c80e0864f0dbc19342cb856e0b2a73ac3631ce930fe5f986c7187d17ce27d85f29c470d347114ea58c3a3a42751c30713a13a861898b2f19dd1106202844b08813a7e0ba8c7886470c8c32646598b9619622a6c54d0a3131e61b485cb18f233a274ec36f1b713a6e01c8e998a56082a638c5bb18e10c8e5f98d64851b00cc1054289851a0c8c1444deb88b637aa74bce7909c2315a749ce930cb13a562a78dd49d2735741ba4e9186a204dc0e44e8f86ba0de261fc36f187d368e1b38da29777) (q (ReplayFast.packedGroup 6 0x104c2198027008a14c407e8acd032629741498aba8327104c000821509ae138c1138225146a2b6c03f83d51612125453884831411019652e8a5304522942013c4130002085402285ed03e610c40138b0d04d214c42c68a4d0822019458380fd8a7e198a032c5eb0082158c2c040418ada1caa013c43108260114291840f0bc628e402080270732199432e86090d5217ec56880fd047a089c0328add157e33546648a7303262a0a2fdcb070a7e301a2f1c5790862000410a85ad00660d041998ce11d3210cc53082710a2b012c01984d7021231cc6068c76897b0af46f9441380022b8c28a8ae5097a2b9c2cd8412897b00045718413097a15e428a8ae50a5617b41a085eb066607cc2a48519002a0824138851515ca14ac0f985eb0bda152428c8015041608241498ab50036000410a834109ae2b1c1138a2f021231dc6068df4897b000425e8ae28baf0fe403c451580022b8c218843315d2295c1498544897b10cc52b441388622ba2002c5eb0b8e175c2f182bd16062b6423f8004833b17b42f581f303390f1e0158412873710cc52f422b886628f20cec52b078d06662b68dce80030f441d880450bd600041ff839b15ca28d402081990a6a336c6878a710b8e31140ce847f05ba06c42fd8adb161608ac6658aba83330f441cd8ae5000228d40228b0908fa319c32d86610cce310c64f819916162a046658f688737000425e83d1000217ac71b839b07b714d466d82dd1a1e171a1cdc4e309ae12341e8800107620ffc022839b14760904569439b88fa27fa13aca3704822b3a000c3d10002336c03f8aa1073609d4534823f14cd0e6e1e8800100fe0f6a13ac04507a22a8429f8274800b067c25080050bf500061e88aa109c6135c2468033008a0d0419c853f1e9e0004575839b076a2a1428a8a45158208a45694515800219aa1cdc0450cd219741cd8a750a2a19ae3cb8ade8a2b0f5416d85150a62046c67140019e9e14fc0228b65000219ac116c22d156608fc558422d845a08a4562466b8cd629dc1148a788cd700cc02681a7175e118403d4545956a08a456340018a7e138c26b848d008a013c65d8001076a19ac3458a2508fa12045768a6b0b5e151417a841915aa143c1ea4a25894613741d884e3096600cc0228bb314aa27f2000c4dd0762138c26b848d1e9e32ec259804f006601141a08339144a29145438a7b094211f44fe800114ab064423080748003128400085fa948b013c5d7810b043236fa512ccbb07a2179a4a4ca95047e2a4a3cbc23f15a5145601982db03523a2c0b244bd945e090456344ab9932011a1f4c6af14910f6e5728ad5047e2b1a1eac03d07d10f462b685630a5601142f685eb03e61cd428c411b86820ccc08d43c78ace1462022c0451eba2a641ea8a24842b139426b842304d21082040c4d709c635fa022cf5d0066011474c862b01023d4c578411b821a09c2040c0450c560f2454b4045808a012c7ae811b003a17b42f581f3042a0f440408aef14b22bc429583c70a3102060228f5d023608541e8801d0bda17ac0f980810a5609fe2b18518842b0114027811b04fe12ac025821507b512ae1e78ab887b70f3c52d421584fe046c290843308762bfc2a48215154109fe7ae8045023614840258aef14b209fc57883c78a9210d457a42f98862298208dcf5d078a0d04199811b00fa043454c82f907962a5c5db8c4904e10be67ae80450096013c026811b078a01f40868a990682007419982f9150233841388c49079229ea17cca990bda17ac0f982f91576294429585190a9210ec55f42f995320ce41a082950bda17ac26e84e303e60be452e8a530a5614642a58549097a298c1ed8a6085f32a642f685eb03e62a8429585190a9210ec552411b8672011402584dd009a07ac027801d1eba17b41a085eb03e6019c08d8a59156e29f413f8af10a56146414a8ac90a9609ec57c82f90f2e031c45c427f808a3d740278ab7042b08b410a411b87a6046a10acf5d078a135c2718f531eaa335c03f8d668237011419c804b09ba01340278f5d0682138c14a811b1542152c2a484bd062e0854568843b14a5085610a8a830876293a10ac21514a2089452a4215842a2acc5618abf09560bd413f8948842b10ec1128adc82370ce41a080450096013c14a8067003a17b42f581f30a3214ac1008785159901160198f5d078a0d041998045071214541048f651ad209c47a985a715e20f24572408195ca0f1c57d4045878a00cc03c834109ca01147b38d6902160222022c033078a01ec0c880791eba0d041998339067a138c0f9802502363d9c6b4810b040a0af459d8127034e3a1410c8271042a31247b68ab7148a29645708a6d03da01141c080809edb0f2455a8ac7044a2b527b3c3c5006601ec7ae84d709c63d943158d1519ad3d967b283d907922bba7b2cae1079e2b8a102c34106660814105853104e13d767ae8a97078a3d9c7b28e5306820ccc7b64f6f9ca63d641a0833315ca3db65db8cfb18953d9e7ae8f591ece2b947b5cf5903e614dc7938f699576089c5664f679eba0f14120822f1ece30dc55a4f6783e614dc7938ab09ecb07cc7ae8a2f0a6e3d867938a291eb23d8451a4f6394523d861148a2a9ebb0f747ae4f5f87160d04272833303e633ac03d808904e2009465582049ebb3d645504f5b83da0af403d81910702) (ReplayFast.packedGroup 6 0x138c040c07f0429019667d807c808300041c783eb1edd009e000804100ca009c7b580010a422bc42a78ac9044e2ada013c0650082009c000862b00ca07cc29b8f270abe07b2032c001008214dc0f98f61146101061d884450002148429b83890bda17ac020854f18d210040008bb7088a1ac462540418002148402083b1002a11145db80650a922c142c484011895019600a8001176e10c45868b070ada162462540418abe000431581ed1ec5005622280010a4215e400a808100ca010451880150102019451a8a2b0326005403280010a6e0e242f685eb18d208aa032c08100022edc2bc8341066609c4290822f033a15540328af1159208a455b4065833a00045db857906820ccc13880df0a421554040843300c906760008bb70af20d041998271033a09a406fc0010c5600fc1c4833d09c607cc06f419d80022edc2bc8341066609c4117819d15e908be0008bb707d6394c0588c4a833b15e40008bb706820ccc1388001033a0fac315803f07120cf427181f3086a296406fc04b0212020c06f80751842324c6e18126833b00045db8c4b0162394c0ce408180022edc2bc8341066609c400a85210c563d642a4822f07ea2ec466b80b100fa0554040426988660be2117ca31045710c451c421b8d1218aa10ac3d5196908161ea849083db017c1a08343067238dc1208f10823710c458340158af211140008521002a3d64020c5530b59005600a8040808f10c45684041954a10c454c4015800214842aa85490081000600a84450002017c0238f590236100c61b411b8002011c7ac804184363da2000c015088a0854000804506820ccc0f9811b0a563d645708a310066338474c85a515e609c4207804115ea14540f640418bda17ac2a480410a31046e08d804683db10d452c411b83e607b4102811b146e14c47938f62832708a4514411b82362a8c1c585ed0bd607cc2988f270a32154c5688229157d046e0f9811b15ce14c479385448237011429e80150a3e1584354865d0d7e0144019838b088a08540f9811b04d214c4793819282370ccc26b8a4b023610d452f420583da0e2c00a8445042a01142f683410bd60ce426b84e303e62c145728a3504d214c45248f270a322b342088abb0aa603ec583829704fa25743ce83b700e608944b387fd15b61304102848d12c907b65508a97184e0054207851b0af20e2c2228215008a17b42f584d709c607cc2d685530a3214d40f68ab1158212341cb847d01fa197c28486ad0afa0ab44f041ed8a8208a456980fd81fa0e5a08dc109010631cc03a8025027e0df207ec65d0d52301a00ac001008a2a7400a857901fa07b408d8af115ca28d42918a9319d60fa4115411b9eb228c41fb8ce10b42046c0ce8af483db03f454e8015000201142f685eb09ae138c0f9822f15c22bc41c085230a5609d466a820514da125457b85250906196c0f6873d0a3107b629d85490a96153c57a8af9156e15bc2d781ed0bed09d60008ad7000208f4564422f81fa3d645668227184e2aea115c3ed19822a9210dc2411e1d03f607e8a92840b17ac1ed419d8066163c022834109ba0ce45bf8e0100f22adc52c829f009a0a0c3cd81eb018e22f207eca9d002a15e402380fd006601441f68e530216046c7af83c1041103f602382410452309c514404780022a6200ac001008a00545708af30a622b242d38af1008e28c4019820b057a08fc56b807f05b62bdc0028a6c808f169c578802784822b2200ac1f307163d6400a8ae5160a14c47938acd1576089c51a803300a20fb47298f5b041500560f980151e4e14c461b83ed04e9005654982291519001628f85250bfe19742858bde800300042098027000a2bec00a8b01008e011413485311596090411f822914662b6455c803319760f541028b03097a29ba023c001000a16b401380010826001457d851f0a7e01145658241045228cc55c8cbb0aaa2c0c66e84ab14fd00565658241047e28cc03f8ad8800b009c2098001008a14ac00a8cdb14de343c00240158002009c00a859b15fe10ec52d8e95004e000458080150b362bfc5658413008a0d0419c84d709c62ae414b827d044a2b6466a8a6f092a120c4af870b0339005629580270826000410a83b1008a17b42f581f315fa167c57f80150a32152c2a78b0315723d440238a471d362b2c1138a330a2a10ec52d40478a460f1c32d86671935005600a8c29004e00042cf821506820ccc13880470bca2b62023cacb0a560054105801d06820ce411e822514662ae428a829b0435009e2098001042a01142f685eb03e6009c023852b0a92006c28c80151852082c2cd8341066609c407e840f008103f600a84d7159e0e6c1498abd044e28dc0848e3b181a31ca023c41301fa103c2088047160a09a45244047804e104c07e8411045e011c134822a808f009c20980fd0822011a07ec02701fa0e641348a49086608bc51e439981fa009c00083b107322b34524843314ba0a4c55d8227146a04241fc8db28733009c07e8047845e10cc29f804514be019452985550482288c65d8cdd14c6293c62d8046845f00041d88293032600e41178ab104820e64514422f807200041d8822f045228ac1ccc04b0212175a0c9ca430452290207ec4130326011407e8acc8327064c2098001042a01140458341066609c41d880fd160a097c1fc89228327)))) (q (q (ReplayFast.packedGroup 6 0x348212dc01d18d908c600e8518804b0074012407782163802023c0511985004e009825d1291008632b801b860e3a3a009caa10026097400d85df09ae138c03b8529091a0084569804714562b1c23e83df132500860008021145a08c45134077800201dc0fa825b072e0084513425b83ea38d203bc01d0bd617b413f4021800208cc11e8aaa80370004199833d0035004e550825d00020ccc19e80130037177c173401384ba2a8400d804d0bbe0ccc26b84e3002614a401a8bb1075a12440d1807706423022009c01d066617ac13080010bda0d0427284d70b4a16ac2b4856304da10841608ca30a32096c1be80210025006e12e85d900350b0e187832684c30af42ef826100620ccc26b84e30bb2006c02681a3023e302403b816506422ec4246404780022b1455482c315a5006e00e84e309ba12dc1f7833902d200042f683410bd6167c2d585690ac6375c20c85190036008407383bd072e011c5644261800209845558aaf058a2992160c9030dfa15347b2426185820b0c1638a6884b7000412d8aa914860984567439784620874559425f9b4e193a12ec3971525096e000825b04be2ab212dc25d04b6292a1cbc5e5154208d40008a8884bf097c51f4047808e2b2a1c6c45106fd03d61b0834d0396187407a8e0682e70c4c0b9438b86760cc41724389803a027c77b42e9803a029c35d42dd99420b74592822716ed0b761208229163109a618882ad063508ae6788bf118a50816159831a803b0ba411586950e920074250820484570e343a78bf305ba08ac1348e9d0dbd08ae1c587290e921d3c36382f90b922fcc16e8be502d612e411584a50e610b7600e86f683330ac472d401d8e92066400e86ec83330e241cb401d803a0e3416e8740803b08ac394874f09e21cd400e8715062214540cc8655088a3b82285c45118a10e5e1c682dd0e921d3c28583970d2a1b1c3a08ce90e350e261c4838d8e920074373872907160e3426287150e9e1d041a4831309ea0d8c1bc864d0d8e0e6469386f70b9231ea290c6c719e1081610285068a3f03641b88c328a370d2428d439997e61b1c5f283991a4d146e18983788a2f14141174515869a08521a1c0ad04d5088e27a8342843f1acc10f8231046a08745e5421f8446087c5e3450b89ea13c43a145098a461aba260c36d0b26032467644bd800209aa111cbc504462f4225dc0c319e908be06c822e895f022c08a44ab8116044a251c35f06f5128627a84f70df1120e0008341066609b20b9c17317ea358223fc34d1e990f561ac83d488f719cc34c43b3876610f221bc2ad1cb5106e224850688271184207c073022d009e2688494802b009c00a43e9831612e21edc5c31b410f560568c168713053c1c442dd87160e3428282dc87a307f41568bb4879f13b405781d687130e241c68ebe879b13b469a43c7879a2c921e0c07303690e6e60a81c8873305ac2e484b8846f08dc58e43978a0e0814396434388aa141a00ec22b0a2e0e2c00e83890e6a1ca41a1873d099212fc3738317189e1c6c18683970dda05341cc8b5916b62d5c2a38c6b0ada19b45ae86ab18bd0e6638d830d071211fc5c343978e9e0d8c27a85e907161c6c1868389036e0d34747864d0c9e1b1c30e85f117ce11e423f8683086e2f521a1c38b07120e342e186c31b02124c26886ed025205545f386e70c361314363874109661d3c2e482f989ea349a174c22b0e690b760c184b484570be41e782e9068608ac16e434385f20f4c17483890b562e4a17cc38905d20e2c5c742e987920f741ec838b04562e6a16ec38b07120b745ed83e317b10b761e983cf17b90a7e1b88d4e850713441be427587663d5a134c38b071215b403983fe847313dc1b38b36845f0dc45fc422d88622e9a115c38b045616ac5cc422b87920e242d58b90843711ec341421586c60de2102c445033107b63128d74833b1384727410d821a38ea0c9c04f095d046e2358d231a1101960328b61094a2e72032c4a309422d8a024c049169a11f45a84049890211fc5ca404588662d12013c235004d01060208b9f07a62e62020c3e3079e2e6a013c01504722f3a00acbd704622f4a000c015004e000456c8acb07a208fc57d4001802a009c000862b057a148429b8bb7008a135c27182dd07aa2c042488a6f19b212040208afb0a3a1ac42a985550aa22bbc7a8806516050106000862b05ba14dc1ea84d709c6124466b85670a41009e01380010c5601042e1804881bf18ac2e18cd680830004020853707aa135c271849119ae012622d8cd88083000401383f107e638da013c001066614dc5db834108361a4a00ac0410002148401380150ab208b200ac027002a01042af821b0001009e00a8027000214dc26b84e300fe081200ac0410abe00045db8537071217b42f58cd719b200546348df6802b000466c8cd70082157c5db8df7000214dc01384bb0a42154466c8041002a14ec5db8045009201fc11640498092162458740498a3a15842c486a715e62af45d286670092326a032c5af193631bc2dc4041804e00540008537176e135c271806507ea2c14020807f07aa12442c48cd88083009c000806507ea2b340208af10a6e0e242f685eb15b6089455d8c690235019601380010c562edc6258cd701be0d04199819302aa01920c9c333067a170c17440df8002335c62580270a6e) (q (ReplayFast.packedGroup 6 0x42c25042618216123211fc10b084108ce08584188463042c1f7422d82160ef2114c10b072d089e08582e6844b042c163421d82160b120a9c10b02a5082e08582c083ef042c13f41f5821609820f9c10b046100960858024823b0994104410b823a1c940858580834f05540c9c5a709c239e208ec1f503e617da086c1cf03a20cb4268816882170ab40fb41098692197207ec45d023102661a482c28103176c5bd407f86ae0c8203bcc5517ea2f8202ec3110efd01262f282dc808f284c18188a4807f309c589402d83fe07e2004c009174600fc5cb83dd005901161418168805b01140168b28808b002402e8ba2805b00245d18047008a2e940168b79009e01245d3800917462a9c29880331dea2e141058c4f047e156c5c68b9d0bfe10ec6df8291168901265c28009174609041148b29197a2de2022c009174600fc5cb8b85048208a411a823f16522de45b88b8d008a2cf41e18509168a0a4c5d3404580fe2ea4027804500122e8c01f8b97197a2e9c29e8049173a0fb407e8ba0809300245d1853d007e2e5c2188ba1021a06440d3847d17662d8a022c0091746011402e8b28808b00245d18045008f02045b84045808a00b45bc8009174600fc0198b85047e2e3403f8c91032601942498049097227f2022c045005b00245d182291709002603b8b79008e08745948b3f173a0a3415e8ce104ae00cc113807716f200fc5cb810b07ee2e8408e8cd500fe2d4c5d4802d0a4a196c32f86610cce183433e861518d610cc0328b45175e04240748b3d082202640048cad098a116208ecb8d00ee2de41128b84821701dc5bc821d16522cfc5ce8547051a0af4113803f172e042c0268b6300ca12e41da86690c2604745a98cd5171a0bcc4dd410b843a2ca4146803300ee2de403d831702162e12113c21d165200fc5cb83c5079232cc5ce421d844e01de2f28c2f00ee2ca2040c235170901de5c6823d170901761208b84808f08745b8403f807e2e12022cc3716f100fe0228ba300ba2d1403b8047173a00fc1f98ba104522de4149822c807f011403b83f116e214dc01f8cd7189608cc0408689041508ce1f88b7119ae11d40238b9d008a2e8c1e9805d168a01dc0258537007e12145d4851d0bce3244105807b16c60af40c886b4808f01dc0228ba3008e156c119407780ee2ca21f8c045046a2e8a02ec07716520fc40278c2700ba313a1f8c045174608ce1148b7880ef01141208ba280bb2e742aa83f0808b2e140228b9d1ada2ca402e8232808b01dc5a2804507ea2e82022c07700890fd62d083f188762e9a03bc07700960154594822796f2089c5c2410b844a2e3203bcb8500ee2dc40858b29193a08ce1138b78821700fc1fa8e011ada2e74085859f174d01de5c286af17420fc41198b29006a01da357c21d16f22e141198b291ada0a4c1168b9c843b08745c2410b886210ec5d0810b168914fe0f281e309a214fa356c011001a0632355c62b0849005600a8b6c8d530c1c1cd4197869a19343278bf30c3a2f940cb81c88d4f35f468545a789d2169a132c00104c905ce1a481728a9706f46da44b78a0a12da295c0110a95095619b8254851b14ac14646938b0636aa345c4fb18f919b60a88f088a6b0d5c29a462d86923a4a2ffc001165909ce1b682728b370db431642d780020b5a1a0c3171a0109561a082548977053c6ec419986c20662220c24d08810f6e7168bb707b50cfe19f8694868702c471241f783ee1c94153870c83ef1c942ff82b30db607dc0f9834309760d3437444bb8b361bcc25d874a86870d641a144bb83ea07cc25d85fb065a0c1477785a5043d17fe0fa87010bfe0a9c36a86fb0b361bbc38287030bf60c3437f45fb8bf6358225dc1f503ee0a5c14a858f097519ae15b8eb88ccb187434b838c88ff0d341b084f708fe0dec0778de88cc70d346f6465d86c63c8a304c351060517fe15982af0e0117ee3268bf30d8e178a2fbc5e518c117ae1a68b2f1c99178e6b28e7d1a5d175e27b83791e5e193432a808b17e6192c0f085070186171e22281128b3707d40fb83710b3516e627a85f08b671954325838c8b5f13dc6fd45ab8d9633c22d3c45b1b75166e06c829484772fac632422184762c5c5bb822116dd16560b58c788b1b0cac545458586a23a822c0c58103ea07cc5b48b75043a2dea2c0c1f503e63b345b942ff860e0bfa193c29b064e0a522bec4490ef915c614d8e7307dd15be00b800d0179077e54f81de8ac30f6c6258e2c8aa70d7c1518ec68aa311547a6441786e203640f14101880a112c30886730c06040420b843f00be0e3c1d883fe8a9f0a8c632454d9d3a189c1c644b788e6061c25b454b803e0064294408f869a023c7048f348a930c5c0d7439b869a0e6c28a45218b26308a1a2c5210c99099e5f98be484cb099413383448a8b01c40358024806f020c01b801c8a832fe429fc32d03a912262d984890b8d14ee212820d16d9007600e8bfc8a6b00747854529803a3be2176c01d05d9148e00e8dca83f300740fc4519803a3062272c01d1bb5129600e8dc2894300746f7448d803a39aa210c01d1925106600e8eaa87df00746f24255803a09521dec01d18150e5e00e8d8a867b007467f4327803a15c2173c01d0b010b1e00e8594858b00746ad4153803a054a160c01d0b0909fe00e8c3484c3007468f425d803a) (ReplayFast.packedGroup 6 0x287c1b18285141a388c62888a1069208b44d24667861a273a330c973143a1f4c1768a1e850b2fa4450834d09e60a14628429186c60a42286c3591d791396272850c8c4f0e343138e668487141c5e68bc90d32090c5af465b856627ba142c35d139d07366788a1680c7018c142400b839a002a300c1cd0c0117d60e685f48a1b073428645fd839a1a8a272c1cd0bf9120e1b881bd0b120d541268d95199a374424180b7044a37e42b840fb81f6287226bc5891bd50a461af897481f703ec3e9865b13de20c450f82ed12e611441b883630cbe24d41268441141a088c71c869f0b1e195c60f829b0a36015406d89a51b62139426b82908cbf0ac4174465b93de22843e98a1f0c5b0d3422882b30cb9185615b8d068c1b0c2c33c8cf081f703ec50e413d827a146a2ffc30f1b8d173e15885a788a20ba22c6c30f139d03ee4788a1f13de20c407d82c3139d03ee1a68349114226943488b3881db03d423f80ed01f63b7a2b9c22b143d14ce3638e308a4b164c2248cf2831b0c5c6ff41238246063227ec363069633c41518bec831b01640c644c18892164c71c448d86c20a8c77f8c52890b357c23dcc2508350bde1b785e903722fcc36382f70c8910ee0a38e7888432fcc3638524883313a414983a90d79103e0618d50839b07343a643878d2a106a1c2c5c31cd907363a384f5039a0e1c1c28d590d2e141c20c8625081e1084370847b098a33bc26587230e221c742e18e6d08921c7a210c747039a0e1c1c28d5908321894327834d06c60de45f3819f0dc9103e20784210e8e13d40e68387070a356434b85070c521b2c29686f088431d1c0e68387070a3564314842102d62f9437a4421870e0e143a381cd1ab20d8c20c862517ce04a4327834d06f20c140d7440f8e8e07341c383851ab21a5c327840f071a1b6436b834d06c60c341bc440f8e8e13d40e68387070a356434b8507088a06dc21d844d08421c1c38b80d9081d10863a384f5039a0e1c1c28d590d2e141c22681b70876123421087090a2e1c8a210c1cd0e8e06dc2468369070e0e1420c86251ab2193c1a6837917ce0c1409483c1090a06ba20cc1cd0e8e06dc1c383850bd213d426743bd8ba2173c0f94381869a05e427e81de84530d7c20c41cd87021d1a0acc45d1d2d00de0e68159067200dc114805707e90eae282821d03d50e0e1ce838887031bac1d5874d07021cec26484c7097e1b94399873f0706111427a85e9070e0e14260870f08b61cdc1de867f037214ca1dec6770842030c0638d510de90e0e27a85e908a22a6c1de8677070615cc2c980c70e1e14ce14f86f487031d3427a85e907560e1c1c2873b0dba132426384bf0dca1ccc39f810d00e61bd40dc83bd0d0618a433b866f07021cdc057845d0222030c6b2438187021a3c22485730116030c230811088f71c8426486e08867028c05a802487570eac3a643b5873a11747a38422875713ac348871308f61bd41b783ab0dca0ed40ea832d06621c9c28d822b0c9a30fc38743b581161bd41b781b909ea17a41c08387070a10cc36e80af0b1a1cda1d5c47b0dea0dbc69d83b50e66130c39f8d931bfa14cc01d83ab1af6169a23dc5ff0e7e131426186e50e660ed669d808b09ea0e041da8737083611ec34745ff810a1ccc26586e50aab074c1968d4e8a6b074c69d832f065a029c04d8554876b116c1da4489879a02bc2768ead027e14d2199c083035a3864017802483770534655863b0582061403381ac821b04346a8814b027e151a043c44d0a0d0216282869108d613ac0dd808717ee0df424781d10b7e0cb419983a5091205a4042821c810f1414235814702b20ce4043821d004a0ee41fa43398a0a11ac27581bb03ca2fe42a0821d067232da292c5250be117de1ac8d04821b060c6a78d51021a0cd419680d506fa3b4c16045a788661b722d0c45f02251636341866f0d1d0e0e1c1838509e610f22c0c183029a15220a2c473030e05145d6457387060e142b2c4f3087d15566888547047e078a29fc5470a7d14d60ea832d0a8e078c2a081810a6a08fa2a3c0d501a20092219c451086514f60a781d31d5a14f209cc1390d2915161588361027a396a29ecd3b065e028c688823f004a0cb470c81e28a6f0dc411881e28a6b136c179451d81aa1472296cd2f0a4b10d46b2451d81a207dc1e6450982a600941d4848e894b0c14662443388661bd221dc5e9070e0e1421d44a1991212d42e882ee8867031c219448d8bd20e1c1c284fb0d0233a2242c1830e5d11f61a68313197233ba0bac1750c591166094844b81163a5a21dccf109fe1a02219c383070a140460181e088632f8c0f9442187060e14225843e88330aac711441180e606b21fbc07303610fd62828d0887e708c40f542e585da1fe2131ca8f02b60d5c738826305c90fc60ed87d487df0d8c2f4824b069616321f6c2230787309430443bd870a0e1c33f43b5873a13a40a78d3903261af4237846d0416028c16283978aca100a1c4c56d08b6100a179c2c118360222176c36d08a21482174c34b0cb9057e012815f02ca028476042e786b20752163c0d9053104ce16381330fbe04dc4114133825e04cc44642c790d2201c0988992821714b42b981f2806f042c01b42c582161512160c10b05d10a4e0858388803b042c00e4291821614d2141c10b05d909fe08584a484cb))) (q (ReplayFast.packedGroup 6 0x11cc35f80b707e60f8236ac1830a0a322425a85d10bb6155c6208ec903610f8604584c71e6e1b544e689a3113e0c1c79742978266118c01b8f3d0b1214142d183e1049a0dc433e8169052e02dc01f86bf9c1a09ba1f0cf37071a1a5c34f861d0cae1b5c36a8711069a392c748880882c714140f28bf9030e0624196833717f61b72099c13302c604cc6a78f3c82c727d41b886be826700dc099829f006e042426386d5143504260c18a07182213d41b181091c72141c155858f0d2a1a7c36386570bde0de42e484b9186e058c1b88c1e82c72514183893c8267058c5a783e1026512860c1850509411a8e1d68be284531a8c1144239847226da386c9e7131e182444441098cba04241a6886887ff13d41ff447d88fa1c343dc84cb0eb51c3679b870d09ea1f1c389834d0e2a16143ac875f060e114c38bcd7306f11c5626587568e27132c3a8470d8eca1dcc2c287a888fb11f44ee84cb103911f679b870d09ea11f422b85070d2e1a7c30e86570e22387c1a6865d055625a2388c7e30a3621c223ecc110e22115476a888b10422644155847c8e2313d4283865d0d2e0aac30e87fb10ba33bc49e470d9e6e08a4370870d06f21c3e1a688a48e1b193c30e84cb1056202c30487e48e13387c47443ff8a0e1b9c6bb4081810223d21f0c4c7099620b21ebc3a507fd0f2e27b850704721a5413387aa878f0f5c1f083cb078d0f865cd83e116410f5e5c78b9307ae2c7a114c9df12c627ec11488928dbb1b7405280248e0f11243e5403d84e209bc01e825a8dfb13dc76e409981161a3a01bc099006e2fa421d8d890dea1f1c26587628cf30d8c34a869f1b0636a221dc7cf02cb131c3e3415f86361e0204cc0370fae00dc5f4815f01321efc1b187cb0f4e0d240b2838786220de218dc22b0f3d059627a81e6813313d404c803717d2059418d8e130cf2134c26887cb0f0236441c3431b89ea172417c86d10c960a2620d87ca82cb026401b8be90e12172470986790df605ac387415f81322fa401b8d4f008a3544286858101060cdc1ad80c30b920594753831b05f20a2405086d30876183432b8349114d026601b87d70e0e39546c484eb006e2fa41ac870d18ea0df40af83b90dfa12e40b5870f0ec61e043d380990f69079e0f3841a8e1f1dec3dd87ab089208e237ece550b921bf2386c0850e0d1c2e3dd86e70f32112429046fd8e120d8c17c86d30cae1bf2384c4f50f761eac1b48d7708351c1e01b87008e0b11243e4470388921d7a380c7630dff13243e746fd8ec6146c3d346f58dea364a33cc359029a32ac33c46fb89a6334237cc57703e51bde2248ede8deb344c6fe458b8402379c6f845838b16160c0f946dd8dba0092379c3630a351bc620481f68ddf0acc154895a8ddb03244ad46eb84d6000464646e986c61b9e1b68f388dcb09ac19d8efb07151b863708815060e202a36bcf37106e146c36b894087e70dc41f946e1861e0c4c4c145758aea1a4a36fc46b04c20ef41d3c3a71e891b7612d86c489c7138c2594205862a081236dc4d501111b6661b8cbf183d1afe17689588d7b02840bf46bb856604ea00dc349003505fe0c2817e8cf3075c0bdc0a102f5020665489f4806f00dc65489f5006e32a40408036827313dc09c850681030dbc5f48db917e61a5411189e4806f19e4040803711ea2fa447487eb04461a7c32b86bf11a519e604088db006f19e401b86bb0d7a39044d546bd8cfa20dc4e98979071a0c3c1558f128d770d6435d867d0166073c01e86b68d773cdc41b85b30a3500de33c803706b21af40598e41039e00f436c8be906b21adc35d46bd8d7a19e236cc8090992268236bc2ab17c2260236ac2ed12dd1af65f4867d0d7a0bb44b446bd84461a7c32b867d0d7a0bb44a586bf861e081235ec2ed10011aee35d86bd05da259235ec34906c61154111865d0d3e0aac32b851b0ffd1aee35d84c905da1ff235dc34906c61154111865d0d3e0aac32b851b1001012e02581e48d6b0b9426486b385da254a357c3371c86096a351c2ed129d19f6282837117f205a40c382308cf300dc40e85af899227aa040cbe90b5e020446d88e911ea115446480ff86c613d41a482b318a102062d78be9008a020c07f85c9056602044d582b305f21b44369864b0cae088c09d897a81030c44040466f88d613a468a4669804a384c2ed860c82ff05fc01243fb87720fea330c4490f99196e1b580cf0a49185e0bf813f035d16be72085ae8c1b00941628d368b5f0534655863b014200940c285488b4f0db4292403786b213ac173803706f911fe050808909aa0b9a21dc2a70f290c6e1ac8d0c85131f5c27a85ef0d9e1b4c31c865706361e543d082110b260a2218dc3491e9505963cc87c10a4a1eea041c50d1aa2060c25c84b71912015c269802501060b9a07fc9f517d227943068958803300640068164818b16bc06280fe838b0c4c09781c4852b18446aa412382460a520bdc0b30049002e0bd861700150bd6237843a81eb03d432d87d2850b1a7c010c349004101161b8824d06b214340228537046208fc7238bf8808b05f409f804481eb287407a89350fa627bc2d38a1e845b0d7462840fb86a2072a07aca1d01f61f4c4f78661045a23c450f82850446283422088a108fe03d2142c4f70d2a1a7c5f986c70cae2f94693831b05ea273a116c45109e6) (q (ReplayFast.packedGroup 6 0xd5400f8317017a08cc2d485a5044e1a247248d45087502f601180031b2a16d4112824d006e03b46668df50ade0a646278c9d184e17442d684b9088a05ac1e58780803f01d400180231b2a16d412680ed006e007c11985a90b4a089c05e868903160edc25c8d6b0801062e2e1846b06aa363477184930d8609ac0a486fb0ade062a0b1c35503fe2f043e2826a817b0d547248d450eb9007e6ca85b5044a09341aa8ccd04da37d42b781ff053202f46278c27003e17441f44075806e008c0018d950b6a089412680ed06aa14141b8867d17f2307c0ff87451bea09ac2d485a5044e00ec2ad83fd078e181c22487c28007008c0018075007a0c5c65585b5016e038c36e8017030a19a42a481b3002601440278373097217442ec86a5043e08041698522807b162418b8cab06aa060c6a885491d6e054401280a50079057e1b98301009208dc169815f0bb22eaa0afc5b500b6137c34485630a4501d6076807502be1f5a03ac02301da000c14b85890b6a0d543ae856d08b6012c1c48401073e0ee41db81f304a209c421881628007008c03a83171956064401b80ed06aa0af424c83ad078a15b41808f3705aa17242ea82331a861834127840b038211d40aa85491e3e05ac0c180e30112022c26686870c26000c186877919161eda001cb4b1e5e000a0e0cbab09de07041f5440b888a042413887b70ee6022c1868f2e87d70fe466c821e838307041f58539077a17b420584ac85ab01d401183ad060215b418b85b5195600dc7018e130ad61a245d58071058a0ebc12d82d5076e35142d1855c85ab07041aa822703e617b46fa82d51aa23caa1d6c02300ea1584076843a80eb11c401b802306aa0eb42ea85d90bb60dcc23e8217175601f403a856f077201342c58d09077a134426f82510dd62fda1d6c02308fa0eb42b6830105ba01d41dc804d09710eb623585b500fa0c041d685690ac617942cf81f3046e094477584d5083911c623880230bb2176c1808bab0097141403a8189009511c62388505004611f4235805b096630b42b6868900ea012223ec0ed0e0101d61aa80751c7631dc01886e488e3008c07685050eba11ac64a84b3185a01f462383ad8d123b8c11042ef830612e46a086fb1912162465580b705de116c709842708621b72177c4710b1232ac177850f07760eb436e80e1014a382a177c31705de11f462c83351c0902de1aa81ff016e0544372447d8b1207cc6208693001a168c3514431814a038220ec5a50ac61be21d3c5c5074d016e23584b300b632521d2c5891e8a1a4c66681f3083a158c2d642978a0a06f42e1846b1cda32d42748f450d1a004c2438575052d071e1d28bc081db10c423e81c7004603b42c485f1199903b6076838d0d2e187438446b786c60d7446a45f181161994783447d838e0e3434b861d1e0e022c218824d00460d546b1867c8863071c1c6869f0cae0d3479b821b85660dea0e3c0370dae086c01180370906071a10dc0371952211c01185b5006e0e3434b867106aa071c12683711b2a089414d867d1bea07fc2bc86b70116361c44b41c7914a0bb44314023838e1efc0e380230be2086c23e84f30836141c22287cb0b1239b41ce84e90b7e16ec6a28430887f13cc2028449087d1afe748861d0c9e1b522f8c0370046071c10d87710fae15b42f886970c3a3a443e745f186c613cc20d8507088a1f3c74887cb0c361b1c71785f0863f033c76f421b8f4e071e01180370d7e071c18f821b110e0e3434a869717e618743048f3f025239ec46b8e671359086e011831f08d6071c35f803709e6086c1c686950d2e1b1c30e86091e7e33bc0948e7b103232242e489ad1a521c3218fc6bf038e086c1c686970c3a0c0e74889ea843700dc35f8886838f1afc4c64091836e13cc1818091080a071c18f821b0d1d128e15584a28d7f114435f46d79952211a35fc6bf004600dc36b838d0d2e1a7c30e86571c3e2f9c00d81290db239ec4e246d9871a1a5c30e80ff02651b5e01b86bf01fe229235fc0370d7e21c407688c88d7f1afc1c686970c3a2f9c0948e1f0d2a1b1c2828023006e1b5c0c186d908d6325473c85c905f2267236cc38d0d2e187470f899b02660d8c611858f0ada37da36bc38d0d3e195c1a6898103f6202235fc03710e1008e01187bf00461afc22687c68dab0c446b046bf80461e9c279850708fb1a7c32b801b0f69008e22880370046139c23e8ca909ea141c34f8657108e155e28a88c9060e234a273c3e113e911f665488f487eb27741f9c4c713d50f862a688da80471144011429788120874075c2971d61008e01b802308d614140de80eb00460fcc2358505037a0f841b88bf90db212cc23e846313ba176402043f3804611ac28281bd006e0fcc075c183094232241fa85d10aae310400b800d08fa118c05e80ea87e711ac28281bd07c20dc45fc86d9096608cc1f9847d89d215d414b43f388c6176c2ec8b890b5a1b842c78e3887c300dc2358505037a004c23e84e90aea139c2048dc5065a0cdc14b8eb1043a0ea405b8eaf091d0a5e2e886de826726ac50d8e911149042627a8f1a8047114401b813308c60a5c08489f509ea141c34a86c70046162436a84730d7e029405b802509ea060c37385ef0b9212e402b8d508047060c2c4850506e2316425080230d7e02dc1f941098212060c2c485050daa) (ReplayFast.packedGroup 6 0x34c06b80248057032c6c38d17005617d404b416d832a007c0cd84f7083613dc34a8bf318aa274c34a8bf317ca05b40b783610d3e195c28d84f703c2315434b86710d8e06e424c85e91a5e35bc2a184050892032c2c886830b62173435c86470e3226041c9824306ae029448a419b89ee066c20d42d3869624ea113c22707a9099e26589dc833713dc34a8bf305a5065e1a68525032e358430d819b04cd06560ca840b0d3e236c32b83eb0a620de41a688468a630c3c469419589ee106c27b86950d2e1a7c5f9861d0cae31544da8be5032a21f2292cbe7069a065c0cf8d60872b0e54444452389ee106a017c115022e00bc060428786ca084414345218186169a277c4cb12c1139e001893a89cb132450444e388aa1c0a26fc36d0bd23b12256c88b0f86352c49144938b261134611448799e21f5a23fc4f308f511f626488ee88e31fb426588e4887733c447a44318b0e372220ec5c502ba39da0b1c163099613244af44159006314c3f6440b89e6106a1ffc34b12550ff626589f6859b1144166410184b604021c0c36707010ed627483b4823b14c408e420188920802025c35100950fce26e84e284c70cec13140b7869202da1f5c3610d6d0f7600180f483bf0d840ef439989ea0e621d2c3710ae102161af836306c2230200fc3a5003e02141d6c44d13f102161d28085060225a21c4c0030f19021604283a511d102161d28085075a007c0018388810b0e941d684f310520fac0ab808514260f7418983491cea13242c9896487d713cc1f389691426164c73a83e9861e27121f3c34d112d0f862288660871311443ce83890cc10f76264899686730c3c19c43cb889211344ea43ad803e11244f243a58892007a1cfc4c911d90e566af89208727150c2f486710372101406585910cfe16c42e682430d72345c2bd85fc863f0c4c1a48e74860308ac5094195869a2f9c0ca8d6084870e541c984e4803f007c12184f70602141c34a8bf3100235e44a5430184860c7c00f4243848622fc00f82430fd60dfc34f8657073d0b961b988b4803f090c00f87f9117613dc283869517e631544a142d398aa26d204bc60b012d007e12184f30a0e1a545f9801f05a6315446d42d398a6233200fc7e906d6007a121c2d312d213cc28386950d8e090a169c301074a0f2c169880109e6106c34f865707b90b4e172835f05a6055c1d642e585a60d7c17243dd91f6252c1a581fa87970c041d280031d96055c79b83cb10020f7432a864b0a0e13d46c743dd8a3624fa1e5c15705ca0eb627984c108361a7c32b851b13550e961d2880110c613cc20d869f0cae25e428a830f12950e961d2835f09e6130420d869f0cae22941a68379061e274a1d2c4c1106d0e7e1538d98871313f4176878c85a713cc260841b0d3e195c1b9879305560b4a1b9c35f0546396a19cc34d1d1d0c064ac89f506da1482172c50502ae0b92177c21d02d10b964098809106e0c1c1a482b70a4a33c406186cd0da60794321865702d633e463242d58696153a14bc4eb0a0a0ce4053854082af14140a28157014e026c2a3821d03c9055e282814502ae14fc10e8547052d055e1ab8157039d0b4e3fb8be1122d0b3622487ba852f2fe419b86db0a81090e6788a12847303cc05b8c84846f176c25c41f383e60b72114c3b70ace17442ae421798963634136420189e6340a0f9cc7718c107065d58c2d0801063619d812704b5013602680511a11062e264896e81e3118c07841638ffe131c3fd415f84e214c41354101804a05ec04440ed849e11fa05bc351110d0296202868f183a1052025c2b7025e0b3201ec3e707ba2cc201bca07099620da011c4c91435007e06786fc800700f40118d95003e11ac2da85c3044a0e94011801f007a000c01b804b0123139c3df404b849a14141b88bf90cfa058c6fa401f80061efc001804b007a008c6ca85b5044a1a4c0f985631bee0ef42c48ccd014a09345f7801f1e7a05fc7748e530971012e01e824d004636541aa8e49006e000c2da822508a202dc05e8ccd1bea15bc14d829906e2313c6138d3d0ba212e4283816b0d2a1a5c5f9861d0ce2012c42088d90122235a05ec5a91a8a089a05bc00307e9012e6cf8238807b000c011804b007a02dc3e0866f0e1502de0258023007a055400183550cde170c1a08317031a15842288e031e3e0cec2b685c904660ef410b85770b46040201ec04b0006008c05e80b70f321f04115803d0ef502de011804b017a02dc18b800301da15b422d8301031617240af418b99560bbc70980e30db9057e228810187fe256c37689b70dde13cc108824281db000c07684c70d663c5a05ec003038200dc001815f017a15b4080415f88a213d428386950d2e187433882ed031502f6001803707e608a2025c04b004602f4001815f03831c2c3e0404b804602f4025815f88d6170c14b8385196a1a341d380e30026052436e807d02bd012e00180370382012c26582288097000c01180370ada04041f0804b06020b72080c9e71dfa1bb4279838d02021a620e0c2e5103d02f600180bd0f7d062e4a9885b01222542076c94f05da277a05ec0030d6a3cea03ac3f9006a100200fc3551825000e00180231b2a00dc07685b5044a007c2c484830d26333479681f30116158c35884450a0e1a5c30e8f070ee1007e0768075004616d40018d95049a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f42215ce61017d0796153830d09f1069e2e58f18816715bc0d3893f0f3e079418b80b307ba218c4bc82b306c60d34711865d0cc625a422b84bf025216244b0819312dd07963cf88fb12f20ac41b18e5b0c9e195430e864b1a7e088c431842b12d1069e0d385710f4d069e0d3856f090e0c5c05983dd06be1f5c3b8834d03ca0be42bbc6d30cae0fa20f2c5cb0f69069e2b78487062e02cc0d383dc8167053431d8d9701660284268823f03ca3a340d541a785560d7c0d382ed114a388c50941a78b120bb426184bf140e069c50d44878aee121c1518790890f0d7c767837b0c9a1b1c24345778af632142bb457b8ade0bb416982ab06be15ec2be858106ae03d40e984f118a2115425f8a0a8afb03cc251864f0c3a011a2bdc42b01e615de2d984a28aeb170c732456f8ade1d8c40082ed106d15be2b7879f0fae13141ee84fd0f2115be2b7893f0726132c4b084c5099203d41c2896e8adf0e4c2b7857185da26aa2b7c4c501ea132c1768a07099215ae1c28a1a8acf0d1416a455d88be02c42c486ab0685030608b810f08be03022adc45f015e045229dc46108051426230840087cb13a428443df88be31fa103cb6d040e14ea1ecc12907810a5e28e829684e30044006818e807b09c401e83de84e30f641f183e5166501a60378069004907fe03480e683e302a46db418d84de09c40ff8337049e08fc0b481e309b203540f8818c84ff35446558546824f08fc26984d102d2079419a80d50a8e09fc0934539869e092c29c454f86220f422a5cf310182054c70d45439c7e1452096c2590c89002e096800a894312846a84541977a177461d8b2a8a7f164c2f945398b261a2a299c153035914c612686a689cf09342734525815a151c29f8181020107460a581d08a1717a423386811d6513e61b186a0842714cc1094323869a0c8a273c37102ed1396033802481cb158418b807301c907c60a08151004907be0f781f10c89111e12582a30b310ece27c8405088e0eca177c50505dd138e1598e26897b3a9441644ad86be0a9c713441b861a204a0f6c1ed1d210c8e748831119710bfe2e582fe85ef0c8c14082f684bf0d7c18382b704be0b521f7c2a3060e0adc1f743ff9c2e349a1efcbdd07be2cd21fec7dd103604dc40243e9854e0dea1f3c83107ab20dc6ce8812872713141c943a384a600921c9c01f005628321c8c4bf13d50e26262897286ff0d7c28d433f88fe357a18ac4f7067e106a14ac91706e62532121c34b0692243201fc2690f2500ae015801f007d08b61ae89d283cf0d5412684bd0a9500ae0158243098a08b4015801f09ea079c49a834b0b1a0852116c22d0056007c26284f50fa6079c14a80ad151e2ce214ac58d0a2a2282121c2230d3e195c102422d8056007c262844909ea141c34f86570de62692101c6950d8e33a44da41c7898a0f720cdc1e51962043a0bbc0d91cd2105a0b7cdd1044900ae00f802a807f131450f402b898a27ba00fc02b105200ac00f800304860ffc01f816f02ee1324505417782ee0c3c3d785cf122100fe0158243007e05be1b1835d138d00fe121802b007e39540b7801f00060ffc1bc86550c960e343e5417786f21954264864b071a1f220b7c3130335007e00f8517007e090c015816f0692266c72a84e482df271447482c31425023e1b085fe807f090c01f802b011e1dbc0018851056205bc43b835d09e6142a0b6c64d17e63842047c02b007e000c047816d0f99023e01f801f0056090c0cb81770cfa080c00183630b0a13d428384c9099612b4116808f0f4a071c382422d871a0e220bbc0030efa352c458403f803e00ac0bb8a1313ca0f9c44b836309ea0dc406c85850406141c26484cb088a266c01f830f1cea3cbc2c7808b1aae044c1d5803500de2f041fe403f8b6a0dc406c8e51031227044dc856d007d080e34f865707d214520cdc30f12f500fe01f85d109620fe41d18255043100fe2da856d08d60dc406c8e5103121414259803f04320edc163825304aa16741d582031b9905de015822d0056090c1f381770335090e01589e4845b23ac4f381971131066e42282c310ed05de0cb88e882df0d2c1a6885082db352c496402b82da00ac271802b02da05bc0bb834b09e6066c3b28815056208b20cdc65f0ec505de015800302da1fd20b7c81d02db11240b7817703360d2c0b6419b82ee00ac273417782ee05bc32f817702de00ac111869f0cae000c35d891482ef05bc01580031d9e1f5c27a85070d3e195c0cd416f889200ac0b789f509ea141c3df82950d3105be001891e805700ac282822f003d05b6279841b13a61a7c1ae830f1b510296142841a805702943f580a50056000c27184f70a0e207434f86570ec606643fa402b814a20dc0528449003e13dc283802b103a1fd4409834b0cf100ae27b850706de1bf434a8bf31b3e010c0b681c30d2e19c4074825707aa15e4371881302ee00aa0b6c81d10261f8c1a68678814b02940b6824302de0dfa121c16d014a000c34c86110f0211546aa88b484271b1c5f98d9f0bc606560b58e1482df11542be415f86fe11543c040a5814a102a05ec213053102960b7816d032a007c224869f0cae0fac28d80a511a60c3c7808e8e814b1a5c3388359049a02b460b815f119239542da8db1014a23b41d78391017a238a0cdc315042905be0b688da812f) (q (ReplayFast.packedGroup 6 0x1c0a11ac235173d048e3568c5d0676048a211c24d06aa358a01ac035084510c612986c4884f11ac74443bd875230c20a2c371028a34c41188e8107550c06289850f0ba50b96228876285c73bc417542c589b205741d484948543286c6ce89ca84b700ac02180b304b60a843f588131b462fcc32682c50d221f8c1a684ac858b126459c42a581661faa150c81d04b7131401542518162135a0f8c393106106ae655814d0c76026c05382c102fe019c0d541cd8f02013445a415f84162f8a026cd4b108d00ae02180b3009a057c4f781cd11e200ac18b82a7139e033c1868b46805700ac41841cd809a28340afc04d008602cc0f881cd084e007c0af835f082a09441a683e884a31304424415f8376000c1528ed70caa192c0af41f1839a0c5446d41cd860223a20b2c22b1131031618b85c30ac205542b6807308c20fdc70184b108010136021804d018a15ca072c24b054234aa062c1f10b6a013402180c5195619bc072822b091a24ea062c0c503e2010c02680b30a4207340cb825a818b094469884ed1caa0d5c0f8804d00860b8c6558317037605340eb808b014605fc0d8805f058a1e140628165090d0b8e0ff84c904b708ac41b42519caa0b8c1ee41ff8456286a0f8c043049e0132072c35507ba162467d80b103e210c412d845f04a206140ff83bd01c9093e11589f4809b02cc02688f081fb117c05880f307110136059804301fa170c3468125009a0e1433788db05ca0d14238404d86aa0f742c48cfb0162096c22f8d1d009a04620ffc38907b903f6059804311b615ec07e845f03fe32ac18b8415049e0b9220ac64d0d8e10ea0ffc45f016607fc02180b30b020dcc3268bf30d8e33c420a424f86aa162467d80b108620e24336825b04a20ef470941ff86aa33ec0588389049e04640ff811481fb000c3bb8ed70c9a1b1c67880fc882b11f420a45818fce1324459457b80fe15ea171c0af06ae0f3c22f858919f610c41c4826f04a236bc2b682e3077a179a2bdcd3109da0d5c46d80030eee3b5c32686550d8e192c2bd8cab062e05340eb80a3086605fc0d8805100d612e42e482f911de131c472457b871a1d4a290c35507ba33ec058845f049e045467e8118884f033c37b40fd8f06212431188b68087023449f400b8086002a079c07301f903966a086fb0972109c1db8582811b0234079895901ca02cc45f89791afa218c210c34d084103ce07283db01e507262b6850881e702cc0e488bf12b203cc431897908430d8427b894b0cf2141c014864d061a318a0e4c08d01ca06ec792408d816622fc3cf8ca912b100a627b842080170d4c79a808d039200a400540e5927e200405980e5117e25640cb886281cb1a440c540b381ca02cc4ac4017802e003403380d5018114762908d50828f14740a381e3181e04422bbc21f16d62eaa072c0b301ca2632292c1f91cad0ece06183aa81cb02cc1d980e50a490e46226887e81cb27d42bd857704fe354c1c8818d01ca16021c8c3db072116062c98cf10d961b3c30184bf13c2112424d457b84fe27ba2bbc127110d149605989f501660bb43df449b880a356424d843c876702cc40e839303f7132426284cb13d627741c289ee83cb33a4406411f898a12fc41740b38166047c49f40b38af607ec08f80b30b0214944d584f319e2164c367860303ca1354435886f089210141d9843d10d20ec4230857683cb32144d281e5130114960868d5110e6148443544d58bee3394286813f09aa14922c0c11f0af60a9c279834d06be0dec790864d08921b1c678899c8af7047c059855d0af515f606a80d11a22054c20c85468af726ac27e890a83f7047c0fd83d9872620220fdc3d9023e26ac27e8cf10da6195c2bd887117d232140fd88fe8af71f6c5f487ee87b3047c4d5834d06be164c0cf8808871302c42c48f050685047e08f80b307120f642bd80e51e4915ee1c9880087b309fc00f4389823e02cc1ec83888aef01cc71443d984fe06341ed8f24871302cc08f838900fe218a1c4c11f07b20e222bac4c912d90e261c48800824b2efc0a4812519690f6608f83d88ae310b42dc43d987b204a440084c90aea25ba1eccf37069a2f9c30e864f06f2252c1878800878313f442b4131889a280a08fc1310166047c1ec8127114a0d341af82a707810f660c6812707b2130444b43d9869a0d7c2bb8cf0831b02c41aa85890319047e08f83d90adf0e4c41b43d9823e0f622b5c4730a8d0f661ec8836823f04c4059811f07261304414411f86aa02c42c4845f19f615ac68e81f1022a046419b86af01aa05a408f812500f639e459c456b86aa162467d81f1066e093c17743d9899613142648a070ad6287a098c0b302620f64093cc0d0c76029c04d812687b315c449d80b3026215c41ec885684ff09fc0a8856e87b30d7c18b8cf10b261b2c611861d089a2f9c1ec89248ae302cc09880f306be0a8c27e88a50783198c094831709e6314422683c1140d15be13f818300da06b2098c0b302620d5c19083930ade0e4c27e8836826304c40e6c85709fa2292098c0f302620e4c0e6856f8fe613043fb41cd8aa613f4415413182621fd4098893b06be164c0cf413186e604c41a28836826313f41b984c506be0a8c33181310c9a1b1c09481cd0aea286a0e6c1cd0b86366c2658a02833f13d473a85b9033e1812243c78f09fa) (ReplayFast.packedGroup 6 0x13dc33c850706c200a2026c033024622d427b8123009a000442b87911262247c500893b097e131c49a8925195601cc2b68461122a38a433c83b90a0e02f4224892a824700cc09188470246013401980010f0223b425f84c711b623c44718cab00e615b423083eb1c52100c1dc80bd11d2336476384491e06339a091c04d000213dc09188a50ee2227444384bf098e0d2c4508891195601cc2b6846110fa100433c83b90a0e02f42248896824713dc0268353024627ac50d87cf024a27fc01389ca824b27ac1508138824701341a984f7097e131c092813106c204e45038123137904e61b0800106a601cc2eb866700e615b4284853b062e32ac1dc80bd19b2309c10f4131800227bc4ee8cab0ada01cc28483b9017a12144f2412586a613dc3df87d706c21ed4091c679023f141c014811d8c9a10da060cc37073102f600a83a10049013602680bd018104562a68858818332a403f40bd9a96013404fcca90a9a2222026c09f00660132055c2b107d6396a04fc033116902266a5887480ff189c487407588a204e202cc17903bd014e1388e57066a0ae4138818f1cae014c02c8ca480e3105c0c0817d01b20dc403683a28067000403a807f06e2353c18b8071006501fe0a08151011101c600083711a9e0f6c03a807100fe0504044c1a30a6d01fe00083711a9e0c5c03a83db0b821a7403885bd044a06bc1c5817d074901c6038873880eb00041b88317036a06cc0a08151030208c41d1403385d600cc1048c290602179a024c9cb19d2286a00ec39513cd000603a801d057a096c000824d06aa33ec00f807d009101d603e801d000601d203ec393003a0d5415e825b049a33ec0e3401d803a007c0008393009101d6000804987ce1faa017c20b04aa334a013c679010d007600e80010fd61fd440e883706960d8427b88130cf2141c014864d0836358200ec4c903f6009c348801d09ee0d84498834b0bfe272a013c1fb09961324262801d032e227444883851141007626584c9098a000447688e3070a23c200ac25301a6102404f8088800b117462b4001857a096c0028015003a05bc00f81bd06aa09342e183710156036c06e800105ae09ac0138d890505009e639815d0d5a00ec0b484d9004d000606e80db00023624294400186aa09347868d630001007615e825b09060052000c355049a0dc40de80ab01b603741188519177e00047194015800a005415e825b06e2007406c8691022a13c408f807f088a094c34880d9005d007600f80f509e20e4c238807c802b0af412d800509d2170c1b881bd002a007406c814502c201245df81eb0746136426e80bd09220e9c16882d904aa176c6384049837a0dc42e180d9028a058422f811d0d2239a46e08ee71962030200ec005057a096c2e18371003a01240928230809313a41d4815d185612543568e3c803b0af412d837103c60af412d80050b86005400e8371175e04941d180590091007627483a902ba30ac03a4015857a096c00284e90b860dc40de801d01b21a440a2845f024607ac26c83a71e8a3bb41ce8de70536163c1128dd1068e00542798131089a12b440b8e75104d04c626284cb026227644478363033d00562cf801482470af412d8005003a0dc42e180d902460514734833109ae2e041d18c0f00b22eaa05dc46d0415007627485c306e200740ad8d3104c609941758e69176e052200ec4e90b860dc40c4801d177e05a41628536803b13a41b886ad1b8204ec05d833b0662379c72b8c01176e007472c84288313109c33e411d89d20b3c16d811d176e067424a416189d20ea40ae86ad02933a0c24a412389d20ea40ae841d0a26048c24a846d064d0516213818682770eac118846f02920b8a091c3a902ba398c743411f8432183c03f8f310b8d01fe1c985070d2a1b1c03f847c822b007c0f840ab849a0eaa03fc4f10a0e1a7c32b86950d8e0794156813b05d22052002c005003e2ce203ec5070d2a1a7c363865708fa07941a5856f0836085203ac3710d5a078a032cc3d195d00d62458baa800b001403f82bd04b603642418371006a019403a85e10c1e0cec19881891922105a03ac07500f605847798e4480eb117c055811480cb0af412d8005006a01bc0c38b38806b0af412d800501b2117c08b400988a21ed2002c2bd04b600140a28b38800b0af412d848306e200142b185e50b3e177c26b8dd6800b0af412d8483000a00d407a82bd04b6019403a85db0012047c25f84c50b96204203ac2dd024632046678dd480cb0b74613800d0d5a313c2ac8064806b0dc403e8e8b1cba3aec22d81690a6e134426d8034800b0af412d850503d20dc40b4867d0b6a10c40f98c27189e332c1f9850f000a01f422d8074800b0af412d83710a0a05a40f481f3199600245fc828f0cfa120c0de83a1000a0b5c79e875d05662d9a002c2bd19022edc6ef83c705c212c411e8005162908f611e8241171510c62b485630b3e09546eb43ab86e239a40f1412386e22fe40f185051cd20cc4091418980662c420c3c0d906e239440c4818707560a4c218426586ae036c06e82650a49135e19d833109ad144e19d83311bb9135e2938de0800b2c945938005163d12c65c18b7d1be62d22256c80f061a205a23ec7f119d21fda0f2c1e5103d05be1b881bd049a36541aa816f0a3d0e8e1d18218817b165c05e447188a2))) (q (ReplayFast.packedGroup 6 0x13d40b0803f060e003c2b3818f8a6a218a0b0c03f0a6a00cc059851710de05844cc4189927627d401f8181031200cc0c7801506ba0c1c3bf8a12831f02cc28b89a68303005401f85350302063c67486cb0d9e180c0cc88571256164c224819d89e2126a0ccc18f19d21b2c2f4803f0a6a060413b80b3056e0d941a78da702b606dc443418f927600fc0c08015031227d42a98a12831314d44524181830205e40c48ce90da6195c00d89588313005401f800f016506064bc8179802a02f601f800f86e208bc20b80d9017a01c426c84d1030205f4087854b001e0e8a0a0c07307050056244803f002a02cc0bc845f031e06244fa89ef028226d20c4cf370312287c45089cf126a06dc1f7418f9a9e354419a857c8313062409c84fd12290626452893b13a606dc15183071e5e097c33184c3011634b40948e968283247c0a0888682f30054059848912f2252c4318959060e052409c897282df11ac2504141836e14e200ac22f082e005426c818102fa0f9201fc18f028205e401f818908a2197c0b7418f807e286a0c4c9531a9a246a0bcc14102f200fc50d829f01ea11444e58369034d05060bc87cf007f05e40c78189028212fc07a803f1aa2353c1968dd309a6030c37484f5191217242f786d10c960e343cf85a70f9505060bc829f028105460a887b4831f27d40c481790066090c25f80f51aa2353c14f80c306b61f5c47e837b0ca618441f081031276024c509418982f200fc27681411aa2060c6a7829f1d4e0cb40ea84331d6e015c11b417982f227ac0bc803f021a2d020bcc03f017a02cc244810d06923cdc0bc8189126623e44978929122633c42e585a7056e0c1c0a886cd04f60bf20c4c10d142a02f4059818913960a8c1a48151143506261a48971128e0ab40a84179807e04340bc84bf126905e601f80bd0166043425f8179139e0c1c16a8345143d05e605e810d12e502f6117841701b2134426d818102fa0b0417981d10049012624387bc807f02f401f8179009200fc3e741799a9624c20b7c2ed11f104961b1816e817b227401fc049017a00fc0928e910c3a1a5c1c687be824b00cc3d18d4b120100fe05e8049007e049409dc13706220e6a092c36309ea05bc1b184f500661e1c156815d1e4100fe0198125027618743278697071a00fa0b7c45105663c820aec36309ea17a41a681b70cc60dec23c864d0d061b1c2b8412d86c617a41a681b70d2a1a5c34f86c70c3a195c17c81cb0a2a396c178812c827700cc3d48d4b1219049674887a91a7e243205ec0bd009222940ae8856817b0a7c0248140814f1a7c32b8268812b12fc4504049812a029c05e81b70166012409d89ed024a254a09dc0b302760524183816e8293353c19a81831aa20e6c0948d33029206b209dc1b712e224cc4e682a31522097a024c0b3036e01244f689530276246a024c1b70092285c4e4892f07de25b2024c049027205be48984fd128d04e66748beb003501264b8893306e619343638048817b02540538861113e214c27e8882814f0254019829f00e2105c06c84f302d6029c05e8139022e043c222808b0a0e309407d413992fa268c4cf899706d2172c2248f18814f21b444f88791136029615b830918f1025604a80a501663a4430e864f0c361b1c1a880a702de256448f813913e905be6a7835b03063544059801b06f20a5418284f51a4e172425b81b3029301b42a340a781663a4430e84bf0c9e0d444f78291070d029604a8887114a0f044314095814a105c0be8181053e13cc06c80710066029c04a8149097e058423d8e9082c300cc2428908829312fc5078999138604dc35440a5882e05f40c0829f09e603640388033014e052425f888510f6029444a415d8ee23534431415b8546054618384f8828b112450940e5806626aa04ac4bf01ca17a427a8095006605440db814502b6247428e88f682b71ba427a81b70cf6186c31286c70bde16e42e484f50bd23d5c6ba8465191105164d68919028a254204ac03302a206dc14f89e3123a025433d84050c361884341867308ee1a3a0a8c0b3053e2622072c4bf0066279c4f88921131e35446a7829f0cf626dc061835b12b6186c31b80e4829b214428e8854829302cc14f84bf10dd051626f85aa828312fc07a4125824a16aa09cc1b7027202ca09dc9e90a7226ba09cccf10d96137c4da41259236137c4d74123881e221205ec071082e03640c0817d014f0a4c2d04033857a00cc05980a7000200ac25f83db11d902ae4fa8d9d1369029e15e8033005600041ed812480a7048c4d7404d8d3e195c21b403380020f6c0198001009a0d5c0a68317014e06ec02981ae814f00cc05380bd027202ac1c6878081571a7c32b80ab0f0104e601980a7116902f601988db014f0004026814d06ae02f431d809b014e0c5c0da806703f23a1205ec0bd01ea049625f82a08247367425f89ec817b00040268125024602f43da4123862e32ac0a68357027102f609280bd02460d2c27b87d70cf20a22092c04d017a048c000814d033219345f98be502d61522091c7bf00ea0dbc1b389b6817b048c07a89151b3a02f2091c001009a0534655831702460d5c09281399a6213b472b81d7066a0cec051843302fe39140d84125824a04c4291892a8263084c34a412585a61e4c4968f150aa1048e03f878a817b24cc25f89368053) (q (ReplayFast.packedGroup 6 0x27920ccc44501d60f2c30d81a6803b007423f89e68327009c4434161915a0cfc46b406586da124a005c0270016019448f845f001234f40b0818f828211344ee41618a0e1a5c30e816080cb00cc0138867001605041c8806482cb009c02e40f988161a7c32b801b1155014e629852d12d501364ae822b13f500fe0b2885e804f104c013403988162312013c03f00a6009c07c804d1256102c1a680090d3e195c01c404d89ee12144fc84f7009a021a07cc033121613dc01984851335009e01f8053006608e4013889080a700240198053119222d427980f9089a238a07cc5070d2e1a7c32b80f8825b113446f40f98c3a3c1c5f381b71abe052447540e59152357c4624053801213cc0198053107900fe005803f01ca03e40a0812d04561082096c979023e123449340f981ca00fc452822b10c502ee22f800900e60e741cb8ed10cc604a40c980bb1cf10396004803f025a13cc00580e5069a06dc042814111ea03e422688bd115e0fbc46740f9801203e4628412d806622a402184fd119503960048839107613f4424403f80160394096814109ee117c01f861d0d2e141c30d8bf30c9e1b1c019844d0a5a265400d89be8263141c261849f1a5a10bc341412d8826002c01980e5047204c445088a510e221f400d83070c9a030606085fa804f13dc0198027010e1a7c32b812c804f13dc439802710c904c62618890825b006c134884c81cb117c004803309e6039401f861d0c9e1a5c2838141089a230c00d88ce81cb0024019883d09e60504029c843089a20fc1428506801700cc005805d01ca220c48d805313c211fc0c74053923600cc22f805312a6047c4eb807318a618a430e819e823f0dac067844d0df9014e22f898709ee014c4f4811f13ae01cc089808b01f6186c30e8bf30d8e1a5c283852d13d9047e4f684f7089a04c428340e58016017408f80e48243102c4c2411f806613dc4c68e910c3618745f986c70d2e141c29689f481cb002c443405d8012236a005c05d0242002c0c48931069a1afa014c3150085002e090800b023e03944e5834d003600a4326411f943603961b08137055a198a005c1210066268425f836109ee0644072811f0bd20d341b084f703721a5434b812d17e607bc30e8be5001607820c0c69f0cae1b5209dc0a70815016618380588243215c0c0813b17e6048209dc18106c213dc0f0813b0a0e10d409086c71a5e229209dc0a7030101361b0804c80bb04ec0bc81670012066445988e711de0d8c02e419982ce00240cc88b4827705741a4845f001205e447a813b11660ab41b1865d06f6113432788e10c3a069e039819f89563cd20aec0090066231c454883d06960ab4465815d0cb9059e004816683333a4430e864f04d1063e6af8f1d13c204dc4c241898066242a0c0c03310e105e6004884682cf00cc4644161895e3cd20a8cc53008504e607581218c9a09a2075cbf30d8e14b2052c61d1d2223b2044c1fd040d0196427845f07be3d0201fc4af1e0d00e613483111646085445b400f82ce06fc0904009807e002400780f50a0a060c64a855500ca00e422885c902123c641b48089121d00e601c800f0e0e00e401f8009001e03d42828183192a172423584b50762019427a8d510186353c14f835b0bde1b3c30184430b2610fc3ce4065801e00e400480f5007e0f842aa806509e6058442c4065801e002407a803f0aaa06046a588a4807300fc004800f01ea00860c181bd09d211ac28280eb0afe101c34d400982a200e4010800902f200fc0e9832f1a220cb40a78d3b00ca05ac09c80a5121d04e609c891482f300cc22889010212172c47f4151804200e422884f10cbe02fe10185068073008401f800903a60cbc688832d029e34ec007803300721e1c3c58065017e1e2201cc02102f200e400440dd856e0c1c63c40658666078a01cc03f001e074c1968d3b00661e9c3df806502de00e426c80dd02d202fe15b83070b29019669d856d03a60cc4196849902a210ac64780bf00ca0f5a0a8c1d306620d1c19681e302a239a43c240399a76074c196846302de13645fc80bf00723d020b7c14f09d6321c24785bf0a5d00860bc84f1001e00cc0c4890d02de2484283869f0042245a0c4c009007e05e40c0800f03a60d1c27883e113ea0ac41168c508303003c3eb4179807e14f4004416f8f261154496416180661e4c496890d02a70f0c2834009801211440048153006624ec48580ff123d054e0048451001200cc0a9816109e23524443813910f905862788d491149054e2788d4910e10026004800f0f2105363df81390f6905261a785e906c60ba43608214817b0ab41744009801e1efc019800f0fae08e405e800f00661e9c09c800881bb11343d640bd8f7e13c4283869f0cae1a5c30e86950d8e17a41b182e9042a02f40db8f1d1e6a096419582bf0f4d02f6674876a80f305a40f184d901ba036c0a983e5035a39e40088078802b354406a80d102a6060c208816e801f003c48a8015001e05244da80bd09fa252a0a4c9d3001f00540c08189001e247c0a684f502c20c1c0a48934829b00fc29a88550a2e05340c7400f802a06040c484f502c20da401f800f036e06640bc895909be1b2c2f785c9177627ba0ccc1b706d213d4183814907de3cbc3bf812d0116259c28380d900e2171a007c03f0a6a221c00a81810312) (ReplayFast.packedGroup 6 0x10c06688ca82233cdc01f800b012603e427981110a0d0476250856b1aa10446226840b13f10346279803f0016141c22281170232034404580a9047e3b9479740fd822e046406880d5015208fc29940f9869a1a7c32b838681e703ac28386950d8e10ec45f40eb889204b2014c0291335039e0c181ac819b130446240cb8872033406586830c0212a42d8846881cb10fc13a8200807f002c01f825d015a14c408c810f088a030c07280e70dfa0dac1b3894281cf0394005803f09aa236a072c00b007e13540568c3904ba04642308445021e030c76f80df91c6131c47640998892102c37e8697018619c404c8112818b309c5d5409d86920a9c692403f8016031401f80730136104c230856d0392046402b80b1015202740fa80e702fa06b40a180b7875e107c288403f818a002c06f80b7108e229401f865b10c502de00580df018a024c05b80eb01ca222442d887f0b4e130c09140e5818a002c04980b7114a039443140eb90be226444080e599e20a9c188823a81bf16241a180a701fa02c422f8cc7189a037c0aa8f1e818b0314039856d0392309c16e40c5914a002c27980d3018a225c05b888708920d8c1888716818b002c06288710016034c1268355062e158410b8887112221f444e830d1e91031612680c481a716241a180a701623332062c871112e0d5467d40bb8ada0e82008c66f01890036006801080cf0d24033403b9af600ea055c45f0711029e2ae83de814b02a4211407d832201f204fc2bd04b500ae15e802a811b0af4046409783220e4a04ac34d0bad004600884188127139c0594091866230fa02cc4551a8d007604a889c8017016448f800b0122016400488db0f7e13dc22a85070d32184404982af1d69002e02c801d0016027c01d89eb01220164019898d012e131c4ee409f80b2002446d80ab13dd026e2b6853a812f01cc230856d0a7608342248f408123016400e89e480730d3c0fe803880b3024400e892b0816024404d80590066320c0c0803319521e1a02cc059012e01cc01984610ada38a420183b9076e08346278220812f025c04f809b012224940198c8309ee114c0c08506812f01640198c830136024400e809700e611842b68403041a034c7a6823516d9025e048801d001600cc04b8903098e241a02cc091126a024404d81890066320c27b80591229027e048801d1255026e00488b50123024404d834b08920ab47a6409b81220024019813b1191025e0a7846b02de329a048c01d001223a403f8a128077053c6c98ca70076026c37a817f0821021e04387a680cf0d747a1405d889223a200ec05d00120074048405d80ba00cc64180a506c2242c033864d070d019e5f9806700ba002470888b480cf017400e879080bb01742a28066810f01643da406780ba019c03fc2ad06c20d2c72d8f4d01d61932033c01d0fad017600e809f08a200cc00488c909e6029c283403986120b2a00ec00b003a00241908331079a04fc75680af08be00e404b88db049e256200ec00b06420cc41e6813f1d5a02bc6bd84ed001200741b0805d0186025c37e844501e604640338d1b01cd0176362802500ce043a00ec009116a0024005832106620f3409f8ead015e117c01c80c3012e13cc00e40398d8a1394088401d91ea111c45f400b801200e4043805d02c202ec23a84f3036e002c0618191006600742f4836f1aca33dc37e862917e618bc31883cb0c3a1a5436883c5024234bc79f842d0256133c24e85b10bf21a14266405d81ca00e4043807f00b90396005803900ba02ec06189f506de063c37e40bb80ba00e4043800b018627d40198d650c521874181898c80bb00e402e4087910e00e6043811d017613dc00580c306c207845f9864d18c632a401c803306221e1a043c0bb023a13dc00580c306c207845f9864d010d02ee00481cd0073047400580bb0071034e2248904810f0d3404340bb89ee030c1b081e117e6193463180bb0622062205dc361069a13dc06181e117e61934043c2ad06f500e608e8087001200e405d80f9116102ee004803904d2193c30e8d5f11d100e601980e5184a00e2043c11d01a6021c052c0091169021e05d8009014a13cc0a088e302a619543258086814b0294327815380360dcc45c40bb80860a8c1af834d001200cc2798c51089a057405d88c281a704740058009006613cc06988a902a6193c32a861d0c962f9c7838e910a0e04a404588b3089a05644574153801222dc01988a9069a054a069c0d701a6059c00482690c9e1874783808b17ce04a422f8033014a13a4364820d07520094237831107a2178424841658692086a08ec00b02f213dc061836103c22fcc3268033023a212c42c834902a70c4410a411d89ee0d840f08bf30239045622a8152813f00243c0400b8012002c08a809f02ca01fe3df8d4b00fd04e630d861d01d63ca204fc76d013e210208ac009001604541a68139032632a43c84193916e1dd42288edb0cb904e608a8193001600cc27b8199033e04e40a4419f99521f5a0cccca90f4d05260db85070d2e1a7c30e865717ce05247834193822a352c004800b0f010456004800b03261da408a88388327002c0c9854500161dc20c9c0090ece173c4244165915a352c3bd411f93ca0c544ac402792b2047c4ee400b82ca009c005801d0326002469e891f0332141c34b861d1abe)))) (q (q (ReplayFast.packedGroup 6 0x4c00f8837000a02cc005800f07ba13c44fa835f069200d43eb84a30556193c30e84c3114a281c790866301f6111422c403586920f7415e80350946193c30e8132806b12fc3e8401f800a02cc00980350022007c3f2882b0eca026408a403580220014059800b07ba13c41f085070d2e18743eb88a506a2011a009c00500262fa40048836802700140598011003e03d427883e10a0e1a7c32b89f50692128c3eb4005800a22fc058800f013e00144648035002613d400288db0087164c18f4035800a00d4058401391ea001605e8013008613dc02680b70026218c0588013009a062c008802712e60014277404d8026013405840bd92f2004e11580b106d613dc007809f13ea20dc00989aa800b02bc22e800480270d241898012816302c445f80bd05da02c447a40bd81621e0205bc13919dd02d65f48096816302c42a6897906d601d2058c31b0fad02ae25d800a80bb0174404401b8a0e1a7c32b801b1025021e043878081472fa40054069811602d405183b302050016002840900d1007e00f8003001502a604789ca80d339ec1ce82f500d20fec0fb409d8016352c3fa409b90fa18244e2409989e213d441940398c7a00e424082c8812b15b422d8383073a0bd41fc80510866315c3788e9681270e746a285bb02be0982046c4eb1d850216228870680e70d24692406d869239fa02fc07d1319017643881971191014e190832d079a02bc0a34027898a003c0008809004e003c1ea87ea805703642ad4027801e12640158027082d00ae0078837005600fe007881c805700ac01f84fd009b003c400403f801e1fd2015c00f0022117c24c80b10b1234746b88169004f05ac0134029868a0272008c00f003e025c4188011001e025c1ea4013819e3b62008c02b001e00041ec8011082e05ac0144011802600440154035801e1faa015c00f005500460078001006a0f64026800f012e207400f8097106213c4008803f012e15bc0a487f48023025c3ec87e5002202f2026c00f012e147c2c7881d012e00fc04b8e39106d00d6007801f012e0a9441884f1103a200401a8507007f112441440358d3e195c04e402b812e1faa009c00f012e007c418800f012e0a940158801002620da015c00f003e025c2fb80ad19ca13440cd80c3105220042d388368053003c04b801f004f204c41b881d01ba20c2009c7f5102620741a5815a802311243f0400f8016009c069800f00220fd40058029005602c4009402b8052003e0398011001e118404d89f513ca0e3c1b780988053002c01380d3001e13dc01f80110796141c34b861d0d2a158400580270d8e2fcc12689f5131a30fc2f18d9f1e7e0cb46f18c3702d604a410b811a804f00d4015800b004e11740144035801600ac22f80848057004408f800e804f003c0088026805300ac0554011801600a4069800b00520934008803500e6026c02f803500e6003c01f8361012a0c1427b804d0a0e0c44224899a809b1a5434b8bf30c3a2f945f3816b02520fda01ac00f00ba11241d640298022003c0058029006a1114026802b80e602c42c4856d0392044c2d6805717861264015855c809b003c00880290156002a01ac03f09ee002c28386950d2e1a7c5f9861d0cae2f945f38c6302d604a418283f7015500a6014844500da00d40398092806b0134014c03f09ee141c34a869717e618745f38151026e07fc4b74011801600d4008866f0ab900460148035001e0174222806d002201cc2b680c503910046008805d007e0d3404683111ac219341098144805300d424c800b00561574007803500a601cc014844500da024e2b681c080a700a424c802b007e0d3404683111ac2014c3264035801e017422280350016021627480b10b12157462684e11a2900d6007805d088a01b404280730ada00d40e44085807e15840428311011b11242268990810b0d841a684f7036e35840ef8ed90c9a1954325844902622832036c361007e0d3427b83051db20a74797405d89ee00fc28386950d2e1a7c5f9861d0cae2f945f384a518c5013622684490099014e5f986c70892014a014c4f7007e141c34a86970d3e2fcc30e865717ca2f9c631816b02520c141fb8561062200a2009c07308ba0e741da8005084a0e5c2dd810a801f002c00784e701a6236c005800f09ce004c039809b0ada11841c7805c80bf0d546ca8e4880bb13cc02e88f511d2141c71c86970b1e19c42d685791a2d004e00584e709e603ac283869f0cae037c2b0803f0016139c2ab88f4801f003c00582bd0126023401f88db069a021420a83e8801f002c2ae80cd11b6002c0078073013615b4230811901fa02a405b400f8016024c01f800f00be01b408e83cb01e63ccc1a880f909e606dc2f480d10d961b3436786d30c66180c073840501f2130c072895513623d5c10882b7061210f432483d304f2091a007c013001603e401f81c3001e035207cc6e912b60d944db40d5879603cc79984f301aa0342079c9d50986278a06ac6cf0c061b2c06a80e7929e27642c9819c81ab101436786030d9619c407284c301863d5c087843d01160f24347400f8942353c6a88505002a039c26984e108e60cb419b80d5001e07d475740d189e616e42f78f5719e2172c4a140cd807e3cdc079807301a213cc06680f900ba141a068c03f0016024c07c80d081e7044427980f2819b) (q (ReplayFast.packedGroup 6 0xc0de83711ba236542418225183e0a6c02a80db00220024006808b1e0e02146a3400d849a0d540f3802d04d50026008800d0012002c00080650026114408485cb10f9004e00580090002003c3b84011801a002c00180050066120c000800f00ca13c416680be801b00240058003000a00cc2418001001e019427889f50e1e00aa001c00d001600cc000800f0006019400888db0f0200fc22b845511c623a401887608023002c0008065001e36744da8ca90f6900360058001001e02043eb400b801a0014008800b0a2e009c4d2401180160034007800900ba0044005805e80230034005800f10110036008800d0016004c316898c8027002c3d34011801626aa006c00b001221c2005c01d0016001400684cb19de1874327801b003e004450384f50272145c47140118026004200fc027143e1bcc4f7401b8992003c0028b39143613d409c851711d90036008845f004e0d440db800f000a20dc41884f5003e11d40118f3f025204d40958e7b001a20940c3844d0fd6006c2834023801e20dc27a80050272145c3f5401f801e00140088027106220dc27a8009105a014c2638139104a1fac0378186803b002c008800f00121f8c26284c90996228444e8891002713a4736845d0125002e0058013003a007c01183dd013a19946774023803e126426284c3167220941ce83830ada116c1fc8051013a2f0c6fb401f8ec6131426484cb19de03d43e787c70c3e39b431f85b700961ed200ec0130016002400287e3098a132426580f5113a22441ce8e6d0b7e16ec22d82251a8a00bc13040138026002c00e809710520fb43b1401d812e008a009c00b00261f5c00f88368017007401a80370086002c0018065098613c4092800b168600c44ee404380ca130c25f800b00061f3c01887c6806f007401a80b107da279404280fe806b00d403284c3097e002c0018a1b0062281a01ac01d06a20194278802b8012284c3eb8059008d007603284c300560074005800300122244018c39d070615b422d806b0d622f0c1fc402b80ca004c00488970ee2088c34a86970d8e1874674809a803b002c00180090039008e00487e280371a543638bf30bd20dbc6b28d9f1a5e35bc0f780ca80272294004c009012e00c4002802b0046002403e88c9001201f4011801b190a00d400982c3130100c601a80130012025c0028441004601f401885cf121500d6011800900fa26aa018c009004601f43d34023802600dc27a80090de619343638d270b92001404b8031006a00ac01184c501ea11ac2828c9500b608740fb83bc806f002404b8037004500c600480970996008c018809511c5008e0048097000a010c015804901ea004c22080230de61bfc26584c90ca618441b8807d126227fc158845108b601a40444049898a0022021c031073e002201ac0db1d0100c6009834900120c4c04b800509ee0d846b08ed90c9a030c7408031008602bc22f8113006a17ec02781f7079e0cb4048404380620014004809700260d241898d610c9a05cc07a8035012a030201ac009012e00dc018c00909ee004c1a484c90151006e05a80088027002404b8013012a099a009c5af0013004c00088090026002407482e5006a00c427a8013003500d6009881c806320dc009c009002600c40518035000a002c0228065007e1154474403f86c63c642e588d2806b002c5f480050016011403288d711ba1864111403180260014005804511e9004e05180090a9a06e4032807508a2031c1c6832506ce077434a8013080a271a009c67509e21a0c253856480130014004800f0026004401587ea802700240078011002600c4002844100fe1fd2018c03f0011004e004800f106d00263b18005001601143c087d7000a002c0328009049a0d640018d9d002602ac0468d890f420c5c2e18561068214ac7018335057638ac19e401380ca1f5c6ce84bf0f610026002800b008a01943df834909e20af404340058132002400280b3002600c401a86f30c9e187467788628027026404b8191000a00c401a80430026117c0268031006a010c0098099012e0014190832d009206440048575180a058c177806f80de02ea04cc00900922004032c00b001e0f72024c031004e00d40098043800a02cc22880fe806b00244ac4031801225e2009c79f0013004c1768009002613d400280b30062010c67886cb0c3a33bc44340318012025c0c88005006200d40048013000a02cc67886d30cae1bcc3df40318012025c0c88013000a02cc024802706420f34602832d099233c436986570de627a479e82ef006202ea024c4c507ba13240244053818a1f8a004c01305da001405980130012014c05b809f017a033404c825100ca2092066c0b70ec502f605b80bd002600140598cf1097a1b2a062ce91105902f600487e2816f00140598013001e02c6005814d07b9014e1b682bd00a61d6c3ee859319e2004461186cb00ca111430e88171e7e03ec094844b07f9027e008876280a7003c3df400980260bb4004404d852e014a004c013000a0134004800f00222fa440e809989fa1fd2004c3dd00110136013804d01461d8a026c04d00250026004875509fa1d6a026c7bf09821f2a00fc4c507ba352c49d401380260014059804d003e004c04b80378322025401b404d93ea0dfc327861d19de229201ac29708be014a00fc0230027) (ReplayFast.packedGroup 5 0x7aa02ac0550882015a02ac0610566003c005803700220d8c0b280490ca603bc308800f0016041408380c30116015402bc0c9008101561b881910882162401b8c1704de04bc0f182df1691014e007800b03fa095c159831300a618d4329820480a701840c88249048a157c10783190aed01462f48010809f18546ae8072809b1404047404b865a3882024c34d0389011e1ae84e2808b0d8c1ff400180023872021c0010f6501060008976807f000450840378002228a01ac00112fd00ce00089b2806300044e8402d80022862015c0011439008e00088348037140c1b0830f02e20b0c62a831d1cdd005e0008023005a26a450e88a31442284450c8137002e006c4794017800226a42ae8939002e00ac05382ad03fa2d544e881a90b961502016c001004626a44518a210002287450c84670bd206dc27d81ec805700044d4855d014e153c49c40238002008c4d48a1d144228442ae814108be24e450280a70a9e0ab40fe8b6d13a20f8c2e58bb90bba2ef200fc2ad09f1006e00089a9003e006a011c001081a008c4d48a21003e274415b800113a22874015853f12ed00ae1b880d9045e01c42738177021e136426882530a95008e00089a911e628840008a1d0622006e33589d08013002407a801b005a35446a7829f1d4e0cb43c2803109da075421980230b9200aa018c01b001203d4016829f004a00045088a211d5225da016c01b005900be00088f2805b0004468801f004a36143268bf31c2223ca012c0011271006e00480f5003609342868be906b200942e880050466305c13680a10bb6000400480f502fe185c30681b308c60efc146898b005a0acc5bd402d800201044ed4025801203d45f48359004a00b409f81a50352001437d81d502f6384c01180f0805b14341ac837d039e1af437d4025801203d400d850d06b2185c01280a105ce073c37d81a3000a305c2d480f6804b05fc012860d097206cc1dd83be8037000400d85c9000a255c015c00112ee288470e8bfe8037002407a808301c6000400480f501061434076817f09721bec6a0835906fa006c02881b3060a00144ab8003003b000400e402780022812011c18500ae12e200fc0011d45007600988f28037052c09f8100802700044d489d102da01b2004c00d000226a400080090022000c1a487d513a20c1c17f88f3008a24e415884f880230004510400f8002076a006c00107e1002e00089a8801300044bb8001000a000c1558a21001224e412580c90b36172c4e84009800213ec2f48be91872284450c846706160a2c2028677065219fa002c0010fa9000e4f98001800a002c019800106aa0934007806509e2))) (q (q (ReplayFast.packedGroup 4 0xb400884ff0b2609fc015850b1d661014367803f0c7206341438024800f006c0188003005e009c002800d001600cc0158505006a0dc46d28003000a001c0298024800f00140018007003200fa01ac01100060014006800b069200c4187835d00820aac1ba864d0c6e000413940338022172c1598174804f006c01780110062000c1878027005613ec2e58e9f063a0112013c0310006009c2e4803302ae145c005802980520102019c4ff0a0a00c4001830f06ba00dc1a685eb1cea00b42c7859308d601042598c27058d009e27f835d1a4e1b4c32b8339006e055c28d800a8037076400d80270066010c1f5800f027a00d2013c003001a002c1a4804c80370644001803102e200441618503003636747078347069a0d241a58077041e00ac2c780370016009413e85b51caa02b40208227182e0a640528563045216a468c80d7004e01ec01e404986e201e200cc0610566081432986111b59001e03082b3001e002c0c880e90b1201540038037025e00640208371049a2c6c5a48e45092d006603082b3001e002c1af807300920c8c329808b005a18446f58105089e009a003c0550b120184159800f00160c4c0c880e90882376405c84ed008204a403986530ca218440038063020a0684013844502d637ac2128d1d192e006431580e10096) (ReplayFast.packedGroup 3 0x2fcc10986451aca0a040204019853e00a200ac00b069200c41868015005e13540868025003e00aa00ac03100160adc1a4830d0cd600ac01d802d005214c401282ad03fa019c01c864e801b000c018830d00220c5c00a8041054e00340938019005d003602080110062000c1ae8037069a00341bb802f0c9a140c17b8e74802b0c5c0018031061a005401784ff003200dc1a683810a86077c2fd802b0b92065200ccd7d0356337c01582b51d71005609384e700e203641d58117021e0cec198825308be397a006c0030082004400680150056164c0188eb30d9e18e4020835d00020c341538dbd0be500360db80410062)) (q (ReplayFast.packedGroup 2 0xb470f803f004200ac32c816b0091000600280070046010400082a900620d94007800b06120adc074800300120d2401b8323008e013c016864d0c820bec0b5801d0b923ac401585cb0021001602880110062000c1ae8005000e008c186800d00160d2415b8015002e00dc0db8019005e140c6318e750c9a) (ReplayFast.packedGroup 1 0x7004600140008031001200bc007800b0612000c15980128013003c00580e900220da4001800905660d2402380370c9a193c19186410c3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22327 : (runProg 6 (evenMask 217) (s22327,get4 s22327 0) p22327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h46 h62 h80 h88 h91 h103 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have good : Claims4 f s22327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4977 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z927,(R (R Z5777 u62 62) u126 126),Z927,Z927⟩,(R Z1869 u108 108),Z3327⟩,⟨⟨(R u1 Z195 1),(R Z5139 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1164,Z6272,Z1164,Z1164⟩,(R u44 Z2152 44),Z3699⟩,⟨⟨(R Z375 u16 16),(R Z5432 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1384,Z6620,Z1384,Z1384⟩,(R u45 (R u39 Z2397 39) 45),(R Z4326 u96 96)⟩,⟨⟨Z543,(R (R (R Z5596 u62 62) u91 91) u126 126),Z543,Z543⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u120 Z2764 120),(R (R Z4782 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5012,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z992 20),(R (R (R (R Z5868 u62 62) u112 112) u126 126) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,Z1971,Z3455⟩,⟨⟨Z281,(R (R Z5181 u62 62) u126 126),Z281,Z281⟩,⟨(R u20 Z1202 20),(R (R Z6328 u16 16) u80 80),(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u44 Z2197 44),Z3765⟩,⟨⟨(R u65 Z441 65),(R (R Z5463 u96 96) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1473 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2527 49),(R Z4527 u96 96)⟩,⟨⟨(R Z586 u16 16),(R (R Z5636 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1751,(R (R Z7466 u16 16) u80 80),Z1751,Z1751⟩,(R u120 Z2872 120),(R Z4826 u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5062 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1008 20),Z6052,(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u39 Z2001 39),Z3572⟩,⟨⟨Z298,(R Z5234 u127 127),Z298,Z298⟩,⟨Z1321,Z6440,Z1321,Z1321⟩,(R u44 Z2246 44),Z3866⟩,⟨⟨Z488,(R Z5520 u127 127),Z488,Z488⟩,⟨(R u93 Z1497 93),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2579 49),(R (R Z4688 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5673 u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1815,Z7533,Z1815,Z1815⟩,(R u124 Z2987 124),(R (R Z4858 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5108,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1114,Z6156,Z1114,Z1114⟩,(R u120 Z2075 120),Z3637⟩,⟨⟨(R Z349 u103 103),Z5270,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1351,Z6536,Z1351,Z1351⟩,(R u109 Z2322 109),(R Z4079 u96 96)⟩,⟨⟨Z507,(R (R Z5549 u62 62) u126 126),Z507,Z507⟩,⟨(R u29 Z1556 29),(R (R Z7298 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2649 u56 56) u60 60),Z4744⟩,⟨⟨(R Z748 u16 16),(R Z5718 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1834,(R u128 (R u124 Z3091 124) 128),Z4912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4989 u62 62) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z932 u84 84),(R (R Z5800 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u109 Z1906 109),Z3359⟩,⟨⟨Z244,(R (R Z5147 u96 96) u127 127),Z244,Z244⟩,⟨Z1171,(R (R Z6296 u16 16) u80 80),Z1171,Z1171⟩,Z2179,Z3729⟩,⟨⟨Z380,Z5437,Z380,Z380⟩,⟨(R u20 Z1415 20),Z6664,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u49 Z2495 49),(R Z4379 u96 96)⟩,⟨⟨Z556,(R Z5602 u96 96),Z556,Z556⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7436 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 Z2776 120),(R Z4801 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5027 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z996 20),Z5980,(R u20 Z996 20),(R u20 Z996 20)⟩,Z1975,Z3462⟩,⟨⟨Z285,Z5209,Z285,Z285⟩,⟨(R u20 Z1207 20),(R Z6356 u88 88),(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2205,Z3794⟩,⟨⟨Z459,Z5474,Z459,Z459⟩,⟨(R u29 Z1480 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u113 Z2551 113),(R (R (R Z4548 u62 62) u96 96) u126 126)⟩,⟨⟨Z605,(R (R (R Z5645 u62 62) u112 112) u126 126),Z605,Z605⟩,⟨Z1756,(R (R Z7486 u16 16) u80 80),Z1756,Z1756⟩,(R u128 (R u120 Z2880 120) 128),(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5072 u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1015 20),Z6080,(R u20 Z1015 20),(R u20 Z1015 20)⟩,(R u39 Z2032 39),Z3596⟩,⟨⟨(R u39 Z310 39),(R (R Z5245 u62 62) u126 126),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1328,(R Z6460 u88 88),Z1328,Z1328⟩,(R u44 Z2255 44),Z3881⟩,⟨⟨Z495,(R Z5526 u91 91),Z495,Z495⟩,⟨(R u29 Z1501 29),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2602 113),(R (R (R Z4704 u62 62) u112 112) u126 126)⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5687 u91 91),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u44 Z1820 44),Z7580,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2999,Z4869⟩⟩,⟨⟨⟨Z174,Z5117,Z174,Z174⟩,⟨Z1140,Z6192,Z1140,Z1140⟩,Z2107,Z3644⟩,⟨⟨Z353,(R (R Z5283 u62 62) u126 126),Z353,Z353⟩,⟨Z1356,Z6556,Z1356,Z1356⟩,(R u109 Z2360 109),(R (R Z4182 u62 62) u126 126)⟩,⟨⟨Z511,(R (R Z5557 u62 62) u126 126),Z511,Z511⟩,⟨(R u29 Z1566 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u124 (R u120 Z2665 120) 124),Z4753⟩,⟨⟨(R Z774 u80 80),(R Z5732 u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1847,(R u45 (R u29 Z3121 29) 45),(R Z4926 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4995 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z941 20),(R (R (R Z5809 u62 62) u112 112) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,Z1937,Z3395⟩,⟨⟨Z262,(R (R Z5155 u62 62) u126 126),Z262,Z262⟩,⟨Z1191,(R (R (R Z6303 u16 16) u80 80) u88 88),Z1191,Z1191⟩,(R Z2185 u108 108),Z3741⟩,⟨⟨(R Z401 u80 80),(R Z5445 u91 91),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u20 Z1424 20),(R (R Z6716 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u113 Z2507 113),(R Z4427 u96 96)⟩,⟨⟨Z565,Z5608,Z565,Z565⟩,⟨Z1723,(R (R Z7445 u16 16) u80 80),Z1723,Z1723⟩,(R u39 Z2801 39),(R (R Z4811 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5045 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1000 20),Z5996,(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R u39 Z1983 39),Z3467⟩,⟨⟨Z289,Z5213,Z289,Z289⟩,⟨Z1215,(R Z6404 u88 88),Z1215,Z1215⟩,Z2235,Z3823⟩,⟨⟨Z472,(R (R Z5492 u62 62) u126 126),Z472,Z472⟩,⟨(R u93 Z1486 93),Z6840,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2555 113),Z4568⟩,⟨⟨(R Z615 u108 108),(R (R Z5657 u91 91) u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1765,Z7495,Z1765,Z1765⟩,(R u49 Z2907 49),(R Z4842 u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5093,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),Z6120,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u39 Z2039 39),Z3616⟩,⟨⟨Z328,(R (R Z5253 u91 91) u112 112),Z328,Z328⟩,⟨Z1336,(R Z6480 u88 88),Z1336,Z1336⟩,(R u109 Z2313 109),Z3885⟩,⟨⟨Z499,(R Z5533 u96 96),Z499,Z499⟩,⟨(R u29 Z1506 29),(R (R Z7199 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2612 113),Z4733⟩,⟨⟨(R Z719 u80 80),(R (R (R (R Z5700 u62 62) u91 91) u112 112) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1824,(R Z7637 u88 88),Z1824,Z1824⟩,(R u124 Z3033 124),(R Z4888 u127 127)⟩⟩,⟨⟨⟨Z182,(R (R Z5125 u62 62) u126 126),Z182,Z182⟩,⟨(R Z1145 u88 88),Z6212,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2121 109),Z3672⟩,⟨⟨Z359,(R (R Z5301 u62 62) u126 126),Z359,Z359⟩,⟨Z1364,Z6580,Z1364,Z1364⟩,(R u45 Z2383 45),(R Z4211 u96 96)⟩,⟨⟨Z518,(R Z5571 u127 127),Z518,Z518⟩,⟨(R u93 Z1593 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2708 113),(R (R Z4766 u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5742 u96 96) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1856,(R Z3235 u64 64),(R Z4954 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5003 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z986 u84 84) u91 91),(R (R (R Z5845 u62 62) u112 112) u126 126),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,(R Z1948 u46 46),Z3434⟩,⟨⟨Z270,(R Z5164 u127 127),Z270,Z270⟩,⟨(R Z1197 u88 88),(R (R Z6316 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2189,Z3761⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z5455 u96 96),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R Z6780 u16 16) u80 80),(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R (R Z1460 u84 84) u91 91) u96 96)⟩,(R u113 Z2521 113),(R (R (R Z4505 u62 62) u91 91) u126 126)⟩,⟨⟨(R u44 Z574 44),Z5619,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1735,(R (R Z7453 u16 16) u80 80),Z1735,Z1735⟩,(R (R Z2839 u103 103) u127 127),(R Z4815 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5058,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1004 20),Z6016,(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u39 Z1993 39),Z3540⟩,⟨⟨Z293,(R Z5223 u91 91),Z293,Z293⟩,⟨(R u93 Z1286 93),Z6420,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2239 u108 108),Z3852⟩,⟨⟨Z482,(R (R (R Z5501 u62 62) u112 112) u126 126),Z482,Z482⟩,⟨(R u93 Z1492 93),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2574,Z4652⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5663 u91 91),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1800,(R Z7506 u88 88),Z1800,Z1800⟩,(R Z2970 u60 60),(R Z4849 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5101 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1098,Z6136,Z1098,Z1098⟩,(R Z2056 u56 56),Z3620⟩,⟨⟨Z334,(R Z5261 u96 96),Z334,Z334⟩,⟨Z1345,Z6504,Z1345,Z1345⟩,(R u109 Z2318 109),(R Z4007 u96 96)⟩,⟨⟨Z503,(R (R (R Z5540 u62 62) u96 96) u126 126),Z503,Z503⟩,⟨(R u93 Z1534 93),Z7238,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2616 113),(R Z4739 u91 91)⟩,⟨⟨Z724,(R Z5711 u96 96),Z724,Z724⟩,⟨(R u44 Z1829 44),Z7733,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u128 (R u124 Z3083 124) 128),Z4906⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5131 u91 91),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1151,(R Z6248 u88 88),Z1151,Z1151⟩,(R u44 Z2140 44),Z3684⟩,⟨⟨Z366,Z5424,Z366,Z366⟩,⟨Z1380,Z6596,Z1380,Z1380⟩,(R u45 (R u39 Z2393 39) 45),(R Z4252 u127 127)⟩,⟨⟨Z531,(R (R (R Z5586 u62 62) u126 126) u127 127),Z531,Z531⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7421 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2734,(R Z4772 u91 91)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5759 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1865 u108 108),Z3323,(R Z4968 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4978 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z929,(R Z5778 u127 127),Z929,Z929⟩,(R Z1870 u108 108),Z3335⟩,⟨⟨(R u65 Z221 65),(R Z5141 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,Z6280,Z1167,Z1167⟩,Z2156,Z3706⟩,⟨⟨(R Z377 u16 16),Z5433,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1385,Z6624,Z1385,Z1385⟩,(R u45 Z2398 45),(R (R Z4362 u62 62) u126 126)⟩,⟨⟨Z545,(R (R Z5597 u91 91) u127 127),Z545,Z545⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2770,(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5014,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z993 20),Z5960,(R u20 Z993 20),(R u20 Z993 20)⟩,Z1972,Z3456⟩,⟨⟨Z282,(R (R (R Z5185 u62 62) u112 112) u126 126),Z282,Z282⟩,⟨Z1203,(R (R Z6332 u16 16) u80 80),Z1203,Z1203⟩,(R u44 Z2198 44),Z3767⟩,⟨⟨(R u65 Z446 65),Z5464,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1474 29),(R (R Z6785 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2528 49),(R Z4531 u96 96)⟩,⟨⟨Z593,(R Z5637 u127 127),Z593,Z593⟩,⟨Z1752,(R (R Z7477 u16 16) u80 80),Z1752,Z1752⟩,(R u128 (R u120 Z2874 120) 128),(R Z4827 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5063,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1009 20),(R Z6056 u88 88),(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u39 Z2002 39),Z3575⟩,⟨⟨Z300,Z5237,Z300,Z300⟩,⟨Z1322,Z6444,Z1322,Z1322⟩,(R u44 Z2247 44),Z3868⟩,⟨⟨Z489,(R (R Z5521 u91 91) u96 96),Z489,Z489⟩,⟨(R u93 Z1498 93),(R (R Z7074 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2586 49),(R Z4692 u127 127)⟩,⟨⟨Z671,(R Z5674 u91 91),Z671,Z671⟩,⟨(R Z1817 u103 103),Z7553,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u124 Z2988 124),Z4859⟩⟩,⟨⟨⟨Z159,(R (R Z5113 u62 62) u126 126),Z159,Z159⟩,⟨Z1127,Z6164,Z1127,Z1127⟩,(R (R Z2078 u103 103) u112 112),Z3639⟩,⟨⟨(R Z350 u103 103),(R (R Z5275 u62 62) u126 126),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1353,Z6540,Z1353,Z1353⟩,(R u109 Z2323 109),(R (R Z4113 u62 62) u126 126)⟩,⟨⟨Z508,(R Z5550 u127 127),Z508,Z508⟩,⟨(R u29 Z1557 29),(R (R Z7305 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u124 (R u120 Z2659 120) 124),(R (R Z4749 u62 62) u126 126)⟩,⟨⟨(R Z771 u80 80),(R Z5719 u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u44 Z1835 44),(R u124 Z3093 124),(R (R Z4919 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4990 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z933 u84 84),(R Z5801 u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,(R u109 Z1917 109),Z3372⟩,⟨⟨Z247,Z5148,Z247,Z247⟩,⟨Z1172,(R (R Z6298 u16 16) u80 80),Z1172,Z1172⟩,Z2180,Z3733⟩,⟨⟨Z386,(R (R Z5441 u62 62) u126 126),Z386,Z386⟩,⟨Z1416,Z6668,Z1416,Z1416⟩,(R u49 Z2496 49),Z4396⟩,⟨⟨(R Z559 u91 91),(R (R Z5603 u96 96) u112 112),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7438 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2779,(R Z4802 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5028 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z997 20),(R Z5984 u88 88),(R u20 Z997 20),(R u20 Z997 20)⟩,Z1976,Z3463⟩,⟨⟨Z286,(R Z5210 u91 91),Z286,Z286⟩,⟨Z1209,Z6360,Z1209,Z1209⟩,Z2209,Z3799⟩,⟨⟨Z465,(R (R Z5479 u62 62) u126 126),Z465,Z465⟩,⟨(R u29 Z1483 29),(R Z6794 u88 88),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2552 113),Z4556⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5652 u62 62) u126 126) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1761,(R Z7489 u88 88),Z1761,Z1761⟩,(R u128 (R u120 Z2883 120) 128),(R (R Z4838 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5089,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),Z6084,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u39 Z2034 39),Z3613⟩,⟨⟨(R u39 Z315 39),(R Z5246 u127 127),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1329,(R Z6464 u88 88),Z1329,Z1329⟩,(R u44 Z2260 44),Z3882⟩,⟨⟨Z496,(R (R (R Z5530 u62 62) u91 91) u126 126),Z496,Z496⟩,⟨(R u29 Z1502 29),(R (R Z7191 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2603 113),(R (R (R Z4730 u62 62) u126 126) u127 127)⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R (R Z5691 u62 62) u91 91) u126 126),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1821,Z7582,Z1821,Z1821⟩,Z3018,(R (R Z4874 u62 62) u126 126)⟩⟩,⟨⟨⟨Z176,Z5118,Z176,Z176⟩,⟨(R Z1142 u88 88),Z6196,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2110 109),Z3647⟩,⟨⟨Z354,(R Z5284 u127 127),Z354,Z354⟩,⟨Z1357,Z6560,Z1357,Z1357⟩,(R u109 Z2362 109),(R (R Z4183 u62 62) u126 126)⟩,⟨⟨Z512,(R Z5558 u127 127),Z512,Z512⟩,⟨(R u29 Z1567 29),(R (R Z7402 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u124 Z2668 124),(R Z4756 u91 91)⟩,⟨⟨Z776,(R (R (R Z5736 u62 62) u96 96) u126 126),Z776,Z776⟩,Z1848,(R u109 (R u93 Z3150 93) 109),(R (R Z4935 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5000 u62 62) u91 91) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,(R (R (R Z5816 u62 62) u126 126) u127 127),Z981,Z981⟩,Z1943,Z3413⟩,⟨⟨Z263,(R Z5156 u127 127),Z263,Z263⟩,⟨Z1193,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1193,Z1193⟩,(R Z2186 u108 108),Z3756⟩,⟨⟨(R Z402 u88 88),(R Z5447 u91 91),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1425,(R (R Z6733 u16 16) u80 80),Z1425,Z1425⟩,(R u113 Z2508 113),(R (R Z4463 u62 62) u126 126)⟩,⟨⟨Z567,Z5610,Z567,Z567⟩,⟨Z1729,(R (R Z7447 u16 16) u80 80),Z1729,Z1729⟩,(R u39 Z2807 39),(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5046 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1001 20),Z6000,(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R u39 Z1984 39),Z3510⟩,⟨⟨Z290,Z5215,Z290,Z290⟩,⟨(R u20 Z1218 20),Z6408,(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R Z2236 u108 108),Z3830⟩,⟨⟨Z475,(R Z5493 u127 127),Z475,Z475⟩,⟨(R u93 Z1488 93),Z6842,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2556 113),(R (R Z4583 u62 62) u126 126)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z5658 u91 91) u96 96) u112 112),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u39 Z1770 39),Z7497,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2927 113),(R (R Z4844 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5095,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),(R Z6124 u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2041,Z3617⟩,⟨⟨Z329,(R (R (R Z5256 u62 62) u91 91) u126 126),Z329,Z329⟩,⟨Z1341,(R Z6484 u88 88),Z1341,Z1341⟩,(R u109 Z2314 109),Z3886⟩,⟨⟨Z500,(R Z5535 u96 96),Z500,Z500⟩,⟨(R u29 Z1508 29),(R (R Z7200 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2613 113),Z4734⟩,⟨⟨(R Z720 u80 80),(R (R (R (R Z5707 u62 62) u91 91) u126 126) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u44 Z1826 44),(R Z7661 u88 88),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R (R Z3051 u91 91) u127 127),(R (R Z4892 u62 62) u126 126)⟩⟩,⟨⟨⟨Z185,(R Z5126 u127 127),Z185,Z185⟩,⟨Z1146,Z6220,Z1146,Z1146⟩,(R u109 Z2122 109),Z3675⟩,⟨⟨Z360,(R (R (R Z5305 u62 62) u112 112) u126 126),Z360,Z360⟩,⟨Z1368,Z6584,Z1368,Z1368⟩,(R u45 (R u39 Z2384 39) 45),(R (R Z4246 u62 62) u126 126)⟩,⟨⟨Z519,(R (R Z5575 u62 62) u126 126),Z519,Z519⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,(R u113 Z2713 113),(R Z4767 u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R (R Z5745 u62 62) u96 96) u112 112) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1857,Z3237,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5005 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z988 u91 91),(R (R (R Z5852 u62 62) u126 126) u127 127),(R Z988 u91 91),(R Z988 u91 91)⟩,Z1962,Z3451⟩,⟨⟨Z275,Z5172,Z275,Z275⟩,⟨(R Z1198 u88 88),(R (R Z6317 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u44 Z2191 44),Z3762⟩,⟨⟨Z406,(R Z5457 u96 96),Z406,Z406⟩,⟨(R u29 Z1468 29),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2523 49),(R (R (R Z4508 u62 62) u91 91) u126 126)⟩,⟨⟨(R u44 Z575 44),(R (R Z5623 u62 62) u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1736,(R (R Z7455 u16 16) u80 80),Z1736,Z1736⟩,(R u120 Z2867 120),Z4816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5059,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1005 20),Z6020,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u39 Z1996 39),Z3543⟩,⟨⟨Z294,(R Z5224 u96 96),Z294,Z294⟩,⟨(R u93 Z1287 93),Z6428,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2240 u108 108),Z3854⟩,⟨⟨Z483,(R (R (R Z5508 u62 62) u126 126) u127 127),Z483,Z483⟩,⟨(R u93 Z1493 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2575,(R (R Z4667 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5666 u91 91),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1811,(R Z7508 u88 88),Z1811,Z1811⟩,(R u124 Z2975 124),(R Z4850 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5104 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1107,Z6140,Z1107,Z1107⟩,(R u120 Z2068 120),Z3632⟩,⟨⟨Z340,(R (R (R Z5266 u62 62) u96 96) u126 126),Z340,Z340⟩,⟨Z1347,Z6512,Z1347,Z1347⟩,(R u109 Z2319 109),(R (R Z4042 u62 62) u126 126)⟩,⟨⟨Z504,(R (R Z5541 u96 96) u127 127),Z504,Z504⟩,⟨Z1553,Z7239,Z1553,Z1553⟩,(R u113 Z2617 113),(R Z4740 u96 96)⟩,⟨⟨(R Z745 u16 16),(R (R Z5712 u96 96) u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1830,Z7735,Z1830,Z1830⟩,(R u128 (R u124 Z3085 124) 128),Z4908⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5132 u91 91),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1154,Z6256,Z1154,Z1154⟩,Z2145,Z3688⟩,⟨⟨Z369,(R (R Z5429 u62 62) u126 126),Z369,Z369⟩,⟨Z1381,Z6608,Z1381,Z1381⟩,(R u45 Z2394 45),Z4314⟩,⟨⟨Z536,(R Z5589 u91 91),Z536,Z536⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2753,(R Z4773 u96 96)⟩,⟨⟨Z883,(R Z5760 u127 127),Z883,Z883⟩,(R Z1866 u108 108),Z3324,Z4969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4980 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z930 u84 84),(R (R (R Z5781 u62 62) u112 112) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,(R u45 (R u39 Z1873 39) 45),Z3337⟩,⟨⟨(R u65 Z227 65),(R Z5142 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1169,Z6284,Z1169,Z1169⟩,Z2170,Z3725⟩,⟨⟨(R Z378 u16 16),Z5434,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1413,Z6656,Z1413,Z1413⟩,(R u109 Z2421 109),(R Z4366 u127 127)⟩,⟨⟨Z547,(R Z5599 u96 96),Z547,Z547⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u120 Z2772 120),Z4799⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5019 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z994 20),(R (R Z5972 u16 16) u80 80),(R u20 Z994 20),(R u20 Z994 20)⟩,Z1973,Z3458⟩,⟨⟨Z283,(R (R (R Z5192 u62 62) u126 126) u127 127),Z283,Z283⟩,⟨Z1204,(R (R Z6336 u16 16) u80 80),Z1204,Z1204⟩,(R u44 Z2199 44),Z3773⟩,⟨⟨(R u65 Z447 65),(R (R Z5471 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1476 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2530 49),(R (R (R Z4546 u62 62) u96 96) u126 126)⟩,⟨⟨Z594,(R (R Z5641 u62 62) u126 126),Z594,Z594⟩,⟨Z1753,(R (R Z7481 u16 16) u80 80),Z1753,Z1753⟩,(R u128 (R u120 Z2877 120) 128),Z4829⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5064,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1010 20),Z6068,(R u20 Z1010 20),(R u20 Z1010 20)⟩,Z2030,Z3589⟩,⟨⟨Z308,Z5238,Z308,Z308⟩,⟨Z1323,(R Z6452 u88 88),Z1323,Z1323⟩,(R u44 Z2249 44),Z3875⟩,⟨⟨Z491,(R Z5522 u91 91),Z491,Z491⟩,⟨(R u93 Z1499 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2589 49),(R (R (R Z4702 u62 62) u112 112) u126 126)⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5678 u62 62) u91 91) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1818,(R Z7567 u88 88),Z1818,Z1818⟩,Z2992,Z4861⟩⟩,⟨⟨⟨Z163,(R Z5115 u91 91),Z163,Z163⟩,⟨Z1128,Z6180,Z1128,Z1128⟩,Z2083,Z3641⟩,⟨⟨(R Z351 u103 103),(R Z5276 u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1354,Z6548,Z1354,Z1354⟩,(R u109 Z2325 109),(R (R Z4115 u62 62) u126 126)⟩,⟨⟨Z509,Z5552,Z509,Z509⟩,⟨(R u29 Z1564 29),(R (R Z7398 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u120 Z2660 120),(R Z4750 u127 127)⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5723 u62 62) u96 96) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u44 Z1836 44),(R u128 (R u124 Z3096 124) 128),(R Z4920 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4991 u91 91) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R (R Z5805 u62 62) u126 126),Z934,Z934⟩,Z1924,Z3375⟩,⟨⟨Z255,Z5150,Z255,Z255⟩,⟨Z1173,(R (R Z6300 u16 16) u80 80),Z1173,Z1173⟩,(R Z2183 u108 108),Z3735⟩,⟨⟨Z392,(R Z5442 u127 127),Z392,Z392⟩,⟨(R u20 Z1418 20),Z6676,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u49 Z2505 49),(R (R Z4414 u62 62) u126 126)⟩,⟨⟨(R Z562 u91 91),(R (R (R Z5606 u62 62) u96 96) u126 126),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7442 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2785 u126 126),Z4804⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5040 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z998 20),Z5988,(R u20 Z998 20),(R u20 Z998 20)⟩,(R u39 Z1980 39),Z3464⟩,⟨⟨Z287,(R Z5211 u96 96),Z287,Z287⟩,⟨(R u20 Z1212 20),Z6384,(R u20 Z1212 20),(R u20 Z1212 20)⟩,Z2229,Z3813⟩,⟨⟨Z466,(R Z5480 u127 127),Z466,Z466⟩,⟨(R u93 Z1484 93),(R Z6806 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2553 113),Z4564⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5654 u91 91) u96 96),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1762,Z7490,Z1762,Z1762⟩,(R u120 (R Z2889 u88 88) 120),(R Z4839 u91 91)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5090 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z6088,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u39 Z2035 39),Z3614⟩,⟨⟨(R u39 Z318 39),(R (R Z5247 u91 91) u96 96),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1330,(R Z6472 u88 88),Z1330,Z1330⟩,(R (R u44 Z2266 44) u60 60),Z3883⟩,⟨⟨Z497,(R (R Z5531 u91 91) u127 127),Z497,Z497⟩,⟨(R u29 Z1503 29),(R (R Z7192 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2604 113),(R (R (R Z4731 u62 62) u126 126) u127 127)⟩,⟨⟨Z714,(R (R Z5692 u91 91) u127 127),Z714,Z714⟩,⟨Z1822,Z7606,Z1822,Z1822⟩,(R Z3023 u60 60),(R Z4875 u127 127)⟩⟩,⟨⟨⟨Z178,Z5120,Z178,Z178⟩,⟨(R Z1143 u88 88),Z6200,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2115 109),Z3649⟩,⟨⟨Z356,(R (R Z5296 u62 62) u126 126),Z356,Z356⟩,⟨Z1358,Z6564,Z1358,Z1358⟩,(R u109 Z2364 109),(R (R Z4184 u62 62) u126 126)⟩,⟨⟨Z513,Z5566,Z513,Z513⟩,⟨(R u29 Z1568 29),(R (R Z7403 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u124 (R u120 Z2671 120) 124),(R Z4757 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5737 u96 96) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1851,(R u109 (R u93 Z3151 93) 109),(R Z4936 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5001 u91 91) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z983 u84 84) u91 91),(R (R Z5841 u62 62) u126 126),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,(R Z1945 u46 46),Z3417⟩,⟨⟨Z267,Z5159,Z267,Z267⟩,⟨(R Z1195 u88 88),(R (R Z6308 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2187,Z3758⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z5452 u62 62) u91 91) u126 126),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u20 Z1430 20),(R (R Z6749 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u113 Z2509 113),(R (R Z4464 u62 62) u126 126)⟩,⟨⟨Z568,(R Z5616 u127 127),Z568,Z568⟩,⟨Z1730,(R (R Z7450 u16 16) u80 80),Z1730,Z1730⟩,(R u120 Z2817 120),Z4813⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5049 u62 62) u112 112) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1002 20),Z6008,(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u39 Z1987 39),Z3512⟩,⟨⟨Z291,(R (R Z5220 u62 62) u126 126),Z291,Z291⟩,⟨Z1254,Z6412,Z1254,Z1254⟩,(R Z2237 u108 108),Z3843⟩,⟨⟨Z476,(R (R Z5497 u62 62) u126 126),Z476,Z476⟩,⟨(R u93 Z1489 93),Z6857,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2557 113),(R (R Z4584 u62 62) u126 126)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R (R (R Z5661 u62 62) u91 91) u96 96) u126 126),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1789,(R Z7501 u88 88),Z1789,Z1789⟩,Z2942,(R (R (R Z4847 u62 62) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5096,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),Z6128,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2045,Z3618⟩,⟨⟨Z331,(R (R Z5257 u91 91) u127 127),Z331,Z331⟩,⟨Z1342,Z6496,Z1342,Z1342⟩,(R u109 Z2315 109),Z3990⟩,⟨⟨Z501,(R Z5536 u96 96),Z501,Z501⟩,⟨(R u93 Z1531 93),(R Z7203 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2614 113),Z4736⟩,⟨⟨(R Z721 u80 80),(R Z5708 u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u44 Z1827 44),Z7688,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u128 (R u124 Z3079 124) 128),(R (R (R Z4896 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5127 u91 91) u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1147 u88 88),Z6224,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2136,Z3680⟩,⟨⟨Z363,(R (R (R Z5312 u62 62) u126 126) u127 127),Z363,Z363⟩,⟨Z1370,Z6588,Z1370,Z1370⟩,(R u45 Z2385 45),(R (R Z4247 u62 62) u126 126)⟩,⟨⟨Z522,(R Z5576 u127 127),Z522,Z522⟩,⟨(R Z1627 u16 16),(R (R Z7412 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2719 113),Z4769⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z5752 u62 62) u96 96) u126 126) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1860,Z3317,(R (R Z4964 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5010 u62 62) u96 96) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z990 20),(R (R (R Z5855 u62 62) u112 112) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,Z1963,Z3452⟩,⟨⟨Z276,(R (R Z5176 u62 62) u126 126),Z276,Z276⟩,⟨(R Z1199 u88 88),(R (R Z6320 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u44 Z2192 44),Z3763⟩,⟨⟨(R u1 Z408 1),(R Z5458 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1469 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2524 49),(R Z4515 u96 96)⟩,⟨⟨(R u44 Z580 44),(R Z5624 u127 127),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1749,(R (R Z7459 u16 16) u80 80),Z1749,Z1749⟩,(R u128 (R u120 Z2868 120) 128),Z4817⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5060,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1006 20),Z6032,(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R u39 Z1998 39),Z3564⟩,⟨⟨Z295,Z5225,Z295,Z295⟩,⟨Z1307,Z6432,Z1307,Z1307⟩,Z2241,Z3855⟩,⟨⟨Z485,Z5511,Z485,Z485⟩,⟨(R u93 Z1495 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2576 49),(R (R Z4668 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5670 u62 62) u91 91) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1813 u103 103),(R Z7510 u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u124 Z2976 124),(R Z4852 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5105,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,Z6148,Z1108,Z1108⟩,Z2069,Z3633⟩,⟨⟨Z343,(R (R Z5267 u96 96) u127 127),Z343,Z343⟩,⟨Z1348,Z6520,Z1348,Z1348⟩,(R u109 Z2320 109),(R (R Z4043 u62 62) u126 126)⟩,⟨⟨Z505,Z5542,Z505,Z505⟩,⟨(R u29 Z1554 29),Z7242,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2626,Z4741⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5715 u62 62) u96 96) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u44 Z1832 44),Z7742,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u124 Z3087 124),(R Z4910 u96 96)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R (R Z5136 u62 62) u91 91) u126 126),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1155,Z6260,Z1155,Z1155⟩,(R u44 Z2150 44),Z3691⟩,⟨⟨Z372,(R Z5430 u127 127),Z372,Z372⟩,⟨Z1382,Z6612,Z1382,Z1382⟩,(R u45 Z2395 45),Z4318⟩,⟨⟨Z539,(R Z5591 u91 91),Z539,Z539⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R Z2757 u56 56),Z4775⟩,⟨⟨(R u20 Z894 20),Z5768,(R u20 Z894 20),(R u20 Z894 20)⟩,Z1867,Z3325,Z4970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4981,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z931 u84 84),(R (R (R Z5788 u62 62) u126 126) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,(R u109 Z1905 109),Z3339⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5146 u62 62) u96 96) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1170,Z6288,Z1170,Z1170⟩,Z2171,Z3726⟩,⟨⟨(R Z379 u16 16),Z5436,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1414,Z6660,Z1414,Z1414⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z4375 u91 91)⟩,⟨⟨Z551,(R Z5601 u96 96),Z551,Z551⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7434 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u120 Z2773 120),Z4800⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5020 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z995 20),Z5976,(R u20 Z995 20),(R u20 Z995 20)⟩,Z1974,Z3460⟩,⟨⟨Z284,Z5208,Z284,Z284⟩,⟨(R u20 Z1206 20),(R (R Z6342 u16 16) u80 80),(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2204,Z3793⟩,⟨⟨Z455,(R Z5472 u127 127),Z455,Z455⟩,⟨(R u29 Z1477 29),(R (R Z6790 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2550 113),(R (R (R Z4547 u62 62) u96 96) u126 126)⟩,⟨⟨Z599,(R Z5642 u127 127),Z599,Z599⟩,⟨Z1755,(R (R Z7484 u16 16) u80 80),Z1755,Z1755⟩,(R u120 Z2878 120),(R (R Z4836 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5071 u62 62) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1014 20),Z6072,(R u20 Z1014 20),(R u20 Z1014 20)⟩,(R u39 Z2031 39),Z3591⟩,⟨⟨(R u39 Z309 39),Z5240,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1327,(R Z6456 u88 88),Z1327,Z1327⟩,(R u44 Z2253 44),Z3880⟩,⟨⟨Z492,(R Z5525 u91 91),Z492,Z492⟩,⟨Z1500,(R Z7107 u88 88),Z1500,Z1500⟩,(R u49 Z2591 49),(R (R (R Z4703 u62 62) u112 112) u126 126)⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z5679 u91 91) u127 127),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1819,(R Z7572 u88 88),Z1819,Z1819⟩,(R Z2997 u126 126),(R (R Z4866 u62 62) u126 126)⟩⟩,⟨⟨⟨Z172,(R Z5116 u96 96),Z172,Z172⟩,⟨Z1139,(R Z6188 u88 88),Z1139,Z1139⟩,(R u45 Z2084 45),Z3642⟩,⟨⟨(R Z352 u103 103),Z5278,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1355,Z6552,Z1355,Z1355⟩,(R u109 Z2328 109),(R (R Z4116 u62 62) u126 126)⟩,⟨⟨Z510,Z5553,Z510,Z510⟩,⟨(R u29 Z1565 29),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u124 Z2662 124),Z4751⟩,⟨⟨(R Z773 u80 80),(R (R Z5724 u96 96) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u44 Z1838 44),(R u124 (R Z3102 u108 108) 124),Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4992 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R Z5806 u127 127),Z936,Z936⟩,Z1936,Z3393⟩,⟨⟨Z261,Z5151,Z261,Z261⟩,⟨Z1186,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1186,Z1186⟩,(R Z2184 u108 108),Z3739⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5443 u91 91) u96 96),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1419,Z6680,Z1419,Z1419⟩,(R u113 Z2506 113),(R (R Z4415 u62 62) u126 126)⟩,⟨⟨(R Z564 u91 91),(R (R Z5607 u96 96) u127 127),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1712,(R (R Z7444 u16 16) u80 80),Z1712,Z1712⟩,Z2787,Z4806⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5041 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z999 20),Z5992,(R u20 Z999 20),(R u20 Z999 20)⟩,(R u39 Z1981 39),Z3465⟩,⟨⟨Z288,Z5212,Z288,Z288⟩,⟨(R u20 Z1213 20),Z6392,(R u20 Z1213 20),(R u20 Z1213 20)⟩,Z2232,Z3816⟩,⟨⟨Z471,Z5488,Z471,Z471⟩,⟨(R u93 Z1485 93),(R Z6823 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2554 113),Z4567⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5656 u91 91) u96 96),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1763,Z7492,Z1763,Z1763⟩,(R u49 Z2895 49),(R Z4840 u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5091 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z6108,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u39 Z2037 39),Z3615⟩,⟨⟨(R u39 Z320 39),(R Z5248 u91 91),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1335,(R Z6476 u88 88),Z1335,Z1335⟩,(R (R u45 Z2312 45) u46 46),Z3884⟩,⟨⟨Z498,(R Z5532 u96 96),Z498,Z498⟩,⟨(R u29 Z1505 29),(R (R Z7194 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2605 113),(R (R (R Z4732 u62 62) u126 126) u127 127)⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5696 u62 62) u91 91) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u44 Z1823 44),(R Z7635 u88 88),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u124 Z3028 124),(R (R Z4887 u62 62) u126 126)⟩⟩,⟨⟨⟨Z180,Z5121,Z180,Z180⟩,⟨(R Z1144 u88 88),Z6204,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2116 109),Z3671⟩,⟨⟨Z357,(R Z5297 u127 127),Z357,Z357⟩,⟨Z1359,Z6572,Z1359,Z1359⟩,(R (R Z2381 u112 112) u126 126),Z4194⟩,⟨⟨Z517,(R (R Z5570 u62 62) u126 126),Z517,Z517⟩,⟨(R u29 Z1569 29),(R (R Z7405 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2682 49),Z4759⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5741 u62 62) u96 96) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1854,(R Z3234 u64 64),Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5002 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z984 u84 84) u91 91),(R Z5842 u127 127),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,(R Z1946 u46 46),Z3427⟩,⟨⟨Z268,(R (R Z5163 u62 62) u126 126),Z268,Z268⟩,⟨(R Z1196 u88 88),(R (R Z6312 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R Z2188 u108 108),Z3759⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5453 u91 91) u127 127),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u124 Z1455 124),(R (R Z6779 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u113 Z2513 113),(R Z4475 u91 91)⟩,⟨⟨(R u44 Z569 44),Z5618,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1733,(R (R Z7451 u16 16) u80 80),Z1733,Z1733⟩,(R u120 Z2820 120),(R Z4814 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5056 u62 62) u126 126) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1003 20),Z6012,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u39 Z1989 39),Z3536⟩,⟨⟨Z292,(R Z5221 u127 127),Z292,Z292⟩,⟨(R u29 Z1255 29),Z6416,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2238 u108 108),Z3848⟩,⟨⟨Z478,(R Z5498 u127 127),Z478,Z478⟩,⟨(R u93 Z1490 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2558 113),(R (R Z4615 u62 62) u126 126)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5662 u91 91) u96 96) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1799,(R Z7503 u88 88),Z1799,Z1799⟩,Z2946,(R (R Z4848 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5100 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z6132,Z1095,Z1095⟩,Z2048,Z3619⟩,⟨⟨Z332,(R Z5259 u96 96),Z332,Z332⟩,⟨Z1344,Z6500,Z1344,Z1344⟩,(R u109 Z2316 109),(R Z4003 u91 91)⟩,⟨⟨Z502,(R (R Z5537 u96 96) u112 112),Z502,Z502⟩,⟨(R u93 Z1532 93),Z7216,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2615 113),Z4738⟩,⟨⟨Z722,(R Z5710 u96 96),Z722,Z722⟩,⟨Z1828,Z7706,Z1828,Z1828⟩,(R u124 Z3080 124),(R (R (R Z4903 u62 62) u126 126) u127 127)⟩⟩,⟨⟨⟨Z189,(R Z5129 u91 91),Z189,Z189⟩,⟨Z1148,Z6244,Z1148,Z1148⟩,(R u44 Z2138 44),Z3682⟩,⟨⟨Z365,(R Z5420 u96 96),Z365,Z365⟩,⟨Z1376,Z6592,Z1376,Z1376⟩,(R u45 Z2386 45),(R (R Z4248 u62 62) u126 126)⟩,⟨⟨Z524,(R (R (R Z5579 u62 62) u112 112) u126 126),Z524,Z524⟩,⟨(R Z1628 u64 64),(R (R Z7417 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2731,Z4770⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5754,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1863,Z3318,(R Z4965 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5011 u96 96) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z991 20),(R (R (R Z5862 u62 62) u126 126) u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,Z1969,Z3454⟩,⟨⟨Z277,(R Z5177 u127 127),Z277,Z277⟩,⟨Z1200,(R (R Z6326 u16 16) u80 80),Z1200,Z1200⟩,(R u44 Z2193 44),Z3764⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5462 u62 62) u96 96) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1472 29),(R (R Z6783 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2525 49),(R Z4519 u96 96)⟩,⟨⟨(R u44 Z581 44),Z5632,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1750,(R (R Z7462 u16 16) u80 80),Z1750,Z1750⟩,(R u128 (R u120 Z2871 120) 128),(R (R Z4824 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5061 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1007 20),Z6048,(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R u39 Z1999 39),Z3566⟩,⟨⟨Z296,(R (R Z5233 u62 62) u126 126),Z296,Z296⟩,⟨Z1310,Z6436,Z1310,Z1310⟩,(R u44 Z2243 44),Z3861⟩,⟨⟨Z486,(R (R Z5519 u62 62) u126 126),Z486,Z486⟩,⟨(R u93 Z1496 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2578 49),(R (R Z4687 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5671 u91 91) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1814 u103 103),Z7516,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u124 Z2986 124),(R (R (R Z4857 u62 62) u96 96) u126 126)⟩⟩,⟨⟨⟨Z141,Z5106,Z141,Z141⟩,⟨Z1111,Z6152,Z1111,Z1111⟩,(R u120 Z2072 120),Z3635⟩,⟨⟨(R Z348 u103 103),Z5268,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1350,Z6524,Z1350,Z1350⟩,(R u109 Z2321 109),(R (R Z4044 u62 62) u126 126)⟩,⟨⟨Z506,Z5544,Z506,Z506⟩,⟨(R u29 Z1555 29),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2628,Z4742⟩,⟨⟨(R Z747 u16 16),(R (R Z5716 u96 96) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u44 Z1833 44),(R u128 (R u124 Z3089 124) 128),Z4911⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z5138 u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1158,Z6264,Z1158,Z1158⟩,(R u44 Z2151 44),Z3697⟩,⟨⟨(R Z374 u16 16),(R Z5431 u91 91),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1383,Z6616,Z1383,Z1383⟩,(R u45 (R u39 Z2396 39) 45),(R Z4322 u91 91)⟩,⟨⟨Z542,(R (R Z5593 u91 91) u112 112),Z542,Z542⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z7426 u16 16) u80 80) u88 88),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u120 Z2763 120),Z4777⟩,⟨⟨Z926,(R (R Z5772 u62 62) u126 126),Z926,Z926⟩,(R Z1868 u108 108),Z3326,Z4972⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22327 ok22327)
